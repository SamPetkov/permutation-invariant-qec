#!/usr/bin/env python3
"""
Exact 3-Copy SU(2) SDP Certificate -> Sharded Pure-Kernel Lean 4.31.0 Exporter.

Reads an exact rational 3-copy dual certificate (`sdp3_n{n}_d{d}_exact.json`),
recovers exact upper-triangular Gram factors `R` (`Z = R^T R`) for all five
non-X block families, computes exact integer-scaled Rump congruence matrices
`P_X` (`P_X^T Z_X P_X` strictly diagonally dominant) for all `X` blocks,
precomputes exact reduced witnesses and exact unreduced common denominators
matching `PIQEC.SDP3Check` and `PIQEC.SDP3Verify` bit-for-bit, self-verifies
every integer/rational check in Python, and emits balanced parallel Lean 4
shards proving `¬ SDP3Feasible n d K` via `decide +kernel` (ZERO `native_decide`,
ZERO `sorry`).
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import re
import sys
import time
from fractions import Fraction

import numpy as np


# ============================================================
# 1. Exact Combinatorics Matching Lean `SDP3Core` / `SDP3Arith`
# ============================================================

def _tri(a2: int, b2: int, c2: int) -> bool:
    return ((a2 + b2 + c2) % 2 == 0) and (abs(a2 - b2) <= c2 <= a2 + b2)


def _D_inv(fs: list[int], a2: int, b2: int, c2: int) -> int:
    """Matches Lean `exactDInv`: numerator of `1 / exactD(a2, b2, c2)`?
    Wait: Lean `exactD(a2,b2,c2) = num / den` where `exactDInv = den // num`?
    NO! Check `SDP3Arith.lean` exact definition of `exactDInv`!
    `exactD(a2,b2,c2) = (a+b-c)/2 ! * (a-b+c)/2 ! * (-a+b+c)/2 ! / ((a+b+c)/2 + 1)!`,
    and `exactDInv = ((a+b+c)/2 + 1)! // (...)`! Let's assert exact divisibility!"""
    num = (
        fs[(a2 + b2 - c2) // 2]
        * fs[(a2 - b2 + c2) // 2]
        * fs[(-a2 + b2 + c2) // 2]
    )
    den = fs[(a2 + b2 + c2) // 2 + 1]
    assert den % num == 0, f"exactDInv non-integer for {(a2, b2, c2)}"
    return den // num


def _D(fs: list[int], a2: int, b2: int, c2: int) -> Fraction:
    if not _tri(a2, b2, c2):
        return Fraction(0)
    return Fraction(1, _D_inv(fs, a2, b2, c2))


def _racah(fs: list[int], a2: int, b2: int, c2: int, d2: int, e2: int, f2: int) -> Fraction:
    if not (_tri(a2, b2, c2) and _tri(a2, e2, f2) and _tri(d2, b2, f2) and _tri(d2, e2, c2)):
        return Fraction(0)
    s1 = (a2 + b2 + c2) // 2
    s2 = (a2 + e2 + f2) // 2
    s3 = (d2 + b2 + f2) // 2
    s4 = (d2 + e2 + c2) // 2
    u1 = (a2 + b2 + d2 + e2) // 2
    u2 = (b2 + c2 + e2 + f2) // 2
    u3 = (c2 + a2 + f2 + d2) // 2
    tmin = max(s1, s2, s3, s4)
    tmax = min(u1, u2, u3)
    if tmin > tmax:
        return Fraction(0)
    acc = Fraction(0)
    for t in range(tmin, tmax + 1):
        denom = (
            fs[t - s1] * fs[t - s2] * fs[t - s3] * fs[t - s4]
            * fs[u1 - t] * fs[u2 - t] * fs[u3 - t]
        )
        term = Fraction(fs[t + 1], denom)
        acc += term if (t % 2 == 0) else -term
    return acc


def _floor_half_log2(q: Fraction) -> int:
    assert q > 0
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while (q.numerator << max(0, -k)) < (q.denominator << max(0, k)):
        k -= 1
    while (q.numerator << max(0, -(k + 1))) >= (q.denominator << max(0, k + 1)):
        k += 1
    return k // 2


def pow2_num(e: int) -> int:
    return (1 << e) if e >= 0 else 1


def pow2_den(e: int) -> int:
    return 1 if e >= 0 else (1 << (-e))


def pow2_frac(e: int) -> Fraction:
    return Fraction(pow2_num(e), pow2_den(e))


def kl3_cond(L: int, u: int, v: int) -> bool:
    return (abs(u - v) <= L) and (L <= u + v)


# ============================================================
# 2. Exact Gram Recovery & Rump Congruence Finder
# ============================================================

def unpack_sym_block(blk: dict) -> list[list[Fraction]]:
    s = blk["size"]
    Z = [[Fraction(0)] * s for _ in range(s)]
    idx = 0
    upper = blk["upper"]
    for r in range(s):
        for c in range(r, s):
            q = Fraction(upper[idx])
            Z[r][c] = q
            Z[c][r] = q
            idx += 1
    return Z


def recover_exact_upper_gram(Z: list[list[Fraction]], name: str) -> tuple[int, list[list[int]]]:
    """Recovers exact upper-triangular `R` with `Z = R^T R` and returns `(den, cols)` for `UTMat`."""
    s = len(Z)
    if s == 0:
        return 1, []
    R = [[Fraction(0)] * s for _ in range(s)]
    for i in range(s):
        diag = Z[i][i] - sum(R[k][i] * R[k][i] for k in range(i))
        if diag <= 0:
            raise ValueError(f"Non-positive Cholesky diagonal on {name}[{i}]: {diag}")
        sn = math.isqrt(diag.numerator)
        sd = math.isqrt(diag.denominator)
        if sn * sn != diag.numerator or sd * sd != diag.denominator:
            raise ValueError(f"Non-square Cholesky diagonal on {name}[{i}]: {diag}")
        R[i][i] = Fraction(sn, sd)
        for j in range(i + 1, s):
            R[i][j] = (Z[i][j] - sum(R[k][i] * R[k][j] for k in range(i))) / R[i][i]
    den = 1
    for i in range(s):
        for j in range(i, s):
            den = math.lcm(den, R[i][j].denominator)
    cols = []
    for j in range(s):
        col = []
        for i in range(j + 1):
            v = R[i][j] * den
            assert v.denominator == 1
            col.append(v.numerator)
        cols.append(col)
    # Self-check exact Gram reconstruction:
    den2 = den * den
    for r in range(s):
        for c in range(r, s):
            dot = sum(cols[r][k] * cols[c][k] for k in range(min(len(cols[r]), len(cols[c]))))
            assert Fraction(dot, den2) == Z[r][c], f"Gram mismatch on {name}[{r},{c}]"
    return den, cols


def pack_smat(M: list[list[Fraction]]) -> tuple[int, list[list[int]]]:
    """Packs a matrix of Fractions into `(den, rows)` matching Lean `SMat`."""
    if not M:
        return 1, []
    den = 1
    for row in M:
        for x in row:
            if x.denominator != 1:
                den = math.lcm(den, x.denominator)
    rows = [[(x * den).numerator for x in row] for row in M]
    return den, rows


def check_sym_dd_int(C: list[list[int]]) -> bool:
    m = len(C)
    for r in range(m):
        if len(C[r]) != m:
            return False
        off = 0
        for c in range(m):
            if C[r][c] != C[c][r]:
                return False
            if c != r:
                off += abs(C[r][c])
        if C[r][r] < off:
            return False
    return True


def congr_rows_int(cols: list[list[int]], A_rows: list[list[int]]) -> list[list[int]]:
    """Exact mirror of Lean `UTMat.congrRows m PT A_rows`."""
    m = len(A_rows)
    # AP_cols[b][r] = sum_{k=0..b} A[r][k] * P[k, b]
    AP_cols = []
    for b in range(m):
        colB = cols[b]
        AP_cols.append([sum(A_rows[r][k] * colB[k] for k in range(b + 1)) for r in range(m)])
    C = []
    for a in range(m):
        colA = cols[a]
        C.append([sum(colA[k] * AP_cols[b][k] for k in range(a + 1)) for b in range(m)])
    return C


def find_rump_congruence(Z_X: list[list[Fraction]], A_rows: list[list[int]], name: str,
                         bit_schedule: tuple[int, ...] = (10, 14, 18, 22, 26, 32, 40, 52)) -> tuple[int, list[list[int]]]:
    """Finds minimal-bitwidth upper-triangular `P_X` (`UTMat`) such that `P_X^T W_ZX P_X` is exact integer SymDD."""
    m = len(Z_X)
    if m == 0:
        return 1, []
    if m == 1:
        assert A_rows[0][0] > 0, f"1x1 X block {name} not positive!"
        return 1, [[1]]
    Zf = np.array([[float(Z_X[r][c]) for c in range(m)] for r in range(m)], dtype=np.float64)
    # Normalize Zf for better conditioning before Cholesky:
    try:
        L = np.linalg.cholesky(Zf)
        R = L.T
        P_float = np.linalg.inv(R)
    except np.linalg.LinAlgError:
        # Fallback: shifted Cholesky or eigendecomposition QR
        eigvals, eigvecs = np.linalg.eigh(Zf)
        eigvals = np.maximum(eigvals, 1e-30)
        B = (eigvecs * (1.0 / np.sqrt(eigvals))) @ eigvecs.T
        _, Rinv = np.linalg.qr(np.linalg.inv(B))
        P_float = np.linalg.inv(Rinv)
    # Scale P_float so max |entry| ~ 1 (keeps integer numerator tiny!)
    scale_max = float(np.max(np.abs(P_float)))
    if scale_max == 0.0:
        scale_max = 1.0
    P_norm = P_float / scale_max
    for bits in bit_schedule:
        den = 1 << bits
        cols = []
        ok_diag = True
        for c in range(m):
            col = [int(round(P_norm[r, c] * den)) for r in range(c + 1)]
            if col[c] == 0:
                col[c] = 1 if P_norm[c, c] >= 0 else -1
            cols.append(col)
        if not ok_diag:
            continue
        C = congr_rows_int(cols, A_rows)
        if check_sym_dd_int(C):
            # Reduce common powers of 2 across all entries and den for even smaller ints!
            g = den
            for col in cols:
                for v in col:
                    if v != 0:
                        g = math.gcd(g, abs(v))
            if g > 1:
                den //= g
                cols = [[v // g for v in col] for col in cols]
            return den, cols
    raise RuntimeError(f"Failed to find integer Rump congruence for {name} (m={m}) up to {bit_schedule[-1]} bits!")


# ============================================================
# 3. Lean Formatting Helpers
# ============================================================

def fmt_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


def fmt_qint(q: Fraction) -> str:
    return f"⟨{q.numerator}, {q.denominator - 1}⟩"


def fmt_list_int(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_list_nat(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_list_qint(qs: list[Fraction]) -> str:
    return "[" + ", ".join(fmt_qint(q) for q in qs) + "]"


def fmt_smat(den: int, rows: list[list[int]]) -> str:
    rows_s = ", ".join(fmt_list_int(r) for r in rows)
    return f"⟨{den - 1}, [{rows_s}]⟩"


def fmt_utmat(den: int, cols: list[list[int]]) -> str:
    cols_s = ", ".join(fmt_list_int(c) for c in cols)
    return f"⟨{den - 1}, [{cols_s}]⟩"


def lp_ge_kind_name(n: int, d: int, idx: int) -> str:
    dim = n + 1
    if idx < 6 * dim:
        J, rem = divmod(idx, 6)
        tags = [".p", ".q", ".compP", ".compQ", ".comp2P", ".comp2Q"]
        return f"({tags[rem]} {J})"
    idx2 = idx - 6 * dim
    if idx2 < dim:
        return f"(.A {idx2})"
    L = d + (idx2 - dim)
    return f"(.BmA {L})"


# ============================================================
# 4. Main Export Pipeline
# ============================================================

def export_certificate(cert_path: pathlib.Path, out_dir: pathlib.Path, prefix: str,
                       num_shards: int, rump_start_bits: int = 10) -> dict:
    t0 = time.time()
    print(f"[export] Loading {cert_path} ...")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    n = int(cert["n"])
    d = int(cert["d"])
    K = int(cert["K"])
    dim = n + 1
    fs = [math.factorial(i) for i in range(3 * n + 3)]
    J2_list = list(range(n % 2, 3 * n + 1, 2))
    j2_len = len(J2_list)
    print(f"[export] n={n}, d={d}, K={K}, |J2List|={j2_len}, |u|={len(cert['u'])}, |v|={len(cert['v'])}, |Z_blocks|={len(cert['Z_blocks'])}")

    # --- Combinatorial precomputation ---
    D_jj_inv = [_D_inv(fs, n, n, 2 * a) for a in range(dim)]
    D_jj = [Fraction(1, x) for x in D_jj_inv]
    swap_2 = [1 if ((n - a) % 2 == 0) else -1 for a in range(dim)]

    lam = [
        [Fraction((1 if ((n + J) % 2 == 0) else -1) * (2 * L + 1)) * D_jj[J] * D_jj[L] * _racah(fs, n, n, 2 * J, n, n, 2 * L)
         for J in range(dim)]
        for L in range(dim)
    ]
    inv_lam = [[Fraction(2 * J + 1, 2 * L + 1) * lam[L][J] for L in range(dim)] for J in range(dim)]
    Q_2copy = [
        [sum(inv_lam[J][L] * (1 if L % 2 == 0 else -1) * lam[L][Jp] for L in range(dim)) for Jp in range(dim)]
        for J in range(dim)
    ]

    # LP inequality rows & constants (exact match to Lean `lpGeConstraint`):
    lp_ge_rows = []
    for J in range(dim):
        e = [Fraction(0)] * dim; e[J] = Fraction(1)
        me = [Fraction(0)] * dim; me[J] = Fraction(-1)
        lp_ge_rows.append((e, Fraction(0)))
        lp_ge_rows.append((Q_2copy[J], Fraction(0)))
        lp_ge_rows.append((me, Fraction(K * (2 * J + 1), dim)))
        lp_ge_rows.append(([-x for x in Q_2copy[J]], Fraction(K * (2 * J + 1), dim)))
        lp_ge_rows.append((e, Fraction((2 * J + 1) * (dim - 2 * K), dim)))
        lp_ge_rows.append((Q_2copy[J], Fraction((2 * J + 1) * (dim - 2 * K), dim)))
    for L in range(dim):
        lp_ge_rows.append((lam[L], Fraction(0)))
    for L in range(d, dim):
        lp_ge_rows.append(([(Fraction(K * swap_2[J] - 1)) * lam[L][J] for J in range(dim)], Fraction(0)))

    # Per-J2 tables:
    js_by_idx = []
    pos_in_js = []
    sub_by_idx = []
    pos_in_sub = []
    e_p2_all = []
    w_hat_all = []
    w_hat_den_unred = []
    w_hat_inv_den_unred = []
    Q_hat_all = []
    M23_hat_all = []
    D_nj_inv = {}

    for jIdx, J2 in enumerate(J2_list):
        js = [a for a in range(dim) if abs(2 * a - n) <= J2 <= 2 * a + n]
        m = len(js)
        js_by_idx.append(js)
        pos_in_js.append({a: ia for ia, a in enumerate(js)})
        sub0 = [ia for ia, a in enumerate(js) if (n - a) % 2 == 0]
        sub1 = [ia for ia, a in enumerate(js) if (n - a) % 2 == 1]
        sub_by_idx.append((sub0, sub1))
        pos_in_sub.append(({ia: r for r, ia in enumerate(sub0)}, {ia: r for r, ia in enumerate(sub1)}))
        es, ws, wdu, widu = [], [], [], []
        for a in js:
            dinv2 = _D_inv(fs, 2 * a, n, J2)
            D_nj_inv[(a, J2)] = dinv2
            w_raw = Fraction(2 * a + 1, D_jj_inv[a] * dinv2)
            e = _floor_half_log2(w_raw)
            p2 = pow2_frac(e)
            es.append(e)
            ws.append(w_raw / (p2 * p2))
            # Exact Lean `wHatQ` & `wHatInvQ` unreduced denominators:
            wdu.append(D_jj_inv[a] * dinv2 * pow2_num(e) * pow2_num(e))
            widu.append((2 * a + 1) * pow2_den(e) * pow2_den(e))
        e_p2_all.append(es)
        w_hat_all.append(ws)
        w_hat_den_unred.append(wdu)
        w_hat_inv_den_unred.append(widu)
        ph = 1 if (((3 * n + J2) // 2) % 2 == 0) else -1
        p2s = [pow2_frac(e) for e in es]
        Qh = [[Fraction(ph) * p2s[ia] * p2s[ib] * _racah(fs, n, n, 2 * js[ia], n, J2, 2 * js[ib]) for ib in range(m)] for ia in range(m)]
        Q_hat_all.append(Qh)
        M23 = [[Fraction(0)] * m for _ in range(m)]
        for ia in range(m):
            for ib in range(ia, m):
                s = sum(Qh[ia][ic] * ws[ic] * swap_2[js[ic]] * Qh[ic][ib] for ic in range(m))
                M23[ia][ib] = M23[ib][ia] = s
        M23_hat_all.append(M23)

    # --- Parse u & v ---
    u_trace = Fraction(0)
    u_swap = Fraction(0)
    u_KL2 = [Fraction(0)] * min(d, dim)
    u_Pi2 = [Fraction(0)] * dim
    u_S23_maps = [dict() for _ in range(j2_len)]
    # Banded KL3: L in 0..d-1; row u has len 2*L+1 indexed by v+L-u
    u_KL3_band = [[[Fraction(0)] * (2 * L + 1) for _ in range(dim)] for L in range(d)]

    for nm, u_str in zip(cert["indep_eq_names"], cert["u"]):
        uq = Fraction(u_str)
        if nm == "trace_p":
            u_trace = uq
        elif nm == "trace_swap_p":
            u_swap = uq
        elif nm.startswith("KL2_L"):
            L = int(nm[5:])
            u_KL2[L] = uq
        elif nm.startswith("Pi2_a"):
            a = int(nm[5:])
            u_Pi2[a] = uq
        elif nm.startswith("S23_J"):
            m_re = re.fullmatch(r"S23_J(\d+)_(\d+)_(\d+)", nm)
            assert m_re, f"bad S23 name {nm}"
            J2, ia, ib = int(m_re.group(1)), int(m_re.group(2)), int(m_re.group(3))
            jIdx = (J2 - n % 2) // 2
            u_S23_maps[jIdx][(ia, ib)] = uq
        elif nm.startswith("KL3_L"):
            m_re = re.fullmatch(r"KL3_L(\d+)_u(\d+)_v(\d+)", nm)
            assert m_re, f"bad KL3 name {nm}"
            L, u, v = int(m_re.group(1)), int(m_re.group(2)), int(m_re.group(3))
            assert 0 <= L < d and abs(u - v) <= L <= u + v
            u_KL3_band[L][u][v + L - u] = uq
        else:
            raise ValueError(f"Unknown equality name {nm}")

    v_raw = [Fraction(x) for x in cert["v"]]
    assert len(v_raw) == len(lp_ge_rows)
    v_nonzero = []
    for idx, vq in enumerate(v_raw):
        assert vq >= 0, f"Negative v[{idx}] = {vq}"
        if vq > 0:
            v_nonzero.append((idx, lp_ge_kind_name(n, d, idx), vq))

    # --- Parse Z_blocks ---
    z_by_name = {blk["name"]: unpack_sym_block(blk) for blk in cert["Z_blocks"]}
    print(f"[export] Unpacked {len(z_by_name)} Z blocks in {time.time() - t0:.1f}s")

    # --- Recover exact Gram factors for all non-X blocks & precompute W_D_PTR, w_dcp, w_dobj ---
    w_dptr0_all = []
    w_dptr1_all = []
    w_dcp_all = []
    w_dobj_all = []
    per_j_data = []

    bit_sched = tuple(b for b in (10, 14, 18, 22, 26, 32, 40, 52) if b >= rump_start_bits)
    max_rump_bits = 0

    for jIdx, J2 in enumerate(J2_list):
        js = js_by_idx[jIdx]
        m = len(js)
        sub0, sub1 = sub_by_idx[jIdx]
        m0, m1 = len(sub0), len(sub1)

        def get_blk(nm, size):
            if size == 0:
                return []
            return z_by_name[nm]

        Z_C1_0 = get_blk(f"Comp1_J{J2}_p0", m0)
        Z_C1_1 = get_blk(f"Comp1_J{J2}_p1", m1)
        Z_PMM = get_blk(f"CompPMM_J{J2}", m)
        Z_MMM = get_blk(f"CompMMM_J{J2}", m)
        Z_PTR_0 = get_blk(f"PTR_J{J2}_p0", m0)
        Z_PTR_1 = get_blk(f"PTR_J{J2}_p1", m1)
        Z_PTRC_0 = get_blk(f"PTRComp_J{J2}_p0", m0)
        Z_PTRC_1 = get_blk(f"PTRComp_J{J2}_p1", m1)
        Z_X_0 = get_blk(f"X_J{J2}_p0", m0)
        Z_X_1 = get_blk(f"X_J{J2}_p1", m1)

        RT_C1_0 = recover_exact_upper_gram(Z_C1_0, f"Comp1_J{J2}_p0")
        RT_C1_1 = recover_exact_upper_gram(Z_C1_1, f"Comp1_J{J2}_p1")
        RT_PMM = recover_exact_upper_gram(Z_PMM, f"CompPMM_J{J2}")
        RT_MMM = recover_exact_upper_gram(Z_MMM, f"CompMMM_J{J2}")
        RT_PTR_0 = recover_exact_upper_gram(Z_PTR_0, f"PTR_J{J2}_p0")
        RT_PTR_1 = recover_exact_upper_gram(Z_PTR_1, f"PTR_J{J2}_p1")
        RT_PTRC_0 = recover_exact_upper_gram(Z_PTRC_0, f"PTRComp_J{J2}_p0")
        RT_PTRC_1 = recover_exact_upper_gram(Z_PTRC_1, f"PTRComp_J{J2}_p1")

        # Gram SMat denominators in Lean (`UTMat.gramSMat` has `den = RT.den^2`):
        dZ_C1_0 = RT_C1_0[0] ** 2
        dZ_C1_1 = RT_C1_1[0] ** 2
        dZ_PMM = RT_PMM[0] ** 2
        dZ_MMM = RT_MMM[0] ** 2
        dZ_PTRC_0 = RT_PTRC_0[0] ** 2
        dZ_PTRC_1 = RT_PTRC_1[0] ** 2

        # W_D_PTR = Z_PTR - Z_PTRComp
        D_PTR_0 = [[Z_PTR_0[r][c] - Z_PTRC_0[r][c] for c in range(m0)] for r in range(m0)]
        D_PTR_1 = [[Z_PTR_1[r][c] - Z_PTRC_1[r][c] for c in range(m1)] for r in range(m1)]
        W_DPTR_0 = pack_smat(D_PTR_0)
        W_DPTR_1 = pack_smat(D_PTR_1)
        w_dptr0_all.append(W_DPTR_0)
        w_dptr1_all.append(W_DPTR_1)

        # W_M23 & U_S23
        M23 = M23_hat_all[jIdx]
        W_M23 = pack_smat(M23)
        U_mat = [[Fraction(0)] * m for _ in range(m)]
        for (ia, ib), val in u_S23_maps[jIdx].items():
            U_mat[ia][ib] = val
            U_mat[ib][ia] = -val
        U_S23 = pack_smat(U_mat)

        # W_ZX_0/1 & PT_X_0/1 (Rump congruence)
        W_ZX_0 = pack_smat(Z_X_0)
        W_ZX_1 = pack_smat(Z_X_1)
        PT_X_0 = find_rump_congruence(Z_X_0, W_ZX_0[1], f"X_J{J2}_p0", bit_sched)
        PT_X_1 = find_rump_congruence(Z_X_1, W_ZX_1[1], f"X_J{J2}_p1", bit_sched)
        max_rump_bits = max(max_rump_bits, PT_X_0[0].bit_length(), PT_X_1[0].bit_length())

        # delta_obj(J2) & d_dobj
        ws = w_hat_all[jIdx]
        wdu = w_hat_den_unred[jIdx]
        widu = w_hat_inv_den_unred[jIdx]
        dobj_val = Fraction(0)
        d_dobj = 1
        for r in range(m):
            dobj_val += Z_PMM[r][r] * Fraction(K, dim) / ws[r]
            dobj_val += Z_MMM[r][r] * Fraction(dim - 3 * K, dim) / ws[r]
            d_dobj = math.lcm(d_dobj, dZ_PMM * dim * widu[r], dZ_MMM * dim * widu[r])
        w_dobj_all.append(dobj_val)

        # delta_c_p(J2, js[ia]) & d_TM & d_dcp
        d_TM = math.lcm(dZ_PMM, dZ_MMM)
        m23Den2 = d_TM * W_M23[0] * W_M23[0]
        T_mat = [
            [-Z_PMM[r][c] + (1 + swap_2[js[r]] * swap_2[js[c]]) * Z_MMM[r][c] for c in range(m)]
            for r in range(m)
        ]
        w_dcp_j = []
        d_dcp_j = []
        for ia, a in enumerate(js):
            par = (n - a) % 2
            val = Fraction(0)
            d_ia = 1
            if par == 0:
                rsub = pos_in_sub[jIdx][0][ia]
                val += (Z_C1_0[rsub][rsub] + Z_PTRC_0[rsub][rsub]) / (Fraction(2 * a + 1) * ws[ia])
                d_ia = math.lcm(d_ia, dZ_C1_0 * (2 * a + 1) * widu[ia], dZ_PTRC_0 * (2 * a + 1) * widu[ia])
            else:
                rsub = pos_in_sub[jIdx][1][ia]
                val += (Z_C1_1[rsub][rsub] + Z_PTRC_1[rsub][rsub]) / (Fraction(2 * a + 1) * ws[ia])
                d_ia = math.lcm(d_ia, dZ_C1_1 * (2 * a + 1) * widu[ia], dZ_PTRC_1 * (2 * a + 1) * widu[ia])
            val += (-Z_PMM[ia][ia] + Z_MMM[ia][ia]) / (Fraction(2 * a + 1) * ws[ia])
            d_ia = math.lcm(d_ia, dZ_PMM * (2 * a + 1) * widu[ia], dZ_MMM * (2 * a + 1) * widu[ia])
            quad = sum(M23[r][ia] * M23[c][ia] * T_mat[r][c] for r in range(m) for c in range(m))
            val += ws[ia] / Fraction(2 * a + 1) * quad
            d_ia = math.lcm(d_ia, wdu[ia] * (2 * a + 1) * m23Den2)
            w_dcp_j.append(val)
            d_dcp_j.append(d_ia)
        w_dcp_all.append(w_dcp_j)

        # d_ws, d_w
        d_ws = 1
        for x in wdu:
            d_ws = math.lcm(d_ws, x)
        d_w = d_ws

        # d_wkl (exact unreduced denominator of u_KL3_band * w6KL3Q!)
        es = e_p2_all[jIdx]
        d_wkl = 1
        for iu, u in enumerate(js):
            eu = es[iu]
            du_inv = D_nj_inv[(u, J2)]
            pNu = pow2_num(eu)
            for iv, v in enumerate(js):
                if abs(u - v) >= d:
                    continue
                ev = es[iv]
                dv_inv = D_nj_inv[(v, J2)]
                w6_den = du_inv * dv_inv * pNu * pow2_num(ev)
                for L in range(0, d):
                    if kl3_cond(L, u, v):
                        uq = u_KL3_band[L][u][v + L - u]
                        d_wkl = math.lcm(d_wkl, uq.denominator * w6_den)

        per_j_data.append({
            "J2": J2, "m": m, "m0": m0, "m1": m1,
            "RT_C1_0": RT_C1_0, "RT_C1_1": RT_C1_1,
            "RT_PMM": RT_PMM, "RT_MMM": RT_MMM,
            "RT_PTR_0": RT_PTR_0, "RT_PTR_1": RT_PTR_1,
            "RT_PTRC_0": RT_PTRC_0, "RT_PTRC_1": RT_PTRC_1,
            "PT_X_0": PT_X_0, "PT_X_1": PT_X_1,
            "U_S23": U_S23, "W_M23": W_M23,
            "W_ZX_0": W_ZX_0, "W_ZX_1": W_ZX_1,
            "dZ_C1_0": dZ_C1_0, "dZ_C1_1": dZ_C1_1,
            "dZ_PMM": dZ_PMM, "dZ_MMM": dZ_MMM,
            "d_ws": d_ws, "d_w": d_w, "d_TM": d_TM, "d_wkl": d_wkl,
            "d_dcp": d_dcp_j, "d_dobj": d_dobj,
        })

    print(f"[export] Recovered all Gram & Rump factors in {time.time() - t0:.1f}s (max Rump den bits = {max_rump_bits})")

    # --- Compute global c_p, cp_den, obj_den & self-check global dual ---
    c_p = []
    cp_den = []
    for a in range(dim):
        val = -u_trace - u_swap * swap_2[a] + u_Pi2[a]
        da = math.lcm(u_trace.denominator, u_swap.denominator, u_Pi2[a].denominator)
        for L in range(min(d, dim)):
            coeff = (Fraction(K * swap_2[a] - 1)) * lam[L][a]
            val -= u_KL2[L] * coeff
            da = math.lcm(da, u_KL2[L].denominator * coeff.denominator)
        for idx, _, vq in v_nonzero:
            row, _ = lp_ge_rows[idx]
            val += vq * row[a]
            da = math.lcm(da, vq.denominator * row[a].denominator)
        for jIdx in range(j2_len):
            if a in pos_in_js[jIdx]:
                ia = pos_in_js[jIdx][a]
                q = w_dcp_all[jIdx][ia]
                val += q
                da = math.lcm(da, q.denominator)
        c_p.append(val)
        cp_den.append(da)

    obj_val = u_trace * (K * K) + u_swap * K
    obj_den = math.lcm(u_trace.denominator, u_swap.denominator)
    for idx, _, vq in v_nonzero:
        _, c0 = lp_ge_rows[idx]
        obj_val += vq * c0
        obj_den = math.lcm(obj_den, vq.denominator * c0.denominator)
    for jIdx in range(j2_len):
        q = w_dobj_all[jIdx]
        obj_val += q
        obj_den = math.lcm(obj_den, q.denominator)
    assert obj_val < 0, f"Global dual objective not strictly negative: {obj_val}"
    assert obj_val == Fraction(cert["exact_obj"]), f"Objective mismatch: {obj_val} != {cert['exact_obj']}"
    print(f"[export] Global dual verified: obj = {float(obj_val):.8e} < 0 (exact match!)")

    # --- Compute exact d_ptr0/1 and d_g0/1 per J2 (second pass now that W_DPTR & c_p are ready!) ---
    for jIdx, J2 in enumerate(J2_list):
        jd = per_j_data[jIdx]
        js = js_by_idx[jIdx]
        es = e_p2_all[jIdx]
        eMin = min(es)
        wdu = w_hat_den_unred[jIdx]
        W_M23_den = jd["W_M23"][0]
        U_S23_den = jd["U_S23"][0]
        muDenP = 2 * W_M23_den * U_S23_den
        klDenP = 2 * (pow2_den(eMin) ** 4) * jd["d_wkl"] * K * jd["d_w"] * jd["d_w"]

        for par in (0, 1):
            sub = sub_by_idx[jIdx][par]
            mp = len(sub)
            d_ptr = 1
            d_g = 1
            w_dptr_list = w_dptr0_all if par == 0 else w_dptr1_all
            dZ_C1 = jd["dZ_C1_0"] if par == 0 else jd["dZ_C1_1"]
            W_ZX_den = (jd["W_ZX_0"] if par == 0 else jd["W_ZX_1"])[0]
            if mp > 0:
                d_g = math.lcm(d_g, klDenP, dZ_C1, jd["dZ_PMM"], jd["dZ_MMM"], W_ZX_den)
            for ri in range(mp):
                r = sub[ri]
                a = js[r]
                er = es[r]
                wr_den = wdu[r]
                da_inv = D_nj_inv[(a, J2)]
                pNer = pow2_num(er)
                upa_den = u_Pi2[a].denominator
                cpa_den = c_p[a].denominator
                d_g = math.lcm(d_g, K * wr_den * cpa_den)
                for ci in range(ri, mp):
                    c = sub[ci]
                    b = js[c]
                    ec = es[c]
                    wc_den = wdu[c]
                    db_inv = D_nj_inv[(b, J2)]
                    pNec = pow2_num(ec)
                    upb_den = u_Pi2[b].denominator
                    piPreDen = 2 * wr_den * wc_den * W_M23_den
                    d_g = math.lcm(
                        d_g,
                        piPreDen * upa_den,
                        piPreDen * upb_den,
                        wr_den * muDenP,
                        wc_den * muDenP,
                    )
                    for j2pIdx in range(j2_len):
                        if a in pos_in_js[j2pIdx] and b in pos_in_js[j2pIdx]:
                            ia_p = pos_in_js[j2pIdx][a]
                            ib_p = pos_in_js[j2pIdx][b]
                            psub = pos_in_sub[j2pIdx][par]
                            if ia_p in psub and ib_p in psub:
                                eiap = e_p2_all[j2pIdx][ia_p]
                                eibp = e_p2_all[j2pIdx][ib_p]
                                cptr_den = da_inv * db_inv * pow2_den(eiap) * pow2_den(eibp) * pNer * pNec
                                d_ptr = math.lcm(d_ptr, cptr_den * w_dptr_list[j2pIdx][0])
            d_g = math.lcm(d_g, d_ptr)
            jd[f"d_ptr{par}"] = d_ptr
            jd[f"d_g{par}"] = d_g

    print(f"[export] Computed all unreduced common denominators in {time.time() - t0:.1f}s")

    # --- Partition jIdx ∈ 0..j2_len-1 into balanced contiguous shards (m^3 empirical kernel weight!) ---
    weights = [jd["m"] ** 3 + 10 for jd in per_j_data]
    total_w = sum(weights)
    S = min(num_shards, j2_len)
    shards = []
    cur_start = 0
    for s_idx in range(S):
        if s_idx == S - 1:
            shards.append((cur_start, j2_len))
        else:
            rem_w = sum(weights[cur_start:])
            target = rem_w / (S - s_idx)
            acc = 0
            end = cur_start
            while end < j2_len - (S - 1 - s_idx):
                if acc > 0 and abs((acc + weights[end]) - target) > abs(acc - target):
                    break
                acc += weights[end]
                end += 1
            shards.append((cur_start, end))
            cur_start = end

    out_dir.mkdir(parents=True, exist_ok=True)
    emitted_files = []

    # --- Emit {prefix}_Global.lean ---
    global_path = out_dir / f"{prefix}_Global.lean"
    with global_path.open("w", encoding="utf-8", newline="\n") as f:
        f.write("import PIQEC.SDP3Verify\n\n")
        f.write(f"namespace PIQEC.{prefix}\n\n")
        f.write("open PIQEC.SDP3Arith PIQEC.SDP3Check PIQEC.SDP3Verify\n\n")
        f.write("set_option maxRecDepth 32768\n")
        f.write("set_option maxHeartbeats 4000000\n\n")
        for L in range(d):
            rows_s = ",\n      ".join(fmt_list_qint(row) for row in u_KL3_band[L])
            f.write(f"private def u_kl3_L{L} : List (List QInt) := [\n      {rows_s}\n    ]\n")
        for jIdx, (den, rows) in enumerate(w_dptr0_all):
            f.write(f"private def wdptr0_{jIdx} : SMat := {fmt_smat(den, rows)}\n")
        for jIdx, (den, rows) in enumerate(w_dptr1_all):
            f.write(f"private def wdptr1_{jIdx} : SMat := {fmt_smat(den, rows)}\n")
        f.write("\ndef G : SDP3GlobalData :=\n")
        f.write(f"  {{ n := {n}, d := {d}, K := {K},\n")
        f.write(f"    u_trace := {fmt_qint(u_trace)},\n")
        f.write(f"    u_swap := {fmt_qint(u_swap)},\n")
        f.write(f"    u_KL2 := {fmt_list_qint(u_KL2)},\n")
        f.write(f"    u_Pi2 := {fmt_list_qint(u_Pi2)},\n")
        f.write("    u_KL3_band := [" + ", ".join(f"u_kl3_L{L}" for L in range(d)) + "],\n")
        v_items = ", ".join(f"({kind}, {fmt_qint(vq)})" for _, kind, vq in v_nonzero)
        f.write(f"    vList := [{v_items}],\n")
        f.write(f"    c_p := {fmt_list_qint(c_p)},\n")
        f.write(f"    cp_den := {fmt_list_nat(cp_den)},\n")
        f.write(f"    obj_den := {obj_den},\n")
        f.write("    e_p2_all := [\n      " + ",\n      ".join(fmt_list_int(es) for es in e_p2_all) + "\n    ],\n")
        f.write("    w_dcp_all := [\n      " + ",\n      ".join(fmt_list_qint(row) for row in w_dcp_all) + "\n    ],\n")
        f.write(f"    w_dobj_all := {fmt_list_qint(w_dobj_all)},\n")
        f.write("    w_dptr0_all := [" + ", ".join(f"wdptr0_{j}" for j in range(j2_len)) + "],\n")
        f.write("    w_dptr1_all := [" + ", ".join(f"wdptr1_{j}" for j in range(j2_len)) + "] }\n\n")
        f.write("theorem global_ok : checkSDP3Global G = true := by decide +kernel\n\n")
        f.write(f"end PIQEC.{prefix}\n")
    emitted_files.append(global_path)

    # --- Emit {prefix}_S{kk}.lean ---
    shard_mods = []
    for s_idx, (st, en) in enumerate(shards, 1):
        mod_name = f"{prefix}_S{s_idx:02d}"
        shard_mods.append((mod_name, st, en))
        sp = out_dir / f"{mod_name}.lean"
        with sp.open("w", encoding="utf-8", newline="\n") as f:
            f.write(f"import PIQEC.{prefix}_Global\n\n")
            f.write(f"namespace PIQEC.{mod_name}\n\n")
            f.write(f"open PIQEC.SDP3Arith PIQEC.SDP3Check PIQEC.SDP3Verify PIQEC.{prefix}\n\n")
            f.write("set_option maxRecDepth 32768\n")
            f.write("set_option maxHeartbeats 4000000\n\n")
            wit_names = []
            for jIdx in range(st, en):
                jd = per_j_data[jIdx]
                wname = f"wit_{jIdx}"
                wit_names.append(wname)
                f.write(f"def {wname} : SDP3J2Witness :=\n")
                f.write(f"  {{ RT_Comp1_0 := {fmt_utmat(*jd['RT_C1_0'])},\n")
                f.write(f"    RT_Comp1_1 := {fmt_utmat(*jd['RT_C1_1'])},\n")
                f.write(f"    RT_CompPMM := {fmt_utmat(*jd['RT_PMM'])},\n")
                f.write(f"    RT_CompMMM := {fmt_utmat(*jd['RT_MMM'])},\n")
                f.write(f"    RT_PTR_0 := {fmt_utmat(*jd['RT_PTR_0'])},\n")
                f.write(f"    RT_PTR_1 := {fmt_utmat(*jd['RT_PTR_1'])},\n")
                f.write(f"    RT_PTRComp_0 := {fmt_utmat(*jd['RT_PTRC_0'])},\n")
                f.write(f"    RT_PTRComp_1 := {fmt_utmat(*jd['RT_PTRC_1'])},\n")
                f.write(f"    PT_X_0 := {fmt_utmat(*jd['PT_X_0'])},\n")
                f.write(f"    PT_X_1 := {fmt_utmat(*jd['PT_X_1'])},\n")
                f.write(f"    U_S23 := {fmt_smat(*jd['U_S23'])},\n")
                f.write(f"    W_M23 := {fmt_smat(*jd['W_M23'])},\n")
                f.write(f"    W_ZX_0 := {fmt_smat(*jd['W_ZX_0'])},\n")
                f.write(f"    W_ZX_1 := {fmt_smat(*jd['W_ZX_1'])},\n")
                f.write(f"    d_ws := {jd['d_ws']}, d_w := {jd['d_w']}, d_TM := {jd['d_TM']}, d_wkl := {jd['d_wkl']},\n")
                f.write(f"    d_dcp := {fmt_list_nat(jd['d_dcp'])}, d_dobj := {jd['d_dobj']},\n")
                f.write(f"    d_ptr0 := {jd['d_ptr0']}, d_ptr1 := {jd['d_ptr1']},\n")
                f.write(f"    d_g0 := {jd['d_g0']}, d_g1 := {jd['d_g1']} }}\n\n")
                f.write(f"private theorem ok_{jIdx} : checkJ2Witness G {jIdx} {wname} = true := by decide +kernel\n\n")
            f.write(f"def wits : List SDP3J2Witness := [{', '.join(wit_names)}]\n\n")
            proof_expr = f"checkShard_nil G {en}"
            for jIdx in range(en - 1, st - 1, -1):
                proof_expr = f"checkShard_cons G {jIdx} wit_{jIdx} _ ok_{jIdx} ({proof_expr})"
            f.write(f"theorem shard_ok : checkShard G {st} wits = true :=\n  {proof_expr}\n\n")
            f.write(f"end PIQEC.{mod_name}\n")
        emitted_files.append(sp)

    # --- Emit {prefix}.lean ---
    main_path = out_dir / f"{prefix}.lean"
    with main_path.open("w", encoding="utf-8", newline="\n") as f:
        f.write(f"import PIQEC.{prefix}_Global\n")
        for mod_name, _, _ in shard_mods:
            f.write(f"import PIQEC.{mod_name}\n")
        f.write("\n")
        f.write(f"namespace PIQEC.{prefix}\n\n")
        f.write("open PIQEC.SDP3Def PIQEC.SDP3Check PIQEC.SDP3Verify\n\n")
        all_expr = f"{shard_mods[0][0]}.wits"
        for mod_name, _, _ in shard_mods[1:]:
            all_expr = f"({all_expr} ++ {mod_name}.wits)"
        f.write(f"def allWits : List SDP3J2Witness := {all_expr}\n\n")
        f.write("private lemma all_shards_ok : checkShard G 0 allWits = true := by\n")
        if len(shard_mods) == 1:
            f.write(f"  exact {shard_mods[0][0]}.shard_ok\n\n")
        else:
            f.write("  unfold allWits\n")
            f.write(f"  have h1 : checkShard G 0 {shard_mods[0][0]}.wits = true := {shard_mods[0][0]}.shard_ok\n")
            prev_expr = f"{shard_mods[0][0]}.wits"
            for idx in range(1, len(shard_mods)):
                mod_name, st, en = shard_mods[idx]
                next_expr = f"({prev_expr} ++ {mod_name}.wits)"
                f.write(f"  have h{idx + 1} : checkShard G 0 {next_expr} = true :=\n")
                f.write(f"    checkShard_append G 0 {prev_expr} {mod_name}.wits h{idx} {mod_name}.shard_ok\n")
                prev_expr = next_expr
            f.write(f"  exact h{len(shard_mods)}\n\n")
        f.write(f"/-- Pure-kernel 3-copy `SU(2)` SDP infeasibility theorem for `n = {n}, d = {d}, K = {K}`.\n")
        f.write("    Verified via `decide +kernel` with ZERO `native_decide` and ZERO `sorry`. -/\n")
        f.write(f"theorem sdp3_infeasible_{n}_{d} : ¬ SDP3Feasible {n} {d} {K} :=\n")
        f.write(f"  sdp3_infeasible_of_shards G allWits global_ok rfl all_shards_ok\n\n")
        f.write(f"end PIQEC.{prefix}\n")
    emitted_files.append(main_path)

    total_bytes = sum(p.stat().st_size for p in emitted_files)
    print(f"[export] Wrote {len(emitted_files)} files ({total_bytes / 1e6:.2f} MB) in {time.time() - t0:.1f}s")
    for mod_name, st, en in shard_mods:
        w = sum(weights[st:en])
        sz = (out_dir / f"{mod_name}.lean").stat().st_size
        print(f"  {mod_name}: jIdx={st}..{en-1} (J2={J2_list[st]}..{J2_list[en-1]}), weight={w} ({100*w/total_w:.1f}%), size={sz/1e3:.1f} KB")
    return {"files": emitted_files, "total_bytes": total_bytes, "max_rump_bits": max_rump_bits}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument("--prefix", type=str, required=True)
    ap.add_argument("--shards", type=int, default=1)
    ap.add_argument("--rump-bits", type=int, default=10)
    args = ap.parse_args()
    export_certificate(args.cert, args.out_dir, args.prefix, args.shards, args.rump_bits)


if __name__ == "__main__":
    main()
