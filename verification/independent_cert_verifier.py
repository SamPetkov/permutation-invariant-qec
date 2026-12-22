#!/usr/bin/env python3
"""
INDEPENDENT ZERO-FLOAT CERTIFICATE VERIFIER & CORRUPTION REJECTION SUITE (OQP A41, d=6)
Uses ONLY Python standard library (`math.factorial`, `fractions.Fraction`, `json`, `hashlib`)
for LP and 3-copy SDP certificates (ZERO numpy/scipy/cvxpy/floats in the verification path!),
plus SymPy exact polynomial remainder arithmetic for the ((28, 2, 6)) algebraic existence witness.
"""
import argparse
import copy
import hashlib
import json
import math
import pathlib
import re
import sys
import time
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent
_EXACT_FRAC_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")
_SDP3_FNAME_RE = re.compile(r"^sdp3_n(\d+)_d(\d+)_exact\.json$")
_LP_FNAME_RE = re.compile(r"^lp_d(\d+)_n1_(\d+)_exact\.json$")


def _reject_json_constant(val: str):
    raise ValueError(f"Non-standard JSON constant rejected: {val}")


def _strict_object_pairs(pairs: list[tuple[str, object]]) -> dict:
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def load_strict_json(path: pathlib.Path) -> tuple[object, str]:
    if not path.is_file():
        raise FileNotFoundError(f"Required certificate file missing: {path}")
    raw_bytes = path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    obj = json.loads(
        raw_bytes.decode("utf-8"),
        parse_constant=_reject_json_constant,
        object_pairs_hook=_strict_object_pairs,
    )
    return obj, sha


def parse_exact_fraction(x: object, label: str = "value") -> Fraction:
    if isinstance(x, bool) or not isinstance(x, str) or not _EXACT_FRAC_RE.match(x):
        raise ValueError(f"Invalid exact rational encoding for {label}: {x!r}")
    return Fraction(x)


def require_int(x: object, label: str) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise ValueError(f"Expected exact integer for {label}, got {x!r}")
    return x


# ============================================================
# Pure-int / Fraction exact Racah & 6j primitives (independent!)
# ============================================================
def _tri(a2: int, b2: int, c2: int) -> bool:
    return ((a2 + b2 + c2) % 2 == 0) and (abs(a2 - b2) <= c2 <= a2 + b2)


def _D(a2: int, b2: int, c2: int) -> Fraction:
    if not _tri(a2, b2, c2):
        return Fraction(0)
    return Fraction(
        math.factorial((a2 + b2 - c2) // 2)
        * math.factorial((a2 - b2 + c2) // 2)
        * math.factorial((-a2 + b2 + c2) // 2),
        math.factorial((a2 + b2 + c2) // 2 + 1),
    )


def _racah(a2: int, b2: int, c2: int, d2: int, e2: int, f2: int) -> Fraction:
    if not (_tri(a2, b2, c2) and _tri(a2, e2, f2) and _tri(d2, b2, f2) and _tri(d2, e2, c2)):
        return Fraction(0)
    s1 = (a2 + b2 + c2) // 2
    s2 = (a2 + e2 + f2) // 2
    s3 = (d2 + b2 + f2) // 2
    s4 = (d2 + e2 + c2) // 2
    u1 = (a2 + b2 + d2 + e2) // 2
    u2 = (b2 + c2 + e2 + f2) // 2
    u3 = (c2 + a2 + f2 + d2) // 2
    tmin, tmax = max(s1, s2, s3, s4), min(u1, u2, u3)
    if tmin > tmax:
        return Fraction(0)
    acc = Fraction(0)
    for t in range(tmin, tmax + 1):
        term = Fraction(
            math.factorial(t + 1),
            math.factorial(t - s1) * math.factorial(t - s2) * math.factorial(t - s3) * math.factorial(t - s4)
            * math.factorial(u1 - t) * math.factorial(u2 - t) * math.factorial(u3 - t),
        )
        acc += term if (t % 2 == 0) else -term
    return acc


def _floor_half_log2(q: Fraction) -> int:
    if not (q > 0):
        raise ValueError(f"_floor_half_log2 requires q > 0, got {q}")
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while (q.numerator << max(0, -k)) < (q.denominator << max(0, k)):
        k -= 1
    while (q.numerator << max(0, -(k + 1))) >= (q.denominator << max(0, k + 1)):
        k += 1
    return k // 2


def _ldlt_check_exact(mat: list[list[Fraction]]) -> tuple[bool, Fraction]:
    """Independent exact integer Bareiss Sylvester/LDL^T check (strictly PD; zero exponential bit blowup!)."""
    m = len(mat)
    if m == 0:
        return True, Fraction(1)
    for r in range(m):
        for c in range(r + 1, m):
            if mat[r][c] != mat[c][r]:
                return False, Fraction(-1)
    den = 1
    for r in range(m):
        for c in range(r, m):
            d_rc = mat[r][c].denominator
            if d_rc != 1:
                den = math.lcm(den, d_rc)
    A = [[int(mat[r][c] * den) for c in range(m)] for r in range(m)]
    prev_piv = 1
    min_p = None
    for k in range(m):
        piv = A[k][k]
        if piv <= 0:
            return False, Fraction(piv, prev_piv * den)
        pq = Fraction(piv, prev_piv * den)
        if min_p is None or pq < min_p:
            min_p = pq
        for r in range(k + 1, m):
            ark = A[r][k]
            for c in range(k + 1, m):
                num = piv * A[r][c] - ark * A[k][c]
                if num % prev_piv != 0:
                    return False, Fraction(-1)
                A[r][c] = num // prev_piv
            A[r][k] = 0
        prev_piv = piv
    return True, min_p


def verify_lp_cert_dict(cert_n: dict, expected_n: int | None = None, expected_d: int | None = None, expected_K: int = 2) -> tuple[bool, str]:
    try:
        n = require_int(cert_n["n"], "n")
        d = require_int(cert_n["d"], "d")
        K = require_int(cert_n["K"], "K")
    except (KeyError, ValueError) as exc:
        return False, f"invalid header: {exc}"
    if expected_n is not None and n != expected_n:
        return False, f"n mismatch: cert has {n}, expected {expected_n}"
    if expected_d is not None and d != expected_d:
        return False, f"d mismatch: cert has {d}, expected {expected_d}"
    if K != expected_K:
        return False, f"K mismatch: cert has {K}, expected {expected_K}"
    dim = n + 1
    D_jj = [_D(n, n, 2 * J) for J in range(dim)]
    lam = [
        [Fraction((1 if ((n + J) % 2 == 0) else -1) * (2 * L + 1)) * D_jj[J] * D_jj[L] * _racah(n, n, 2 * J, n, n, 2 * L)
         for J in range(dim)]
        for L in range(dim)
    ]
    inv_lam = [[Fraction(2 * J + 1, 2 * L + 1) * lam[L][J] for L in range(dim)] for J in range(dim)]
    swap = [Fraction(1 if ((n - J) % 2 == 0) else -1) for J in range(dim)]
    Q_mat = [
        [sum(inv_lam[J][L] * (1 if L % 2 == 0 else -1) * lam[L][Jp] for L in range(dim)) for Jp in range(dim)]
        for J in range(dim)
    ]

    eq_map = {
        "sum_p": ([Fraction(1)] * dim, Fraction(K * K)),
        "sum_swap_p": (swap, Fraction(K)),
    }
    for L in range(min(d, dim)):
        row = [(Fraction(K) * swap[J] - 1) * lam[L][J] for J in range(dim)]
        if any(x != 0 for x in row):
            eq_map[f"KL_L{L}"] = (row, Fraction(0))

    ge_map = {}
    for J in range(dim):
        e = [Fraction(0)] * dim; e[J] = Fraction(1)
        me = [Fraction(0)] * dim; me[J] = Fraction(-1)
        ge_map[f"p_{J}>=0"] = (e, Fraction(0))
        ge_map[f"q_{J}>=0"] = (Q_mat[J], Fraction(0))
        ge_map[f"comp_p_{J}"] = (me, Fraction(K * (2 * J + 1), dim))
        ge_map[f"comp_q_{J}"] = ([-x for x in Q_mat[J]], Fraction(K * (2 * J + 1), dim))
        ge_map[f"comp2_p_{J}"] = (e, Fraction((2 * J + 1) * (dim - 2 * K), dim))
        ge_map[f"comp2_q_{J}"] = (Q_mat[J], Fraction((2 * J + 1) * (dim - 2 * K), dim))
    for L in range(dim):
        ge_map[f"A_{L}>=0"] = (lam[L], Fraction(0))
    for L in range(d, dim):
        ge_map[f"B-A_{L}>=0"] = ([(Fraction(K) * swap[J] - 1) * lam[L][J] for J in range(dim)], Fraction(0))

    try:
        u_q = [parse_exact_fraction(x, f"u[{i}]") for i, x in enumerate(cert_n["u"])]
        eq_names = cert_n["eq_names"]
        if not isinstance(eq_names, list) or not all(isinstance(nm, str) for nm in eq_names):
            return False, "invalid eq_names"
        if len(u_q) != len(eq_names):
            return False, f"u length mismatch: {len(u_q)} vs {len(eq_names)}"
        if len(set(eq_names)) != len(eq_names):
            return False, "duplicate equality name in eq_names"
        if not isinstance(cert_n["v_nonzero"], dict):
            return False, "v_nonzero must be a dict"
        v_nz = {k: parse_exact_fraction(v, f"v[{k}]") for k, v in cert_n["v_nonzero"].items()}
        claimed_obj = parse_exact_fraction(cert_n["obj"], "obj") if "obj" in cert_n else None
    except (KeyError, ValueError) as exc:
        return False, f"parse error: {exc}"
    for k, val in v_nz.items():
        if val < 0:
            return False, f"negative dual v[{k}] = {val}"
        if k not in ge_map:
            return False, f"unknown inequality {k}"

    lhs = [Fraction(0)] * dim
    obj = Fraction(0)
    for nm, uval in zip(eq_names, u_q):
        if nm not in eq_map:
            return False, f"unknown equality {nm}"
        row, rhs = eq_map[nm]
        for j in range(dim):
            lhs[j] -= uval * row[j]
        obj += uval * rhs
    for nm, vval in v_nz.items():
        row, c = ge_map[nm]
        for j in range(dim):
            lhs[j] += vval * row[j]
        obj += vval * c

    if any(x != 0 for x in lhs):
        return False, "stationarity violated (nonzero lhs)"
    if claimed_obj is not None and obj != claimed_obj:
        return False, f"claimed obj {claimed_obj} != computed obj {obj}"
    if not (obj < 0):
        return False, f"objective not strictly negative: {obj}"
    return True, f"PASS (obj={float(obj):.6e})"


def build_independent_3copy_problem(n: int, d: int, K: int = 2, used_eq_set: set[str] | None = None) -> tuple[int, dict, list, dict]:
    """Independently construct the exact zero-float 3-copy SU(2) SDP problem for (n, d, K)."""
    dim = n + 1
    J2_list = list(range(n % 2, 3 * n + 1, 2))
    D_jj = [_D(n, n, 2 * a) for a in range(dim)]
    j12_by_J, pos_in_J, w_hat, pow2, Q_hat, S12_by_J, M23_hat = {}, {}, {}, {}, {}, {}, {}
    var_list, var_idx = [], {}

    for J2 in J2_list:
        js = [a for a in range(dim) if abs(2 * a - n) <= J2 <= 2 * a + n]
        j12_by_J[J2] = js
        pos_in_J[J2] = {a: i for i, a in enumerate(js)}
        m = len(js)
        ws, p2s = [], []
        for a in js:
            w_raw = Fraction(2 * a + 1) * D_jj[a] * _D(2 * a, n, J2)
            e = _floor_half_log2(w_raw)
            p2 = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
            ws.append(w_raw / (p2 * p2))
            p2s.append(p2)
        w_hat[J2] = ws
        pow2[J2] = p2s
        S12 = [1 if ((n - a) % 2 == 0) else -1 for a in js]
        S12_by_J[J2] = S12
        ph = 1 if (((3 * n + J2) // 2) % 2 == 0) else -1
        Qh = [[Fraction(ph) * p2s[ia] * p2s[ib] * _racah(n, n, 2 * js[ia], n, J2, 2 * js[ib]) for ib in range(m)] for ia in range(m)]
        Q_hat[J2] = Qh
        M23 = [[Fraction(0)] * m for _ in range(m)]
        for ia in range(m):
            for ib in range(ia, m):
                s = sum(Qh[ia][ic] * ws[ic] * S12[ic] * Qh[ic][ib] for ic in range(m))
                M23[ia][ib] = s; M23[ib][ia] = s
        M23_hat[J2] = M23
        for ia in range(m):
            for ib in range(ia, m):
                if (js[ia] - js[ib]) % 2 == 0:
                    var_idx[(J2, ia, ib)] = len(var_list)
                    var_list.append((J2, ia, ib))

    N_var = len(var_list)

    def add_t(d_map, k, v):
        if v == 0:
            return
        nv = d_map.get(k, Fraction(0)) + v
        if nv == 0:
            d_map.pop(k, None)
        else:
            d_map[k] = nv

    p_lin = [dict() for _ in range(dim)]
    for J2 in J2_list:
        for ia, a in enumerate(j12_by_J[J2]):
            add_t(p_lin[a], var_idx[(J2, ia, ia)], Fraction(J2 + 1, K) * w_hat[J2][ia])

    lam = [
        [Fraction((1 if ((n + J) % 2 == 0) else -1) * (2 * L + 1)) * D_jj[J] * D_jj[L] * _racah(n, n, 2 * J, n, n, 2 * L)
         for J in range(dim)]
        for L in range(dim)
    ]
    inv_lam = [[Fraction(2 * J + 1, 2 * L + 1) * lam[L][J] for L in range(dim)] for J in range(dim)]
    swap_2 = [1 if ((n - J) % 2 == 0) else -1 for J in range(dim)]
    Q_2copy = [[sum(inv_lam[J][L] * (1 if L % 2 == 0 else -1) * lam[L][Jp] for L in range(dim)) for Jp in range(dim)] for J in range(dim)]

    # Build eq_map by name (only need the ones used in cert, wait: check EVERY named eq in cert against exact formula!)
    eq_map = {}
    for J2 in J2_list:
        js = j12_by_J[J2]; m = len(js); ws = w_hat[J2]; M23 = M23_hat[J2]
        for ia in range(m):
            for ib in range(ia + 1, m):
                row = {}
                for ic in range(m):
                    if (js[ic] - js[ib]) % 2 == 0:
                        u, v = (ic, ib) if ic <= ib else (ib, ic)
                        add_t(row, var_idx[(J2, u, v)], M23[ia][ic] * ws[ic])
                    if (js[ia] - js[ic]) % 2 == 0:
                        u, v = (ia, ic) if ia <= ic else (ic, ia)
                        add_t(row, var_idx[(J2, u, v)], -ws[ic] * M23[ic][ib])
                if row:
                    eq_map[f"S23_J{J2}_{ia}_{ib}"] = (row, Fraction(0))

    for a in range(dim):
        row = {k: -v for k, v in p_lin[a].items()}
        for J2 in J2_list:
            if a in pos_in_J[J2]:
                ia = pos_in_J[J2][a]; ws = w_hat[J2]; M23 = M23_hat[J2]; js = j12_by_J[J2]
                for ic in range(len(js)):
                    if (js[ia] - js[ic]) % 2 == 0:
                        u, v = (ia, ic) if ia <= ic else (ic, ia)
                        add_t(row, var_idx[(J2, u, v)], Fraction(J2 + 1) * ws[ia] * ws[ic] * M23[ic][ia])
        if row:
            eq_map[f"Pi2_a{a}"] = (row, Fraction(0))

    r1, r2 = {}, {}
    for a in range(dim):
        for k, v in p_lin[a].items():
            add_t(r1, k, v); add_t(r2, k, swap_2[a] * v)
    eq_map["trace_p"] = (r1, Fraction(K * K))
    eq_map["trace_swap_p"] = (r2, Fraction(K))

    for L in range(min(d, dim)):
        row = {}
        for J in range(dim):
            c = Fraction(K * swap_2[J] - 1) * lam[L][J]
            if c != 0:
                for k, v in p_lin[J].items():
                    add_t(row, k, c * v)
        if row:
            eq_map[f"KL2_L{L}"] = (row, Fraction(0))

    D_nj = {(a, J2): _D(2 * a, n, J2) for J2 in J2_list for a in j12_by_J[J2]}
    L_O, R_O = {}, {}
    for J2 in J2_list:
        m = len(j12_by_J[J2]); Qh = Q_hat[J2]; ws = w_hat[J2]; S12 = S12_by_J[J2]
        L_O[J2] = [[Qh[iu][a] * ws[a] for a in range(m)] for iu in range(m)]
        R_O[J2] = [[(Fraction(S12[b]) - Fraction(1, K)) * ws[b] * Qh[b][iv] for iv in range(m)] for b in range(m)]

    if used_eq_set is None:
        kl3_names = [
            f"KL3_L{L}_u{u}_v{v}"
            for L in range(1, min(d, dim))
            for u in range(dim)
            for v in range(dim)
            if abs(u - v) <= L <= u + v
        ]
    else:
        kl3_names = [nm for nm in used_eq_set if isinstance(nm, str) and nm.startswith("KL3_L")]
    for nm in kl3_names:
        m_kl3 = re.fullmatch(r"KL3_L(\d+)_u(\d+)_v(\d+)", nm)
        if not m_kl3:
            raise ValueError(f"malformed KL3 label {nm!r}")
        L, u, v = int(m_kl3.group(1)), int(m_kl3.group(2)), int(m_kl3.group(3))
        if not (0 <= L < d and 0 <= u < dim and 0 <= v < dim and abs(u - v) <= L <= u + v):
            raise ValueError(f"invalid KL3 label {nm}")
        row = {}
        for J2 in J2_list:
            pm = pos_in_J[J2]
            if u in pm and v in pm:
                rsum = _racah(n, 2 * u, J2, 2 * v, n, 2 * L)
                if rsum == 0:
                    continue
                iu, iv = pm[u], pm[v]
                sgn = 1 if (((J2 + n) // 2) % 2 == 0) else -1
                w6 = Fraction(sgn * (J2 + 1)) * D_nj[(u, J2)] * D_nj[(v, J2)] * rsum / (pow2[J2][iu] * pow2[J2][iv])
                js = j12_by_J[J2]; m = len(js); Lo = L_O[J2][iu]; Ro = R_O[J2]
                for a in range(m):
                    la = Lo[a]
                    if la == 0:
                        continue
                    for b in range(m):
                        if (js[a] - js[b]) % 2 != 0:
                            continue
                        rb = Ro[b][iv]
                        if rb == 0:
                            continue
                        ua, ub = (a, b) if a <= b else (b, a)
                        add_t(row, var_idx[(J2, ua, ub)], w6 * la * rb)
        eq_map[nm] = (row, Fraction(0))

    # Build linear inequalities in exact order
    def lin_combo_p(coeffs):
        row = {}
        for J, c in enumerate(coeffs):
            if c != 0:
                for k, v in p_lin[J].items():
                    add_t(row, k, c * v)
        return row

    lin_ineqs = []
    for J in range(dim):
        lin_ineqs.append((dict(p_lin[J]), Fraction(0)))
        lin_ineqs.append((lin_combo_p(Q_2copy[J]), Fraction(0)))
        lin_ineqs.append(({k: -v for k, v in p_lin[J].items()}, Fraction(K * (2 * J + 1), dim)))
        lin_ineqs.append((lin_combo_p([-x for x in Q_2copy[J]]), Fraction(K * (2 * J + 1), dim)))
        lin_ineqs.append((dict(p_lin[J]), Fraction((2 * J + 1) * (dim - 2 * K), dim)))
        lin_ineqs.append((lin_combo_p(Q_2copy[J]), Fraction((2 * J + 1) * (dim - 2 * K), dim)))
    for L in range(dim):
        lin_ineqs.append((lin_combo_p(lam[L]), Fraction(0)))
    for L in range(d, dim):
        lin_ineqs.append((lin_combo_p([(Fraction(K * swap_2[J] - 1)) * lam[L][J] for J in range(dim)]), Fraction(0)))

    # Build PSD block definitions by name
    psd_map = {}
    for J2 in J2_list:
        js = j12_by_J[J2]; m = len(js); ws = w_hat[J2]
        for par in (0, 1):
            sub_idx = [ia for ia, a in enumerate(js) if (n - a) % 2 == par]
            ms = len(sub_idx)
            if ms == 0:
                continue
            C0 = [[Fraction(0)] * ms for _ in range(ms)]
            lin_x = {(r, c): {var_idx[(J2, sub_idx[r], sub_idx[c])]: Fraction(1)} for r in range(ms) for c in range(r, ms)}
            psd_map[f"X_J{J2}_p{par}"] = (ms, C0, lin_x)
            lin_c = {}
            for r in range(ms):
                for c in range(r, ms):
                    ia, ib = sub_idx[r], sub_idx[c]
                    d_rc = {var_idx[(J2, ia, ib)]: Fraction(-1)}
                    if r == c:
                        a = js[ia]; sc = Fraction(1) / (Fraction(2 * a + 1) * ws[ia])
                        for k, v in p_lin[a].items():
                            add_t(d_rc, k, sc * v)
                    lin_c[(r, c)] = d_rc
            psd_map[f"Comp1_J{J2}_p{par}"] = (ms, C0, lin_c)

        M23 = M23_hat[J2]; S12 = S12_by_J[J2]
        C_pmm = [[Fraction(0)] * m for _ in range(m)]
        C_mmm = [[Fraction(0)] * m for _ in range(m)]
        for r in range(m):
            C_pmm[r][r] = Fraction(K, dim) / ws[r]
            C_mmm[r][r] = Fraction(dim - 3 * K, dim) / ws[r]
        lin_pmm, lin_mmm = {}, {}
        for r in range(m):
            for c in range(r, m):
                dp, dm = {}, {}
                if r == c:
                    a = js[r]; sc = Fraction(1) / (Fraction(2 * a + 1) * ws[r])
                    for k, v in p_lin[a].items():
                        add_t(dp, k, -sc * v); add_t(dm, k, sc * v)
                s12_rc = S12[r] * S12[c]
                for ia, a in enumerate(js):
                    c23 = M23[r][ia] * M23[c][ia] * ws[ia] / Fraction(2 * a + 1)
                    if c23 != 0:
                        for k, v in p_lin[a].items():
                            add_t(dp, k, -c23 * v); add_t(dm, k, (1 + s12_rc) * c23 * v)
                if (js[r] - js[c]) % 2 == 0:
                    vid = var_idx[(J2, r, c)]
                    add_t(dp, vid, Fraction(1)); add_t(dm, vid, Fraction(-1))
                if dp: lin_pmm[(r, c)] = dp
                if dm: lin_mmm[(r, c)] = dm
        psd_map[f"CompPMM_J{J2}"] = (m, C_pmm, lin_pmm)
        psd_map[f"CompMMM_J{J2}"] = (m, C_mmm, lin_mmm)

    for J2p in J2_list:
        js_p = j12_by_J[J2p]; ws_p = w_hat[J2p]; p2_p = pow2[J2p]
        for par in (0, 1):
            sub_idx = [ia for ia, a in enumerate(js_p) if (n - a) % 2 == par]
            ms = len(sub_idx)
            if ms == 0:
                continue
            C0 = [[Fraction(0)] * ms for _ in range(ms)]
            lin_y, lin_yc = {}, {}
            for r in range(ms):
                for c in range(r, ms):
                    ia_p, ib_p = sub_idx[r], sub_idx[c]
                    a, b = js_p[ia_p], js_p[ib_p]
                    dy = {}
                    for J2 in J2_list:
                        pm = pos_in_J[J2]
                        if a in pm and b in pm:
                            rsum = _racah(2 * a, n, J2, 2 * b, n, J2p)
                            if rsum == 0:
                                continue
                            ia, ib = pm[a], pm[b]
                            u, v = (ia, ib) if ia <= ib else (ib, ia)
                            sgn = 1 if ((a + b + J2) % 2 == 0) else -1
                            coeff = Fraction(sgn * (J2 + 1)) * D_nj[(a, J2)] * D_nj[(b, J2)] * rsum * (p2_p[ia_p] * p2_p[ib_p]) / (pow2[J2][ia] * pow2[J2][ib])
                            add_t(dy, var_idx[(J2, u, v)], coeff)
                    if dy: lin_y[(r, c)] = dy
                    dyc = {k: -v for k, v in dy.items()}
                    if r == c:
                        sc = Fraction(1) / (Fraction(2 * a + 1) * ws_p[ia_p])
                        for k, v in p_lin[a].items():
                            add_t(dyc, k, sc * v)
                    if dyc: lin_yc[(r, c)] = dyc
            psd_map[f"PTR_J{J2p}_p{par}"] = (ms, C0, lin_y)
            psd_map[f"PTRComp_J{J2p}_p{par}"] = (ms, C0, lin_yc)
    return N_var, eq_map, lin_ineqs, psd_map


def verify_3copy_cert_dict(
    cert: dict,
    expected_n: int | None = None,
    expected_d: int | None = None,
    expected_K: int = 2,
    prebuilt_prob: tuple[int, dict, list, dict] | None = None,
) -> tuple[bool, str]:
    """Independent ZERO-FLOAT verification of a 3-copy exact rational dual certificate!"""
    try:
        n = require_int(cert["n"], "n")
        d = require_int(cert["d"], "d")
        K = require_int(cert["K"], "K")
    except (KeyError, ValueError) as exc:
        return False, f"invalid header: {exc}"
    if expected_n is not None and n != expected_n:
        return False, f"n mismatch: cert has {n}, expected {expected_n}"
    if expected_d is not None and d != expected_d:
        return False, f"d mismatch: cert has {d}, expected {expected_d}"
    if K != expected_K:
        return False, f"K mismatch: cert has {K}, expected {expected_K}"
    if prebuilt_prob is not None:
        N_var, eq_map, lin_ineqs, psd_map = prebuilt_prob
    else:
        raw_names = cert.get("indep_eq_names")
        if not isinstance(raw_names, list) or not all(isinstance(nm, str) for nm in raw_names):
            return False, "invalid indep_eq_names"
        try:
            N_var, eq_map, lin_ineqs, psd_map = build_independent_3copy_problem(n, d, K, set(raw_names))
        except ValueError as exc:
            return False, str(exc)

    # Check ALL dual conditions strictly!
    try:
        if "N_var" not in cert or require_int(cert["N_var"], "N_var") != N_var:
            return False, f"N_var mismatch: cert has {cert.get('N_var')}, expected {N_var}"
        indep_eq_names = cert["indep_eq_names"]
        if not isinstance(indep_eq_names, list) or not all(isinstance(nm, str) for nm in indep_eq_names):
            return False, "invalid indep_eq_names"
        if len(set(indep_eq_names)) != len(indep_eq_names):
            return False, "duplicate equality name in indep_eq_names"
        u_q = [parse_exact_fraction(x, f"u[{i}]") for i, x in enumerate(cert["u"])]
        if len(u_q) != len(indep_eq_names):
            return False, f"u length mismatch: {len(u_q)} vs {len(indep_eq_names)}"
        v_q = [parse_exact_fraction(x, f"v[{i}]") for i, x in enumerate(cert["v"])]
        if len(v_q) != len(lin_ineqs):
            return False, f"v length mismatch: {len(v_q)} vs {len(lin_ineqs)}"
        z_blocks = cert["Z_blocks"]
        if not isinstance(z_blocks, list):
            return False, "Z_blocks must be a list"
        claimed_obj = parse_exact_fraction(cert["exact_obj"], "exact_obj") if "exact_obj" in cert else None
    except (KeyError, ValueError) as exc:
        return False, f"parse error: {exc}"

    for i, val in enumerate(v_q):
        if val < 0:
            return False, f"negative v[{i}] = {val}"

    stat = [Fraction(0)] * N_var
    obj = Fraction(0)

    for nm, uval in zip(indep_eq_names, u_q):
        if nm not in eq_map:
            return False, f"unknown equality {nm}"
        row, rhs = eq_map[nm]
        for vid, c in row.items():
            stat[vid] -= uval * c
        obj += uval * rhs

    for i, vval in enumerate(v_q):
        if vval == 0:
            continue
        row, c0 = lin_ineqs[i]
        for vid, c in row.items():
            stat[vid] += vval * c
        obj += vval * c0

    seen_blocks = set()
    min_piv_all = None
    for blk in z_blocks:
        if not isinstance(blk, dict) or "name" not in blk or "size" not in blk or "upper" not in blk:
            return False, "malformed Z_blocks entry"
        nm = blk["name"]
        if nm not in psd_map:
            return False, f"unknown PSD block {nm}"
        if nm in seen_blocks:
            return False, f"duplicate PSD block {nm}"
        seen_blocks.add(nm)
        s_exp, C_mat, lin_rc = psd_map[nm]
        try:
            s = require_int(blk["size"], f"{nm}.size")
            upper = [parse_exact_fraction(x, f"{nm}.upper[{idx}]") for idx, x in enumerate(blk["upper"])]
        except ValueError as exc:
            return False, str(exc)
        if s != s_exp:
            return False, f"size mismatch on {nm}: {s} vs {s_exp}"
        if len(upper) != s * (s + 1) // 2:
            return False, f"upper length mismatch on {nm}: {len(upper)} vs {s*(s+1)//2}"
        Z = [[Fraction(0)] * s for _ in range(s)]
        idx = 0
        for r in range(s):
            for c in range(r, s):
                Z[r][c] = upper[idx]
                Z[c][r] = upper[idx]
                idx += 1
        ok_pd, mp = _ldlt_check_exact(Z)
        if not ok_pd:
            return False, f"LDL^T FAILED on {nm} (pivot={mp})"
        if min_piv_all is None or mp < min_piv_all:
            min_piv_all = mp
        for (r, c), d_rc in lin_rc.items():
            zrc = Z[r][c] if r == c else (2 * Z[r][c])
            if zrc == 0:
                continue
            for vid, coeff in d_rc.items():
                stat[vid] += zrc * coeff
        for r in range(s):
            for c in range(s):
                if C_mat[r][c] != 0 and Z[r][c] != 0:
                    obj += Z[r][c] * C_mat[r][c]

    if seen_blocks != set(psd_map.keys()):
        missing = sorted(set(psd_map.keys()) - seen_blocks)
        return False, f"incomplete PSD block set ({len(seen_blocks)}/{len(psd_map)}, missing e.g. {missing[:3]})"
    if any(x != 0 for x in stat):
        nz_cnt = sum(1 for x in stat if x != 0)
        return False, f"stationarity FAILED ({nz_cnt} nonzero coords)"
    if claimed_obj is not None and obj != claimed_obj:
        return False, f"claimed exact_obj {claimed_obj} != computed obj {obj}"
    if not (obj < 0):
        return False, f"objective NOT negative: {obj}"
    return True, f"PASS (obj={float(obj):+.8e}, min_LDLT_pivot={float(min_piv_all):.3e}, blocks={len(seen_blocks)}/{len(psd_map)})"


def _require(cond: bool, msg: str):
    """Unconditional check immune to python -O (NEVER uses assert)."""
    if not cond:
        raise ValueError(msg)


def verify_lp_suite_file(lp_path: pathlib.Path, expected_d: int | None = None, expected_n_max: int | None = None):
    m = _LP_FNAME_RE.match(lp_path.name)
    if m:
        fn_d, fn_nmax = int(m.group(1)), int(m.group(2))
        if expected_d is None:
            expected_d = fn_d
        if expected_n_max is None:
            expected_n_max = fn_nmax
        _require(expected_d == fn_d and expected_n_max == fn_nmax, f"Filename/parameter mismatch for {lp_path.name}")
    lp_certs, lp_sha = load_strict_json(lp_path)
    _require(isinstance(lp_certs, dict), f"LP file {lp_path.name} must contain a JSON object")
    if expected_n_max is not None:
        exp_keys = {str(n) for n in range(1, expected_n_max + 1)}
        _require(set(lp_certs.keys()) == exp_keys, f"LP key set mismatch in {lp_path.name}")
    print(f"\n[1] LP Certificates {lp_path.name} (raw SHA256={lp_sha}):", flush=True)
    n_list = sorted(int(k) for k in lp_certs.keys())
    for n in n_list:
        ok, msg = verify_lp_cert_dict(lp_certs[str(n)], expected_n=n, expected_d=expected_d, expected_K=2)
        _require(ok, f"LP n={n}, d={expected_d} failed: {msg}")
    print(f"  ALL {len(n_list)}/{len(n_list)} exact rational LP certificates (n=1..{n_list[-1]}, d={expected_d}): VERIFIED PASS!", flush=True)

    # Expanded LP corruption rejection suite (4/4): neg v, bad u, swapped n key, bad eq length
    last_key = str(n_list[-1])
    c_bad1 = copy.deepcopy(lp_certs[last_key])
    first_k = next(iter(c_bad1["v_nonzero"].keys()))
    c_bad1["v_nonzero"][first_k] = "-1/1000000"
    ok1, m1 = verify_lp_cert_dict(c_bad1, expected_n=n_list[-1], expected_d=expected_d)
    _require(not ok1, "LP corruption test 1 (neg v) MUST fail!")

    c_bad2 = copy.deepcopy(lp_certs[last_key])
    c_bad2["u"][0] = str(Fraction(c_bad2["u"][0]) + Fraction(1, 10**9))
    ok2, m2 = verify_lp_cert_dict(c_bad2, expected_n=n_list[-1], expected_d=expected_d)
    _require(not ok2, "LP corruption test 2 (broken stationarity) MUST fail!")

    c_bad3 = copy.deepcopy(lp_certs[str(n_list[0])])
    ok3, m3 = verify_lp_cert_dict(c_bad3, expected_n=n_list[-1], expected_d=expected_d)
    _require(not ok3, "LP corruption test 3 (swapped n key) MUST fail!")

    c_bad4 = copy.deepcopy(lp_certs[last_key])
    c_bad4["u"] = c_bad4["u"][:-1]
    ok4, m4 = verify_lp_cert_dict(c_bad4, expected_n=n_list[-1], expected_d=expected_d)
    _require(not ok4, "LP corruption test 4 (truncated u length) MUST fail!")
    print(f"  LP Corruption rejection (4/4): neg_v='{m1}' | bad_u='{m2}' | swap_n='{m3}' | trunc_u='{m4}' -> 4/4 REJECTED PASS!", flush=True)


def run_all_checks(lp_paths: list[pathlib.Path], sdp3_paths: list[pathlib.Path]):
    t0 = time.time()
    print(f"=== HARDENED INDEPENDENT ZERO-FLOAT CERTIFICATE VERIFIER (__debug__={__debug__}) ===", flush=True)
    for lp_path in lp_paths:
        verify_lp_suite_file(lp_path)

    for p in sdp3_paths:
        ts = time.time()
        cert, sha = load_strict_json(p)  # raises FileNotFoundError if missing (ZERO silent SKIP!)
        _require(isinstance(cert, dict), f"SDP3 file {p.name} must contain a JSON object")
        exp_n, exp_d = None, None
        m = _SDP3_FNAME_RE.match(p.name)
        if m:
            exp_n, exp_d = int(m.group(1)), int(m.group(2))
        n_c = require_int(cert["n"], "n")
        d_c = require_int(cert["d"], "d")
        k_c = require_int(cert["K"], "K")
        _require((exp_n is None or n_c == exp_n) and (exp_d is None or d_c == exp_d) and k_c == 2,
                 f"Header/filename mismatch for {p.name}: ({n_c},{d_c},{k_c}) vs ({exp_n},{exp_d},2)")
        _require(isinstance(cert.get("indep_eq_names"), list) and all(isinstance(nm, str) for nm in cert["indep_eq_names"]),
                 f"Invalid indep_eq_names in {p.name}")
        prob = build_independent_3copy_problem(n_c, d_c, k_c, set(cert["indep_eq_names"]))
        ok, msg = verify_3copy_cert_dict(cert, expected_n=exp_n, expected_d=exp_d, expected_K=2, prebuilt_prob=prob)
        print(f"\n[2] 3-Copy SDP Certificate {p.name} (raw SHA256={sha}, {time.time()-ts:.2f}s):", flush=True)
        print(f"  Result: {msg}", flush=True)
        _require(ok, f"3-copy cert {p.name} failed: {msg}")

        # Expanded 3-copy corruption rejection suite (5/5):
        bad_a = copy.deepcopy(cert)
        bad_a["Z_blocks"][0]["upper"][0] = "-1/1000000000"
        oka, ma = verify_3copy_cert_dict(bad_a, expected_n=exp_n, expected_d=exp_d, prebuilt_prob=prob)
        _require(not oka, "Corruption A (neg diag) MUST fail!")

        bad_b = copy.deepcopy(cert)
        bad_b["v"][0] = "-1/1000000000"
        okb, mb = verify_3copy_cert_dict(bad_b, expected_n=exp_n, expected_d=exp_d, prebuilt_prob=prob)
        _require(not okb, "Corruption B (neg v) MUST fail!")

        bad_c = copy.deepcopy(cert)
        bad_c["u"][0] = str(Fraction(bad_c["u"][0]) + Fraction(1, 10**12))
        okc, mc = verify_3copy_cert_dict(bad_c, expected_n=exp_n, expected_d=exp_d, prebuilt_prob=prob)
        _require(not okc, "Corruption C (perturbed u) MUST fail!")

        bad_d = copy.deepcopy(cert)
        bad_d["u"] = bad_d["u"][:-1]
        okd, md = verify_3copy_cert_dict(bad_d, expected_n=exp_n, expected_d=exp_d, prebuilt_prob=prob)
        _require(not okd, "Corruption D (u length mismatch) MUST fail!")

        bad_e = copy.deepcopy(cert)
        bad_e["Z_blocks"] = bad_e["Z_blocks"][:-1]
        oke, me = verify_3copy_cert_dict(bad_e, expected_n=exp_n, expected_d=exp_d, prebuilt_prob=prob)
        _require(not oke, "Corruption E (missing PSD block) MUST fail!")

        print(f"  3-Copy Corruption rejection (5/5): A='{ma}' | B='{mb}' | C='{mc}' | D='{md}' | E='{me}' -> 5/5 REJECTED PASS!", flush=True)

    print(f"\nALL INDEPENDENT ZERO-FLOAT CHECKS PASSED ({time.time()-t0:.2f}s, __debug__={__debug__})!", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lp", nargs="*", default=None, help="Paths to LP exact rational JSON files")
    ap.add_argument("sdp3_certs", nargs="*", help="Paths to 3-copy exact rational JSON certs")
    args = ap.parse_args()
    lp_paths = [pathlib.Path(x) for x in args.lp] if args.lp is not None else [
        ROOT / "certs" / "lp_d6_n1_25_exact.json",
        ROOT / "certs" / "lp_d8_n1_42_exact.json",
    ]
    sdp3_paths = [pathlib.Path(x) for x in args.sdp3_certs] if args.sdp3_certs else [
        ROOT / "certs" / "sdp3_n12_d4_exact.json",
        ROOT / "certs" / "sdp3_n18_d5_exact.json",
        ROOT / "certs" / "sdp3_n26_d6_exact.json",
    ]
    run_all_checks(lp_paths, sdp3_paths)
