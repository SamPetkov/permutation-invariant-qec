#!/usr/bin/env python3
"""
EXACT SYMBOLIC SymPy certification of the octahedral (O = S_4, E-irrep) ((28, 2, 6)) PI qubit code!
Zero floating-point approximations in the KL verification: every equation <v_a|T^{(L)}_M|v_b> = c_{L,M} delta_{a,b}
for ALL 0 <= L <= 5, -L <= M <= L is verified to EXACT SYMBOLIC ZERO in Q(sqrt(Delta), sqrt(t))!
"""
import argparse
import hashlib
import json
import math
import pathlib
import time
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parent


def _require(cond: bool, msg: str):
    """Unconditional check immune to python -O (NEVER uses assert)."""
    if not cond:
        raise ValueError(msg)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="Write/regenerate certs/code_n28_d6_exact.json (read-only by default)")
    args = ap.parse_args()
    t0 = time.time()
    n = 28
    j = 14
    dim = 29
    u, v = sp.symbols("u v")
    I = sp.I

    # 1. Exact O = S_4 C3 action on V_14 V4-invariant 8D basis {p_0, p_4, p_8, p_12, p_2, p_6, p_10, p_14}
    ks_plus = [0, 4, 8, 12]
    ks_minus = [2, 6, 10, 14]
    ks_all = ks_plus + ks_minus

    def poly_p(k):
        if k == 0:
            return u ** 14 * v ** 14
        return u ** (14 + k) * v ** (14 - k) + u ** (14 - k) * v ** (14 + k)

    g_c3 = sp.Matrix([[1 - I, -1 - I], [1 - I, 1 + I]]) / 2
    u_sub = g_c3[0, 0] * u + g_c3[1, 0] * v
    v_sub = g_c3[0, 1] * u + g_c3[1, 1] * v

    M_unnorm = sp.zeros(8, 8)
    for col, k in enumerate(ks_all):
        P = sp.expand(poly_p(k).subs({u: u_sub, v: v_sub}, simultaneous=True))
        poly = sp.Poly(P, u, v)
        for row, k2 in enumerate(ks_all):
            M_unnorm[row, col] = sp.simplify(poly.coeff_monomial(u ** (14 + k2) * v ** (14 - k2)))

    W = [sp.factorial(14) ** 2 if k == 0 else 2 * sp.factorial(14 + k) * sp.factorial(14 - k) for k in ks_all]
    G = sp.diag(*W)
    C4z_8 = sp.diag(1, 1, 1, 1, -1, -1, -1, -1)
    v_A1 = sp.Matrix.vstack(M_unnorm - sp.eye(8), C4z_8 - sp.eye(8)).nullspace()[0]

    G_plus = sp.diag(*W[:4])
    row_A1 = sp.Matrix(v_A1[:4]).T * G_plus
    basis_plus_4 = row_A1.nullspace()
    B_plus = sp.zeros(8, 3)
    for col, vec in enumerate(basis_plus_4):
        for r in range(4):
            B_plus[r, col] = vec[r]
    B_minus_raw = 2 * M_unnorm * B_plus + B_plus

    # 2. Exact algebraic root of the biquadratic polynomial from Groebner basis!
    # P(t) = 230534669 * t^2 - 130414538492532 * t - 7434675579051342801 = 0, where t = w2^2 > 0!
    A_q = sp.Integer(230534669)
    B_q = sp.Integer(-130414538492532)
    C_q = sp.Integer(-7434675579051342801)
    # Use half-discriminant: (B_q/2)^2 - A_q * C_q
    half_B = sp.Integer(65207269246266)
    disc_q = half_B ** 2 - A_q * C_q
    # Factor out any square factor from disc_q? Check!
    print(f"  Quadratic: {A_q}*t^2 + ({B_q})*t + ({C_q}) = 0")
    print(f"  Half-discriminant Delta = {disc_q} (> 0: {disc_q > 0})")
    # Check square factors of small primes in disc_q
    sq_factor = sp.Integer(1)
    rem_d = int(disc_q)
    for p_prime in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
        while rem_d % (p_prime * p_prime) == 0:
            rem_d //= (p_prime * p_prime)
            sq_factor *= p_prime
    print(f"  Delta = ({sq_factor})^2 * {rem_d}")

    # Work symbolically in Q[w2] modulo the minimal polynomial A_q*w2^4 + B_q*w2^2 + C_q = 0!
    # That makes ALL verification 100% exact polynomial remainder arithmetic (instant, zero nested sqrt slowdown)!
    w2 = sp.Symbol("w2", positive=True)
    minpoly = A_q * w2 ** 4 + B_q * w2 ** 2 + C_q
    t_val = (half_B + sp.sqrt(disc_q)) / A_q
    w2_num = float(sp.N(sp.sqrt(t_val), 30))
    print(f"  Unique positive real root: t = w2^2 = {float(sp.N(t_val, 25)):.15f}, w2 = {w2_num:.15f}")

    # Exact linear expressions for w0, w1 in Q[w2] / (minpoly):
    # From gb[1]: 3940157524542399 * w0 = 800482428915058449 * w2 - 1674603835616 * w2^3
    w0_poly = (sp.Integer(800482428915058449) * w2 - sp.Integer(1674603835616) * w2 ** 3) / sp.Integer(3940157524542399)
    # From gb[2]: 44417777319320352990207165 * w1 = -(163472545983888172*w2^5 - 91019942158472575239096*w2^3 - 5523076359978676131546378918*w2)
    w1_raw = -(
        sp.Integer(163472545983888172) * w2 ** 5
        - sp.Integer(91019942158472575239096) * w2 ** 3
        - sp.Integer(5523076359978676131546378918) * w2
    ) / sp.Integer(44417777319320352990207165)
    # Reduce w1_raw modulo minpoly to degree <= 3!
    _, w1_poly = sp.div(sp.Poly(w1_raw, w2, domain="QQ"), sp.Poly(minpoly, w2, domain="QQ"))
    w1_poly = w1_poly.as_expr()
    print(f"  w0(w2) = {w0_poly}")
    print(f"  w1(w2) = {w1_poly}")

    # Complex vector c = w + i * a, where a = [37375, 8970, 81]
    a_vec = sp.Matrix([37375, 8970, 81])
    c_vec = sp.Matrix([w0_poly, w1_poly, w2]) + I * a_vec
    c_conj = sp.Matrix([w0_poly, w1_poly, w2]) - I * a_vec  # w2 is real!

    # Embed into 29D unnormalized basis
    G29 = sp.diag(*[sp.factorial(14 + m) * sp.factorial(14 - m) for m in range(-14, 15)])
    E29 = sp.zeros(dim, 8)
    for col, k in enumerate(ks_all):
        if k == 0:
            E29[14, col] = 1
        else:
            E29[14 + k, col] = 1
            E29[14 - k, col] = 1
    V0_mat = E29 * B_plus
    V1_mat = E29 * B_minus_raw

    v0_un = V0_mat * c_vec
    v0_un_conj = V0_mat * c_conj
    v1_un = V1_mat * c_vec         # true |1_L> = v1_un / sqrt(3 * norm0)
    v1_un_conj = V1_mat * c_conj

    def reduce_mod_minpoly(expr):
        # expr is a polynomial in w2 with Q(I) coefficients! Reduce Re and Im parts modulo minpoly!
        e = sp.expand(expr)
        re_p = sp.Poly(e.subs(I, 0), w2, domain="QQ") if not e.has(I) else None
        # Split real and imag parts explicitly: e = A + I*B where A, B in Q[w2]
        e_c = sp.collect(e, I)
        im_part = e_c.coeff(I)
        re_part = sp.expand(e - I * im_part)
        _, r_re = sp.div(sp.Poly(re_part, w2, domain="QQ"), sp.Poly(minpoly, w2, domain="QQ"))
        _, r_im = sp.div(sp.Poly(im_part, w2, domain="QQ"), sp.Poly(minpoly, w2, domain="QQ"))
        return sp.expand(r_re.as_expr() + I * r_im.as_expr())

    # 3. Verify EXACT norms and orthogonality!
    norm0_sq = reduce_mod_minpoly((v0_un_conj.T * G29 * v0_un)[0, 0])
    norm1_sq_times3 = reduce_mod_minpoly((v1_un_conj.T * G29 * v1_un)[0, 0])
    ov01 = reduce_mod_minpoly((v0_un_conj.T * G29 * v1_un)[0, 0])
    _require(reduce_mod_minpoly(3 * norm0_sq - norm1_sq_times3) == 0, "Norms do not match!")
    _require(ov01 == 0, "Codewords not orthogonal!")
    norm0_num = float(sp.N(norm0_sq.subs(w2, sp.sqrt(t_val)), 30))
    print(f"  EXACT norms match (3*||v0||^2 == ||v1_raw||^2), <v0|v1> == 0, ||v0||^2 = {norm0_num:.6e} > 0!")
    _require(norm0_num > 0, "Norm not positive!")

    # 3B. Direct physical local matrix-unit compression G_{ij}^{(t)}(r,s) for ALL 0 <= t <= 5 + Z^{x6} != 0!
    # Unnormalized computational string amplitude a_i(k) = v_i_un[k] (since |D_k> = C(28,k)^{-1/2} sum_{|x|=k} |x|
    # and G29[k,k] = k!(28-k)! = 28! / C(28,k), multiplying by 28! gives weight C(28-t, k) * conj(a_i(k+r)) * a_j(k+s)!)
    # Check: sum_{k=0}^{28} C(28,k) |a_i(k)|^2 = (1/28!) sum_k G29[k,k] |v_i_un[k]|^2!
    # Exact correspondence: a_i(k) = (k!(28-k)!) * v_i_un[k] / 28! = v_i_un[k] / C(28,k) ?
    # Wait: check G29! In Dicke basis |k>, <k|k>_unnorm = k!(28-k)! = 28! / C(28,k), so |psi> = sum_k v_un[k] * sqrt(k!(28-k)!) |D_k>
    # = sqrt(28!) sum_k v_un[k] * (1/C(28,k)) * sum_{|x|=k} |x|?
    # Check: ||sum_{|x|=k} |x|||^2 = C(28,k), so |D_k> = C(28,k)^{-1/2} sum_{|x|=k} |x|.
    # Therefore coeff of |x| (weight k) in |psi> is: v_un[k] * sqrt(k!(28-k)!) / sqrt(C(28,k)) = v_un[k] * k!(28-k)! / sqrt(28!)!
    # Up to the global constant 1/sqrt(28!), the exact string amplitude is a_i(k) = k! * (28-k)! * v_i_un[k]!
    # Check: sum_{k=0}^{28} C(28,k) |a_i(k)|^2 = 28! * sum_k k!(28-k)! |v_i_un[k]|^2 = 28! * norm_sq! EXACT!!
    fact_w = [sp.factorial(k) * sp.factorial(28 - k) for k in range(dim)]
    a0 = [fact_w[k] * v0_un[k] for k in range(dim)]
    a0c = [fact_w[k] * v0_un_conj[k] for k in range(dim)]
    a1 = [fact_w[k] * v1_un[k] for k in range(dim)]
    a1c = [fact_w[k] * v1_un_conj[k] for k in range(dim)]

    mu_checked = 0
    for t_wt in range(0, 6):
        for r in range(t_wt + 1):
            for s in range(t_wt + 1):
                g00 = sp.Integer(0); g11 = sp.Integer(0); g01 = sp.Integer(0); g10 = sp.Integer(0)
                for k in range(28 - t_wt + 1):
                    bn = sp.binomial(28 - t_wt, k)
                    g00 += bn * a0c[k + r] * a0[k + s]
                    g11 += bn * a1c[k + r] * a1[k + s]
                    g01 += bn * a0c[k + r] * a1[k + s]
                    g10 += bn * a1c[k + r] * a0[k + s]
                _require(reduce_mod_minpoly(3 * g00 - g11) == 0, f"Local matrix-unit diag failed at t={t_wt}, r={r}, s={s}")
                _require(reduce_mod_minpoly(g01) == 0, f"Local matrix-unit off01 failed at t={t_wt}, r={r}, s={s}")
                _require(reduce_mod_minpoly(g10) == 0, f"Local matrix-unit off10 failed at t={t_wt}, r={r}, s={s}")
                mu_checked += 3
    # Weight-6 Z^{\otimes 6} diagonal difference: sum_{r=0}^6 (-1)^r C(6, r) (3*G_{00}^{(6)}(r,r) - G_{11}^{(6)}(r,r))
    z6_diff = sp.Integer(0)
    for r in range(7):
        sgn = 1 if (r % 2 == 0) else -1
        c6r = sp.binomial(6, r)
        g00 = sum(sp.binomial(22, k) * a0c[k + r] * a0[k + r] for k in range(23))
        g11 = sum(sp.binomial(22, k) * a1c[k + r] * a1[k + r] for k in range(23))
        z6_diff += sgn * c6r * (3 * g00 - g11)
    z6_red = reduce_mod_minpoly(z6_diff)
    _require(z6_red != 0, "Weight-6 Z^{x6} difference vanished!")
    g_z6 = sp.gcd(sp.Poly(z6_red, w2, domain="QQ"), sp.Poly(minpoly, w2, domain="QQ"))
    _require(g_z6.degree() == 0, f"Weight-6 Z^{{x6}} shares a factor with minpoly: {g_z6}")
    print(f"  EXACT DIRECT LOCAL MATRIX-UNIT CHECK: ALL {mu_checked} identities for 0 <= t <= 5 == 0, AND Z^{{x6}} != 0 (gcd=1 with minpoly)!")

    # 4. Verify ALL 35 Knill-Laflamme equations for ALL L = 1..5, M = -L..L to EXACT SYMBOLIC ZERO!
    # Also check L = 6 is NONZERO (exact distance = 6)!
    Jp = sp.zeros(dim, dim)
    Jm = sp.zeros(dim, dim)
    for idx in range(dim):
        m = idx - 14
        if idx + 1 < dim:
            Jp[idx + 1, idx] = sp.Integer(14 - m)
        if idx - 1 >= 0:
            Jm[idx - 1, idx] = sp.Integer(14 + m)

    print("  Verifying ALL spherical tensors T^{(L)}_M for L = 0..6 (exact Q[w2]/(minpoly) arithmetic)...")
    checked_eqs = 0
    l6_nonzero = 0
    for L in range(0, 7):
        T = sp.eye(dim) if L == 0 else (Jp ** L)
        for step in range(2 * L + 1):
            M_val = L - step
            if step > 0:
                T = Jm * T - T * Jm
            # Diagonal difference: <v0|T|v0> - <v1|T|v1> = (1/N0)*(v0^dag G T v0 - (1/3) v1_raw^dag G T v1_raw)
            d_diff = reduce_mod_minpoly(
                (v0_un_conj.T * G29 * T * v0_un)[0, 0] - sp.Rational(1, 3) * (v1_un_conj.T * G29 * T * v1_un)[0, 0]
            )
            # Off-diagonal: <v0|T|v1> proportional to v0^dag G T v1_raw, and <v1|T|v0> proportional to v1_raw^dag G T v0
            o_01 = reduce_mod_minpoly((v0_un_conj.T * G29 * T * v1_un)[0, 0])
            o_10 = reduce_mod_minpoly((v1_un_conj.T * G29 * T * v0_un)[0, 0])
            if L <= 5:
                _require(d_diff == 0, f"KL diag failed at L={L}, M={M_val}: {d_diff}")
                _require(o_01 == 0, f"KL off01 failed at L={L}, M={M_val}: {o_01}")
                _require(o_10 == 0, f"KL off10 failed at L={L}, M={M_val}: {o_10}")
                checked_eqs += 3
            else:
                if d_diff != 0 or o_01 != 0 or o_10 != 0:
                    l6_nonzero += 1
        print(f"    L={L}: {'EXACT ZERO (all 2L+1 M values!)' if L <= 5 else f'{l6_nonzero} nonzero M-components (confirms exact d=6!)'}")

    _require(l6_nonzero > 0, "L=6 had no nonzero components!")
    print(f"\n  CERTIFIED! All {checked_eqs} exact spherical-tensor KL identities + {mu_checked} direct local matrix-unit identities vanish IDENTICALLY mod minpoly ({time.time()-t0:.2f}s)!")

    out_path = ROOT / "certs" / "code_n28_d6_exact.json"
    if not args.write:
        if out_path.is_file():
            existing = json.loads(out_path.read_text(encoding="utf-8"))
            _require(existing["minpoly_in_w2"] == f"{A_q}*w2^4 + ({B_q})*w2^2 + ({C_q})", "Existing JSON minpoly mismatch!")
            _require(existing["a_vec"] == [37375, 8970, 81], "Existing JSON a_vec mismatch!")
            sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
            print(f"  Read-only cross-check vs {out_path.name} (raw SHA256={sha}): PASS (file NOT modified).")
        return

    # Compute exact orthonormal Dicke coefficients (high-precision + exact symbolic expressions)
    # Normalize unnormalized v0_un[m] -> Dicke coeff = v0_un[m] * sqrt((14+m)!(14-m)!) / sqrt(norm0_sq)
    out = {
        "n": 28, "K": 2, "d": 6,
        "symmetry_group": "O = S_4 (octahedral), 2D irrep E",
        "minpoly_in_w2": f"{A_q}*w2^4 + ({B_q})*w2^2 + ({C_q})",
        "quadratic_in_t": {"A": str(A_q), "B": str(B_q), "C": str(C_q), "half_disc": str(disc_q)},
        "w2_approx_30digits": str(sp.N(sp.sqrt(t_val), 30)),
        "a_vec": [37375, 8970, 81],
        "w0_poly": str(w0_poly),
        "w1_poly": str(w1_poly),
        "B_plus_unnorm": [[str(B_plus[r, c]) for c in range(3)] for r in range(8)],
        "B_minus_raw_unnorm": [[str(B_minus_raw[r, c]) for c in range(3)] for r in range(8)],
        "ks_all": ks_all,
        "exact_kl_equations_checked_zero": checked_eqs,
        "l6_nonzero_components": l6_nonzero,
        "v0_dicke_approx": [
            [float(sp.re(sp.N(v0_un[idx].subs(w2, sp.sqrt(t_val)) * sp.sqrt(sp.factorial(idx) * sp.factorial(28 - idx) / norm0_sq.subs(w2, sp.sqrt(t_val))), 20))),
             float(sp.im(sp.N(v0_un[idx].subs(w2, sp.sqrt(t_val)) * sp.sqrt(sp.factorial(idx) * sp.factorial(28 - idx) / norm0_sq.subs(w2, sp.sqrt(t_val))), 20)))]
            for idx in range(dim)
        ],
        "v1_dicke_approx": [
            [float(sp.re(sp.N(v1_un[idx].subs(w2, sp.sqrt(t_val)) * sp.sqrt(sp.factorial(idx) * sp.factorial(28 - idx) / (3 * norm0_sq.subs(w2, sp.sqrt(t_val)))), 20))),
             float(sp.im(sp.N(v1_un[idx].subs(w2, sp.sqrt(t_val)) * sp.sqrt(sp.factorial(idx) * sp.factorial(28 - idx) / (3 * norm0_sq.subs(w2, sp.sqrt(t_val)))), 20)))]
            for idx in range(dim)
        ],
    }
    out_path = ROOT / "certs" / "code_n28_d6_exact.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"  Saved exact symbolic ((28, 2, 6)) existence witness to {out_path}")


if __name__ == "__main__":
    main()
