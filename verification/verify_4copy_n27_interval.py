#!/usr/bin/env python3
"""
100% STANDALONE UNREDUCED OUTWARD-ROUNDED INTERVAL-ARITHMETIC VERIFIER FOR n=27, d=6 4-COPY FARKAS PROOF!

Standalone rigorous outward-rounded interval verification requirements:
  - ZERO dependency on 04_4copy_s4_sdp.py, 04b, 04m, cache_s4_n27_d6.pkl, or any pickle file!
  - ZERO reliance on numerical SVD nullspace (N_null), particular solution (y0), QR basis (B3_flat),
    or numerical S_4 isotypic eigenbases (U_bal)!
  - ZERO 1e-16 C/Python coefficient truncations!
  - ZERO logarithmic float Racah summation! Uses exact GMP mpz_t factorials + rigorously bounded
    IEEE-754 binary128 (__float128, u = 2^-113) Racah sums cross-checked against exact GMP mpz_t
    on the exact rational benchmark 67*{27,27,33;27,27,28} and 2,000 random 6j symbols at startup!
  - Hardware IEEE-754 directed rounding (fesetround(FE_UPWARD) explicitly set and verified on EVERY
    OpenMP thread, compiled with gcc -O2 -frounding-math -ffp-contract=off -fopenmp -lgmp -lquadmath -lm)!
  - Rump's certified congruence diagonal-dominance theorem (P^T A P strictly diag-dominant in outward-rounded
    FE_UPWARD interval arithmetic) certifying strict PD on:
      * ALL 406 psd3 blocks
      * ALL 605 psd4 blocks
      * ALL 55 S_4-averaged balanced 4-copy dual slack blocks Z4_bar[J] (via exact 1-conjugation S_4/D_4 formula)
  - Verifies the exact outward-rounded contradiction:
        b^+ + sqrt(8)^+ * eps_3 + 16 * delta_4 < 0
  - Runs 3/3 corrupted-witness rejection tests (immune to python -B -O, ZERO assert statements!).
"""
import argparse
import ctypes
import hashlib
import json
import math
import os
import pathlib
import subprocess
import tempfile
import time
from fractions import Fraction
import numpy as np


def _require(cond: bool, msg: str):
    if not cond:
        raise ValueError(msg)


def _reject_const(v: str):
    raise ValueError(f"Non-standard JSON constant rejected: {v}")


def _strict_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        d[k] = v
    return d


def _frac_to_iv(q: Fraction) -> tuple[float, float]:
    """Exact 1-ULP IEEE-754 enclosure (neg_lo, hi) of exact rational q = num/den (ZERO float rounding trust!)."""
    if q == 0:
        return 0.0, 0.0
    sgn = 1 if q > 0 else -1
    num, den = abs(q.numerator), q.denominator
    bn, bd = num.bit_length(), den.bit_length()
    # Pick integer shift s so floor((num * 2^s) / den) lies in [2^52, 2^53)
    s = 53 - (bn - bd)
    while True:
        sn = (num << s) if s >= 0 else num
        sd = den if s >= 0 else (den << (-s))
        m, rem = divmod(sn, sd)
        bm = m.bit_length()
        if bm < 53:
            s += 1
        elif bm > 53:
            s -= 1
        else:
            break
    lo = math.ldexp(float(m), -s)
    hi = lo if rem == 0 else math.ldexp(float(m + 1), -s)
    return (-lo, hi) if sgn > 0 else (hi, -lo)


C_INTERVAL_SRC = r"""
#define _GNU_SOURCE
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include <gmp.h>
#include <quadmath.h>

#pragma STDC FENV_ACCESS ON

typedef struct {
    double neg_lo;
    double hi;
} iv_t;

static inline iv_t iv_pt(double x) { iv_t r = { -x, x }; return r; }
static inline iv_t iv_add(iv_t a, iv_t b) { iv_t r = { a.neg_lo + b.neg_lo, a.hi + b.hi }; return r; }
static inline iv_t iv_sub(iv_t a, iv_t b) { iv_t r = { a.neg_lo + b.hi, a.hi + b.neg_lo }; return r; }
static inline iv_t iv_neg(iv_t a) { iv_t r = { a.hi, a.neg_lo }; return r; }
static inline iv_t iv_scale_pt(iv_t a, double c) {
    if (c >= 0.0) { iv_t r = { c * a.neg_lo, c * a.hi }; return r; }
    double nc = -c; iv_t r = { nc * a.hi, nc * a.neg_lo }; return r;
}
static inline double max4(double a, double b, double c, double d) {
    double m1 = (a > b) ? a : b;
    double m2 = (c > d) ? c : d;
    return (m1 > m2) ? m1 : m2;
}
static inline iv_t iv_mul(iv_t a, iv_t b) {
    double al = -a.neg_lo, ah = a.hi, bl = -b.neg_lo, bh = b.hi;
    double hi = max4(al * bl, al * bh, ah * bl, ah * bh);
    double neg_lo = max4(a.neg_lo * bl, a.neg_lo * bh, (-ah) * bl, (-ah) * bh);
    iv_t r = { neg_lo, hi };
    return r;
}

#define MAX_FACT 225
static mpz_t GMP_FACT[MAX_FACT];
static __float128 Q128_FACT[MAX_FACT];
static int FACT_INIT = 0;

void init_exact_factorials(void) {
    if (FACT_INIT) return;
    mpz_init_set_ui(GMP_FACT[0], 1);
    Q128_FACT[0] = 1.0Q;
    for (int k = 1; k < MAX_FACT; ++k) {
        mpz_init(GMP_FACT[k]);
        mpz_mul_ui(GMP_FACT[k], GMP_FACT[k - 1], (unsigned long)k);
        char *s = mpz_get_str(NULL, 10, GMP_FACT[k]);
        Q128_FACT[k] = strtoflt128(s, NULL);
        free(s);
    }
    FACT_INIT = 1;
}

int verify_hardware_fe_upward(int n_threads) {
    int ok_all = 1;
    omp_set_num_threads(n_threads);
    #pragma omp parallel reduction(&&:ok_all)
    {
        int prev = fegetround();
        int rc = fesetround(FE_UPWARD);
        int cur = fegetround();
        volatile double one = 1.0, eps = 1e-17, mone = -1.0;
        volatile double r_up = one + eps;
        volatile double r_m_up = mone + eps;
        volatile double r_m_dn = mone + (-eps);
        int local_ok = (rc == 0) && (cur == FE_UPWARD) && (r_up > 1.0) && (r_m_up > -1.0) && (r_m_dn == -1.0);
        fesetround(prev);
        ok_all = ok_all && local_ok;
    }
    return ok_all;
}

static inline int tri_ok_c(int a2, int b2, int c2) {
    if (((a2 + b2 + c2) & 1) != 0) return 0;
    int d = a2 - b2; if (d < 0) d = -d;
    return (d <= c2) && (c2 <= a2 + b2);
}

static void mpz_sqrt_ratio_iv(const mpz_t num, const mpz_t den, int sign, double *out_neg_lo, double *out_hi) {
    if (mpz_sgn(num) == 0 || sign == 0) { *out_neg_lo = 0.0; *out_hi = 0.0; return; }
    long bn = (long)mpz_sizeinbase(num, 2);
    long bd = (long)mpz_sizeinbase(den, 2);
    long s = (105 - (bn - bd)) / 2;
    mpz_t sn, sd, q, rem, m, m2, lhs;
    mpz_inits(sn, sd, q, rem, m, m2, lhs, NULL);
    while (1) {
        if (s >= 0) { mpz_mul_2exp(sn, num, (mp_bitcnt_t)(2 * s)); mpz_set(sd, den); }
        else { mpz_set(sn, num); mpz_mul_2exp(sd, den, (mp_bitcnt_t)(-2 * s)); }
        mpz_fdiv_qr(q, rem, sn, sd);
        mpz_sqrt(m, q);
        size_t bm = mpz_sizeinbase(m, 2);
        if (mpz_sgn(m) == 0 || bm < 53) s += 1;
        else if (bm > 53) s -= 1;
        else break;
    }
    uint64_t mu = (uint64_t)mpz_get_ui(m);
    mpz_mul(m2, m, m);
    mpz_mul(lhs, m2, sd);
    int is_exact = (mpz_cmp(lhs, sn) == 0);
    double lo = ldexp((double)mu, (int)(-s));
    double hi = is_exact ? lo : ldexp((double)(mu + 1ULL), (int)(-s));
    mpz_clears(sn, sd, q, rem, m, m2, lhs, NULL);
    if (sign > 0) { *out_neg_lo = -lo; *out_hi = hi; }
    else { *out_neg_lo = hi; *out_hi = -lo; }
}

void gmp_scaled_6j_iv(
    int a2, int b2, int c2, int d2, int e2, int f2,
    long long mult_num, long long mult_den, int sign_ext,
    double *out_neg_lo, double *out_hi
) {
    if (!FACT_INIT) init_exact_factorials();
    if (mult_num == 0 || sign_ext == 0 ||
        !tri_ok_c(a2, b2, c2) || !tri_ok_c(a2, e2, f2) ||
        !tri_ok_c(d2, b2, f2) || !tri_ok_c(d2, e2, c2)) {
        *out_neg_lo = 0.0; *out_hi = 0.0; return;
    }
    int s1 = (a2 + b2 + c2) / 2, s2 = (a2 + e2 + f2) / 2;
    int s3 = (d2 + b2 + f2) / 2, s4 = (d2 + e2 + c2) / 2;
    int u1 = (a2 + b2 + d2 + e2) / 2, u2 = (b2 + c2 + e2 + f2) / 2, u3 = (c2 + a2 + f2 + d2) / 2;
    int tmin = s1; if (s2 > tmin) tmin = s2; if (s3 > tmin) tmin = s3; if (s4 > tmin) tmin = s4;
    int tmax = u1; if (u2 < tmax) tmax = u2; if (u3 < tmax) tmax = u3;
    if (tmin > tmax) { *out_neg_lo = 0.0; *out_hi = 0.0; return; }

    mpq_t acc, term;
    mpq_inits(acc, term, NULL);
    mpz_t den; mpz_init(den);
    for (int t = tmin; t <= tmax; ++t) {
        mpz_set(mpq_numref(term), GMP_FACT[t + 1]);
        mpz_mul(den, GMP_FACT[t - s1], GMP_FACT[t - s2]);
        mpz_mul(den, den, GMP_FACT[t - s3]);
        mpz_mul(den, den, GMP_FACT[t - s4]);
        mpz_mul(den, den, GMP_FACT[u1 - t]);
        mpz_mul(den, den, GMP_FACT[u2 - t]);
        mpz_mul(den, den, GMP_FACT[u3 - t]);
        mpz_set(mpq_denref(term), den);
        mpq_canonicalize(term);
        if ((t & 1) == 0) mpq_add(acc, acc, term);
        else mpq_sub(acc, acc, term);
    }
    int sgn_s = mpq_sgn(acc);
    if (sgn_s == 0) {
        mpq_clears(acc, term, NULL); mpz_clear(den);
        *out_neg_lo = 0.0; *out_hi = 0.0; return;
    }
    int final_sgn = (sgn_s > 0 ? 1 : -1) * (sign_ext > 0 ? 1 : -1);

    mpz_t pnum, pden;
    mpz_inits(pnum, pden, NULL);
    mpz_set_ui(pnum, (unsigned long)llabs(mult_num));
    mpz_set_ui(pden, (unsigned long)llabs(mult_den));
    int triples[4][3] = {{a2,b2,c2},{a2,e2,f2},{d2,b2,f2},{d2,e2,c2}};
    for (int k = 0; k < 4; ++k) {
        int x = triples[k][0], y = triples[k][1], z = triples[k][2];
        mpz_mul(pnum, pnum, GMP_FACT[(x + y - z) / 2]);
        mpz_mul(pnum, pnum, GMP_FACT[(x - y + z) / 2]);
        mpz_mul(pnum, pnum, GMP_FACT[(-x + y + z) / 2]);
        mpz_mul(pden, pden, GMP_FACT[(x + y + z) / 2 + 1]);
    }
    mpz_mul(pnum, pnum, mpq_numref(acc));
    mpz_mul(pnum, pnum, mpq_numref(acc));
    mpz_mul(pden, pden, mpq_denref(acc));
    mpz_mul(pden, pden, mpq_denref(acc));

    mpz_sqrt_ratio_iv(pnum, pden, final_sgn, out_neg_lo, out_hi);
    mpz_clears(pnum, pden, den, NULL);
    mpq_clears(acc, term, NULL);
}

static inline iv_t q128_6j_iv(int a2, int b2, int c2, int d2, int e2, int f2) {
    if (!tri_ok_c(a2, b2, c2) || !tri_ok_c(a2, e2, f2) ||
        !tri_ok_c(d2, b2, f2) || !tri_ok_c(d2, e2, c2)) {
        iv_t z = { 0.0, 0.0 }; return z;
    }
    int s1 = (a2 + b2 + c2) / 2, s2 = (a2 + e2 + f2) / 2;
    int s3 = (d2 + b2 + f2) / 2, s4 = (d2 + e2 + c2) / 2;
    int u1 = (a2 + b2 + d2 + e2) / 2, u2 = (b2 + c2 + e2 + f2) / 2, u3 = (c2 + a2 + f2 + d2) / 2;
    int tmin = s1; if (s2 > tmin) tmin = s2; if (s3 > tmin) tmin = s3; if (s4 > tmin) tmin = s4;
    int tmax = u1; if (u2 < tmax) tmax = u2; if (u3 < tmax) tmax = u3;
    if (tmin > tmax) { iv_t z = { 0.0, 0.0 }; return z; }

    __float128 dnum =
        (Q128_FACT[(a2+b2-c2)/2] * Q128_FACT[(a2-b2+c2)/2] * Q128_FACT[(-a2+b2+c2)/2]) *
        (Q128_FACT[(a2+e2-f2)/2] * Q128_FACT[(a2-e2+f2)/2] * Q128_FACT[(-a2+e2+f2)/2]) *
        (Q128_FACT[(d2+b2-f2)/2] * Q128_FACT[(d2-b2+f2)/2] * Q128_FACT[(-d2+b2+f2)/2]) *
        (Q128_FACT[(d2+e2-c2)/2] * Q128_FACT[(d2-e2+c2)/2] * Q128_FACT[(-d2+e2+c2)/2]);
    __float128 dden = Q128_FACT[s1 + 1] * Q128_FACT[s2 + 1] * Q128_FACT[s3 + 1] * Q128_FACT[s4 + 1];
    __float128 delta = sqrtq(dnum / dden);

    __float128 acc = 0.0Q, abs_acc = 0.0Q;
    for (int t = tmin; t <= tmax; ++t) {
        __float128 denom =
            (Q128_FACT[t - s1] * Q128_FACT[t - s2] * Q128_FACT[t - s3] * Q128_FACT[t - s4]) *
            (Q128_FACT[u1 - t] * Q128_FACT[u2 - t] * Q128_FACT[u3 - t]);
        __float128 term = Q128_FACT[t + 1] / denom;
        abs_acc += term;
        if ((t & 1) == 0) acc += term;
        else acc -= term;
    }
    __float128 val = delta * acc;
    __float128 rad = 3.0e-31Q * delta * abs_acc;
    double lo = nextafter((double)(val - rad), -INFINITY);
    double hi = nextafter((double)(val + rad), +INFINITY);
    iv_t r = { -lo, hi };
    return r;
}

void test_q128_vs_gmp_6j(int a2, int b2, int c2, int d2, int e2, int f2, double *out4) {
    if (!FACT_INIT) init_exact_factorials();
    double gn, gh;
    gmp_scaled_6j_iv(a2, b2, c2, d2, e2, f2, 1, 1, 1, &gn, &gh);
    iv_t qv = q128_6j_iv(a2, b2, c2, d2, e2, f2);
    out4[0] = -gn; out4[1] = gh;
    out4[2] = -qv.neg_lo; out4[3] = qv.hi;
}

void build_batch_scaled_6j_omp(
    int count,
    const int *args6,      /* count x 6 */
    const long long *mnum, /* count */
    const long long *mden, /* count */
    const int *sgns,       /* count */
    double *out_nlo, double *out_hi,
    int n_threads
) {
    if (!FACT_INIT) init_exact_factorials();
    omp_set_num_threads(n_threads);
    #pragma omp parallel for schedule(dynamic, 64)
    for (int i = 0; i < count; ++i) {
        const int *a = args6 + 6 * i;
        gmp_scaled_6j_iv(a[0], a[1], a[2], a[3], a[4], a[5], mnum[i], mden[i], sgns[i], &out_nlo[i], &out_hi[i]);
    }
}

void iv_matmul_omp(
    const double *A_nlo, const double *A_hi,
    const double *B_nlo, const double *B_hi,
    double *C_nlo, double *C_hi,
    int m, int k, int n, int n_threads
) {
    omp_set_num_threads(n_threads);
    #pragma omp parallel
    {
        int prev = fegetround();
        fesetround(FE_UPWARD);
        #pragma omp for schedule(static)
        for (int i = 0; i < m; ++i) {
            const double *an = A_nlo + (size_t)i * k;
            const double *ah = A_hi  + (size_t)i * k;
            for (int j = 0; j < n; ++j) {
                iv_t acc = { 0.0, 0.0 };
                for (int l = 0; l < k; ++l) {
                    iv_t a = { an[l], ah[l] };
                    iv_t b = { B_nlo[(size_t)l * n + j], B_hi[(size_t)l * n + j] };
                    acc = iv_add(acc, iv_mul(a, b));
                }
                C_nlo[(size_t)i * n + j] = acc.neg_lo;
                C_hi[(size_t)i * n + j]  = acc.hi;
            }
        }
        fesetround(prev);
    }
}

/* Certified FE_UPWARD conjugation C = U * M * U^T (all interval matrices m x m, symmetric-preserving) */
void iv_conj_omp(
    const double *U_nlo, const double *U_hi,
    const double *M_nlo, const double *M_hi,
    double *C_nlo, double *C_hi,
    int m, int n_threads
) {
    size_t sz = (size_t)m * m;
    double *T_nlo = (double *)malloc(sz * sizeof(double));
    double *T_hi  = (double *)malloc(sz * sizeof(double));
    iv_matmul_omp(U_nlo, U_hi, M_nlo, M_hi, T_nlo, T_hi, m, m, m, n_threads);
    /* Transpose U for C = T * U^T */
    double *UT_nlo = (double *)malloc(sz * sizeof(double));
    double *UT_hi  = (double *)malloc(sz * sizeof(double));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            UT_nlo[(size_t)j * m + i] = U_nlo[(size_t)i * m + j];
            UT_hi[(size_t)j * m + i]  = U_hi[(size_t)i * m + j];
        }
    }
    iv_matmul_omp(T_nlo, T_hi, UT_nlo, UT_hi, C_nlo, C_hi, m, m, m, n_threads);
    free(T_nlo); free(T_hi); free(UT_nlo); free(UT_hi);
}

/* Certified FE_UPWARD point-matrix conjugation M = P^T * A * P and Rump min diagonal dominance margin! */
double iv_rump_pd_margin_omp(
    const double *A_nlo, const double *A_hi,
    const double *P,
    int m, int n_threads
) {
    size_t sz = (size_t)m * m;
    double *T_nlo = (double *)malloc(sz * sizeof(double));
    double *T_hi  = (double *)malloc(sz * sizeof(double));
    double *M_nlo = (double *)malloc(sz * sizeof(double));
    double *M_hi  = (double *)malloc(sz * sizeof(double));
    omp_set_num_threads(n_threads);
    #pragma omp parallel
    {
        int prev = fegetround();
        fesetround(FE_UPWARD);
        #pragma omp for schedule(static)
        for (int i = 0; i < m; ++i) {
            const double *an = A_nlo + (size_t)i * m;
            const double *ah = A_hi  + (size_t)i * m;
            for (int j = 0; j < m; ++j) {
                iv_t acc = { 0.0, 0.0 };
                for (int l = 0; l < m; ++l) {
                    double plj = P[(size_t)l * m + j];
                    if (plj == 0.0) continue;
                    iv_t a = { an[l], ah[l] };
                    acc = iv_add(acc, iv_scale_pt(a, plj));
                }
                T_nlo[(size_t)i * m + j] = acc.neg_lo;
                T_hi[(size_t)i * m + j]  = acc.hi;
            }
        }
        #pragma omp for schedule(static)
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < m; ++j) {
                iv_t acc = { 0.0, 0.0 };
                for (int l = 0; l < m; ++l) {
                    double pli = P[(size_t)l * m + i];
                    if (pli == 0.0) continue;
                    iv_t t = { T_nlo[(size_t)l * m + j], T_hi[(size_t)l * m + j] };
                    acc = iv_add(acc, iv_scale_pt(t, pli));
                }
                M_nlo[(size_t)i * m + j] = acc.neg_lo;
                M_hi[(size_t)i * m + j]  = acc.hi;
            }
        }
        fesetround(prev);
    }
    int prev = fegetround();
    fesetround(FE_UPWARD);
    double min_margin = 1e300;
    for (int i = 0; i < m; ++i) {
        double off = 0.0;
        const double *rn = M_nlo + (size_t)i * m;
        const double *rh = M_hi  + (size_t)i * m;
        for (int j = 0; j < m; ++j) {
            if (j == i) continue;
            double amax = (rn[j] > rh[j]) ? rn[j] : rh[j];
            if (amax < 0.0) amax = 0.0;
            off = off + amax;
        }
        double neg_m = rn[i] + off;
        double margin = -neg_m;
        if (isnan(margin)) { min_margin = -1e300; break; }
        if (margin < min_margin) min_margin = margin;
    }
    fesetround(prev);
    free(T_nlo); free(T_hi); free(M_nlo); free(M_hi);
    return min_margin;
}

/*
 * CERTIFIED ZERO-TRUNCATION OUTWARD-ROUNDED Y22 ADJOINT KERNEL!
 * W[J][(a,b),(c,d)] = (2J+1) * sum_{Jp} (-1)^{a+b+c+d} * 6j(2a,2b,2J; 2c,2d,2Jp) * Z[Jp][(a,d),(c,b)]
 * over all same-parity pairs (a-c)%2==0, (b-d)%2==0 (since X4 commutes with S12 and S34, its
 * opposite-parity entries vanish identically — and we ZERO-truncate NOTHING within same parity!).
 */
void iv_y22_adjoint_omp(
    int dim, int nJ,
    const int *m_arr,
    const long long *X_off,
    const int *bal_idx_flat,
    const double *Z_nlo_flat, const double *Z_hi_flat,
    double *W_nlo_flat, double *W_hi_flat,
    int n_threads
) {
    if (!FACT_INIT) init_exact_factorials();
    int d2 = dim * dim;
    omp_set_num_threads(n_threads);
    #pragma omp parallel
    {
        int prev = fegetround();
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 1)
        for (int J = 0; J < nJ; ++J) {
            int mJ = m_arr[J];
            long long woff = X_off[J];
            double *wn = W_nlo_flat + woff;
            double *wh = W_hi_flat  + woff;
            for (long long idx = 0; idx < (long long)mJ * mJ; ++idx) { wn[idx] = 0.0; wh[idx] = 0.0; }
            const int *bidx_J = bal_idx_flat + (long long)J * d2;
            double wJ = (double)(2 * J + 1);

            for (int a = 0; a < dim; ++a) {
                for (int c = a; c < dim; c += 2) {
                    for (int b = 0; b < dim; ++b) {
                        int bi = bidx_J[a * dim + b];
                        if (bi < 0) continue;
                        for (int dsp = (b & 1); dsp < dim; dsp += 2) {
                            int bj = bidx_J[c * dim + dsp];
                            if (bj < 0) continue;
                            int Jp_lo = abs(a - dsp);
                            int t_lo = abs(c - b);
                            if (t_lo > Jp_lo) Jp_lo = t_lo;
                            int Jp_hi = a + dsp;
                            int t_hi = c + b;
                            if (t_hi < Jp_hi) Jp_hi = t_hi;
                            if (Jp_lo > Jp_hi) continue;
                            iv_t acc = { 0.0, 0.0 };
                            for (int Jp = Jp_lo; Jp <= Jp_hi; ++Jp) {
                                const int *bidx_p = bal_idx_flat + (long long)Jp * d2;
                                int i1 = bidx_p[a * dim + dsp];
                                int i2 = bidx_p[c * dim + b];
                                long long idx_z = X_off[Jp] + (long long)i1 * m_arr[Jp] + i2;
                                iv_t zv = { Z_nlo_flat[idx_z], Z_hi_flat[idx_z] };
                                /* ZERO 1e-16 truncation! Only literal 0.0 skips! */
                                if (zv.neg_lo == 0.0 && zv.hi == 0.0) continue;
                                iv_t s6j = q128_6j_iv(2 * a, 2 * b, 2 * J, 2 * c, 2 * dsp, 2 * Jp);
                                acc = iv_add(acc, iv_mul(s6j, zv));
                            }
                            /* Note (a+b+c+dsp) is even since a==c (mod 2) and b==dsp (mod 2), so (-1)^(a+b+c+dsp) = +1! */
                            iv_t val = iv_scale_pt(acc, wJ);
                            wn[(long long)bi * mJ + bj] = val.neg_lo;
                            wh[(long long)bi * mJ + bj] = val.hi;
                            if (a != c) {
                                wn[(long long)bj * mJ + bi] = val.neg_lo;
                                wh[(long long)bj * mJ + bi] = val.hi;
                            }
                        }
                    }
                }
            }
        }
        fesetround(prev);
    }
}
"""


def compile_interval_lib():
    so_path = pathlib.Path(tempfile.gettempdir()) / f"piqec_iv_gmp_{os.getpid()}.so"
    c_path = so_path.with_suffix(".c")
    c_path.write_text(C_INTERVAL_SRC, encoding="utf-8")
    cmd = [
        "gcc", "-O2", "-frounding-math", "-ffp-contract=off",
        "-fopenmp", "-shared", "-fPIC",
        str(c_path), "-o", str(so_path), "-lgmp", "-lquadmath", "-lm",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"GCC compilation failed:\n{res.stderr}")
    lib = ctypes.CDLL(str(so_path))
    lib.init_exact_factorials.argtypes = []
    lib.verify_hardware_fe_upward.argtypes = [ctypes.c_int]
    lib.verify_hardware_fe_upward.restype = ctypes.c_int
    lib.gmp_scaled_6j_iv.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_longlong, ctypes.c_longlong, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    lib.test_q128_vs_gmp_6j.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.build_batch_scaled_6j_omp.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_longlong),
        ctypes.POINTER(ctypes.c_longlong), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_int,
    ]
    lib.iv_matmul_omp.argtypes = [
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ]
    lib.iv_conj_omp.argtypes = [
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.c_int, ctypes.c_int,
    ]
    lib.iv_rump_pd_margin_omp.argtypes = [
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.c_int,
    ]
    lib.iv_rump_pd_margin_omp.restype = ctypes.c_double
    lib.iv_y22_adjoint_omp.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_longlong),
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_int,
    ]
    lib.init_exact_factorials()
    return lib, c_path, so_path


def _dp(arr):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


class IvArr:
    """Outward-rounded interval numpy array storing (neg_lo, hi) representing [-neg_lo, hi]."""
    def __init__(self, neg_lo: np.ndarray, hi: np.ndarray):
        self.nlo = np.ascontiguousarray(neg_lo, dtype=np.float64)
        self.hi = np.ascontiguousarray(hi, dtype=np.float64)

    @staticmethod
    def from_point(A: np.ndarray) -> "IvArr":
        A = np.ascontiguousarray(A, dtype=np.float64)
        return IvArr(-A, A.copy())

    @staticmethod
    def zeros(shape) -> "IvArr":
        return IvArr(np.zeros(shape, dtype=np.float64), np.zeros(shape, dtype=np.float64))

    def copy(self) -> "IvArr":
        return IvArr(self.nlo.copy(), self.hi.copy())

    def mid(self) -> np.ndarray:
        return 0.5 * (self.hi - self.nlo)

    def max_width(self) -> float:
        return float(np.max(self.hi + self.nlo))


def iv_add_py(lib, a: IvArr, b: IvArr) -> IvArr:
    # Conservative 1-ULP outward addition in Python (or exact nextafter outward on top of float64!)
    # Because FE_UPWARD is only active in C, use np.nextafter(..., +inf) for 100% certified outward rounding in Python!
    nlo = np.nextafter(a.nlo + b.nlo, np.inf)
    hi = np.nextafter(a.hi + b.hi, np.inf)
    return IvArr(nlo, hi)


def iv_sub_py(a: IvArr, b: IvArr) -> IvArr:
    return IvArr(np.nextafter(a.nlo + b.hi, np.inf), np.nextafter(a.hi + b.nlo, np.inf))


def iv_neg_py(a: IvArr) -> IvArr:
    return IvArr(a.hi.copy(), a.nlo.copy())


def iv_sym_py(a: IvArr) -> IvArr:
    # Exact 0.5 * (A + A^T) outward-rounded: dividing by exact 2.0 is exact in IEEE-754!
    nlo = np.nextafter(0.5 * (a.nlo + a.nlo.T), np.inf)
    hi = np.nextafter(0.5 * (a.hi + a.hi.T), np.inf)
    return IvArr(nlo, hi)


def iv_scale_pt_py(a: IvArr, c: float) -> IvArr:
    if c == 0.0:
        return IvArr.zeros(a.nlo.shape)
    if c > 0.0:
        return IvArr(np.nextafter(c * a.nlo, np.inf), np.nextafter(c * a.hi, np.inf))
    nc = -c
    return IvArr(np.nextafter(nc * a.hi, np.inf), np.nextafter(nc * a.nlo, np.inf))


def iv_mul_elem_py(a: IvArr, b: IvArr) -> IvArr:
    al, ah, bl, bh = -a.nlo, a.hi, -b.nlo, b.hi
    hi = np.nextafter(np.maximum(np.maximum(al * bl, al * bh), np.maximum(ah * bl, ah * bh)), np.inf)
    nlo = np.nextafter(np.maximum(np.maximum(a.nlo * bl, a.nlo * bh), np.maximum((-ah) * bl, (-ah) * bh)), np.inf)
    return IvArr(nlo, hi)


def iv_matmul_c(lib, A: IvArr, B: IvArr, n_threads: int) -> IvArr:
    m, k = A.nlo.shape
    k2, n = B.nlo.shape
    _require(k == k2, f"matmul shape mismatch: {A.nlo.shape} vs {B.nlo.shape}")
    Cn = np.empty((m, n), dtype=np.float64)
    Ch = np.empty((m, n), dtype=np.float64)
    lib.iv_matmul_omp(_dp(A.nlo), _dp(A.hi), _dp(B.nlo), _dp(B.hi), _dp(Cn), _dp(Ch), m, k, n, n_threads)
    return IvArr(Cn, Ch)


def iv_conj_c(lib, U: IvArr, M: IvArr, n_threads: int) -> IvArr:
    m = M.nlo.shape[0]
    Cn = np.empty((m, m), dtype=np.float64)
    Ch = np.empty((m, m), dtype=np.float64)
    lib.iv_conj_omp(_dp(U.nlo), _dp(U.hi), _dp(M.nlo), _dp(M.hi), _dp(Cn), _dp(Ch), m, n_threads)
    return IvArr(Cn, Ch)


def iv_rump_pd_cert(lib, A: IvArr, n_threads: int) -> tuple[bool, float]:
    """Certify strict PD of symmetric interval matrix A via Rump's FE_UPWARD congruence P^T A P!"""
    m = A.nlo.shape[0]
    M_mid = A.mid()
    M_mid = 0.5 * (M_mid + M_mid.T)
    try:
        R = np.linalg.cholesky(M_mid).T  # R^T R ~ M_mid
        P = np.ascontiguousarray(np.linalg.inv(R), dtype=np.float64)
    except np.linalg.LinAlgError:
        return False, -1.0
    if not bool(np.all(np.isfinite(P))):
        return False, -1.0
    margin = float(lib.iv_rump_pd_margin_omp(_dp(A.nlo), _dp(A.hi), _dp(P), m, n_threads))
    return (math.isfinite(margin) and margin > 0.0), margin


def batch_6j_iv(lib, tuples_args, mult_nums, mult_dens, sgns, n_threads: int) -> tuple[np.ndarray, np.ndarray]:
    cnt = len(tuples_args)
    if cnt == 0:
        return np.empty(0, dtype=np.float64), np.empty(0, dtype=np.float64)
    a6 = np.ascontiguousarray(np.array(tuples_args, dtype=np.int32).reshape(-1))
    mn = np.ascontiguousarray(np.array(mult_nums, dtype=np.int64))
    md = np.ascontiguousarray(np.array(mult_dens, dtype=np.int64))
    sg = np.ascontiguousarray(np.array(sgns, dtype=np.int32))
    out_nlo = np.empty(cnt, dtype=np.float64)
    out_hi = np.empty(cnt, dtype=np.float64)
    lib.build_batch_scaled_6j_omp(
        cnt,
        a6.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        mn.ctypes.data_as(ctypes.POINTER(ctypes.c_longlong)),
        md.ctypes.data_as(ctypes.POINTER(ctypes.c_longlong)),
        sg.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        _dp(out_nlo), _dp(out_hi), n_threads,
    )
    return out_nlo, out_hi


def run_startup_self_tests(lib, n_threads: int):
    # 1. Verify hardware FE_UPWARD on ALL OpenMP threads!
    hw_ok = lib.verify_hardware_fe_upward(n_threads)
    _require(hw_ok == 1, "Hardware FE_UPWARD self-test FAILED on OpenMP threads!")

    # 2. Verify exact rational 6j benchmark: 67 * {27, 27, 33; 27, 27, 28} = -588794702059877887 / 6877205602356395988
    exact_q = Fraction(-588794702059877887, 6877205602356395988)
    out4 = (ctypes.c_double * 4)()
    lib.test_q128_vs_gmp_6j(54, 54, 66, 54, 54, 56, out4)
    _require(Fraction(67) * Fraction(out4[0]) <= exact_q <= Fraction(67) * Fraction(out4[1]),
             f"GMP 6j failed exact 6j benchmark: [{out4[0]}, {out4[1]}]")
    _require(Fraction(67) * Fraction(out4[2]) <= exact_q <= Fraction(67) * Fraction(out4[3]),
             f"q128 6j failed exact 6j benchmark: [{out4[2]}, {out4[3]}]")
    # Also test direct GMP scaled 67 * {27,27,33;27,27,28}
    sn, sh = batch_6j_iv(lib, [(54, 54, 66, 54, 54, 56)], [67 * 67], [1], [1], n_threads)
    _require(Fraction(-float(sn[0])) <= exact_q <= Fraction(float(sh[0])),
             f"GMP scaled 6j failed exact 6j benchmark: [{-float(sn[0])}, {float(sh[0])}]")
    gmp_w = float(Fraction(67) * (Fraction(out4[1]) - Fraction(out4[0])))
    q128_w = float(Fraction(67) * (Fraction(out4[3]) - Fraction(out4[2])))
    _require(gmp_w < 1e-15 and q128_w < 1e-15, f"6j enclosure too wide: gmp={gmp_w}, q128={q128_w}")

    # 3. Cross-check q128_6j_iv against exact GMP on 2,000 random admissible n=27 6j symbols!
    rng = np.random.default_rng(20261221)
    checked = 0
    max_w = 0.0
    while checked < 2000:
        a, b, c, d = [int(x) for x in rng.integers(0, 28, size=4)]
        Jlo, Jhi = max(abs(a - b), abs(c - d)), min(a + b, c + d)
        Jplo, Jphi = max(abs(a - d), abs(b - c)), min(a + d, b + c)
        if Jlo > Jhi or Jplo > Jphi:
            continue
        J = int(rng.integers(Jlo, Jhi + 1))
        Jp = int(rng.integers(Jplo, Jphi + 1))
        lib.test_q128_vs_gmp_6j(2 * a, 2 * b, 2 * J, 2 * c, 2 * d, 2 * Jp, out4)
        gl, gh, ql, qh = out4[0], out4[1], out4[2], out4[3]
        # q128 interval MUST contain the exact value (so it must intersect/contain GMP 1-ULP interval!)
        _require(ql <= gh and gl <= qh, f"q128 vs GMP disjoint at {(a,b,J,c,d,Jp)}: [{gl},{gh}] vs [{ql},{qh}]")
        max_w = max(max_w, qh - ql)
        checked += 1
    print(
        f"  [SELF-TESTS PASS] Hardware FE_UPWARD verified on {n_threads} OpenMP threads | "
        f"exact 67*{{27,27,33;27,27,28}} width={q128_w:.2e} (exact contained) | "
        f"2,000 random n=27 6j GMP-vs-q128 PASS (max_width={max_w:.2e})",
        flush=True,
    )


def load_unreduced_witness(manifest_path: pathlib.Path) -> tuple[dict, dict, str]:
    man_bytes = manifest_path.read_bytes()
    man = json.loads(man_bytes.decode("utf-8"), parse_constant=_reject_const, object_pairs_hook=_strict_pairs)
    _require(man.get("format") == "PIQEC-4COPY-UNREDUCED-IEEE754-LE-F64-V1", "Unknown witness format")
    bin_path = manifest_path.parent / man["bin_file"]
    _require(bin_path.is_file(), f"Missing binary file: {bin_path}")
    raw = bin_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    _require(sha == man["bin_sha256"], f"Binary SHA256 mismatch: {sha} vs {man['bin_sha256']}")
    _require(len(raw) == int(man["bin_size_bytes"]), "Binary size mismatch")

    arrays = {}
    for rec in man["records"]:
        off, cnt, nb = int(rec["offset"]), int(rec["count"]), int(rec["nbytes"])
        _require(nb == 8 * cnt and off + nb <= len(raw), f"Bad record {rec['name']}")
        arr = np.frombuffer(raw, dtype="<f8", count=cnt, offset=off).copy()
        _require(bool(np.all(np.isfinite(arr))), f"Non-finite entry in {rec['name']}")
        arrays[rec["name"]] = arr
    return man, arrays, sha


def unpack_upper(flat: np.ndarray, sizes: list[int]) -> list[np.ndarray]:
    mats = []
    off = 0
    for s in sizes:
        cnt = s * (s + 1) // 2
        u = flat[off:off + cnt]
        off += cnt
        M = np.zeros((s, s), dtype=np.float64)
        iu = np.triu_indices(s)
        M[iu] = u
        M[(iu[1], iu[0])] = u
        mats.append(M)
    _require(off == flat.size, f"unpack_upper size mismatch: {off} vs {flat.size}")
    return mats


class UnreducedPhysicalOperators:
    """Builds ALL exact GMP 1-ULP interval 2-copy, 3-copy, and 4-copy operators from scratch (ZERO cache/SVD!)."""
    def __init__(self, lib, n: int, d: int, K: int, n_threads: int):
        t0 = time.time()
        self.lib = lib
        self.n = n; self.d = d; self.K = K; self.dim = n + 1; self.nJ = 2 * n + 1
        self.n_threads = n_threads
        self.J3_2_list = list(range(n % 2, 3 * n + 1, 2))
        self.j12_by_J3 = {J2: [a for a in range(self.dim) if abs(2 * a - n) <= J2 <= 2 * a + n] for J2 in self.J3_2_list}
        self.pos_in_J3 = {J2: {a: i for i, a in enumerate(js)} for J2, js in self.j12_by_J3.items()}
        self.L_list = list(range(1, min(d, self.dim)))
        self.swap = [1.0 if ((n - J) % 2 == 0) else -1.0 for J in range(self.dim)]

        # 1. Exact 2-copy lam[L, J], inv_lam[J, L], Q_2copy[J, J'] via exact GMP 6j!
        args_2, mn_2, md_2, sg_2 = [], [], [], []
        for L in range(self.dim):
            for J in range(self.dim):
                args_2.append((n, n, 2 * J, n, n, 2 * L))
                mn_2.append((2 * L + 1) ** 2)
                md_2.append(1)
                sg_2.append(1 if ((n + J) % 2 == 0) else -1)
        ln, lh = batch_6j_iv(lib, args_2, mn_2, md_2, sg_2, n_threads)
        self.lam = IvArr(ln.reshape(self.dim, self.dim), lh.reshape(self.dim, self.dim))

        # inv_lam[J, L] = ((2J+1)/(2L+1)) * lam[L, J] -> exact GMP 6j with mult (2J+1)^2!
        args_i, mn_i, md_i, sg_i = [], [], [], []
        for J in range(self.dim):
            for L in range(self.dim):
                args_i.append((n, n, 2 * J, n, n, 2 * L))
                mn_i.append((2 * J + 1) ** 2)
                md_i.append(1)
                sg_i.append(1 if ((n + J) % 2 == 0) else -1)
        iln, ilh = batch_6j_iv(lib, args_i, mn_i, md_i, sg_i, n_threads)
        self.inv_lam = IvArr(iln.reshape(self.dim, self.dim), ilh.reshape(self.dim, self.dim))
        # Q_2copy = inv_lam @ diag((-1)^L) @ lam via certified C interval matmul!
        signs_L = np.array([1.0 if (L % 2 == 0) else -1.0 for L in range(self.dim)], dtype=np.float64)
        s_lam_nlo = np.where(signs_L[:, None] > 0, self.lam.nlo, self.lam.hi)
        s_lam_hi  = np.where(signs_L[:, None] > 0, self.lam.hi, self.lam.nlo)
        self.Q_2copy = iv_matmul_c(lib, self.inv_lam, IvArr(s_lam_nlo, s_lam_hi), n_threads)

        # 2. Exact 3-copy R3[J2], S12[J2], S23[J2], S13[J2] via exact GMP 6j!
        self.S12_3, self.R3, self.S23_3, self.S13_3 = {}, {}, {}, {}
        args_r3, mn_r3, md_r3, sg_r3, meta_r3 = [], [], [], [], []
        for J2 in self.J3_2_list:
            js = self.j12_by_J3[J2]; m = len(js)
            ph = 1 if (((3 * n + J2) // 2) % 2 == 0) else -1
            meta_r3.append((J2, m, len(args_r3)))
            for a in js:
                for b in js:
                    args_r3.append((n, n, 2 * a, n, J2, 2 * b))
                    mn_r3.append((2 * a + 1) * (2 * b + 1))
                    md_r3.append(1)
                    sg_r3.append(ph)
        r3n, r3h = batch_6j_iv(lib, args_r3, mn_r3, md_r3, sg_r3, n_threads)
        for J2, m, off in meta_r3:
            js = self.j12_by_J3[J2]
            S12 = np.array([1.0 if ((n - a) % 2 == 0) else -1.0 for a in js], dtype=np.float64)
            self.S12_3[J2] = S12
            R = IvArr(r3n[off:off + m * m].reshape(m, m), r3h[off:off + m * m].reshape(m, m))
            self.R3[J2] = R
            # S23 = R @ diag(S12) @ R^T (R is symmetric!)
            Rs_nlo = np.where(S12[None, :] > 0, R.nlo, R.hi)
            Rs_hi  = np.where(S12[None, :] > 0, R.hi, R.nlo)
            S23 = iv_matmul_c(lib, IvArr(Rs_nlo, Rs_hi), R, n_threads)
            self.S23_3[J2] = S23
            # S13 = diag(S12) @ S23 @ diag(S12)
            s12_m = np.outer(S12, S12)
            self.S13_3[J2] = IvArr(np.where(s12_m > 0, S23.nlo, S23.hi), np.where(s12_m > 0, S23.hi, S23.nlo))

        # 3. Exact 3-copy Y3_PTR map via exact GMP 6j!
        args_y3, mn_y3, md_y3, sg_y3, meta_y3 = [], [], [], [], []
        for J2p in self.J3_2_list:
            js_p = self.j12_by_J3[J2p]
            for J2 in self.J3_2_list:
                pm = self.pos_in_J3[J2]
                pres = [(ia_p, a, pm[a]) for ia_p, a in enumerate(js_p) if a in pm]
                if not pres:
                    continue
                for ia_p, a, pa in pres:
                    for ib_p, b, pb in pres:
                        if (a - b) % 2 != 0:
                            continue
                        meta_y3.append((J2p, J2, ia_p, ib_p, pa, pb))
                        args_y3.append((2 * a, n, J2, 2 * b, n, J2p))
                        mn_y3.append((J2 + 1) ** 2)
                        md_y3.append(1)
                        sg_y3.append(1 if ((a + b + J2) % 2 == 0) else -1)
        y3n, y3h = batch_6j_iv(lib, args_y3, mn_y3, md_y3, sg_y3, n_threads)
        self.y3_entries = {J2p: [] for J2p in self.J3_2_list}
        for idx, (J2p, J2, ia_p, ib_p, pa, pb) in enumerate(meta_y3):
            if y3n[idx] == 0.0 and y3h[idx] == 0.0:
                continue
            self.y3_entries[J2p].append((J2, ia_p, ib_p, pa, pb, float(y3n[idx]), float(y3h[idx])))

        # 4. Exact 4-copy bases (bal, seq), recoupling T[J], S23_bal[J], S34_seq[J] via exact GMP 6j!
        self.blocks_4 = {}
        args_t, mn_t, md_t, sg_t, meta_t = [], [], [], [], []
        for J in range(self.nJ):
            J2 = 2 * J
            bal = [(a, b) for a in range(self.dim) for b in range(self.dim) if abs(a - b) <= J <= a + b]
            seq = [(a, J3_2) for J3_2 in self.J3_2_list if abs(J3_2 - n) <= J2 <= J3_2 + n for a in self.j12_by_J3[J3_2]]
            m = len(bal)
            _require(m == len(seq), f"bal/seq mismatch at J={J}")
            bal_idx = {ab: i for i, ab in enumerate(bal)}
            seq_idx = {aj: i for i, aj in enumerate(seq)}
            for si, (a, J3_2) in enumerate(seq):
                for b in range(self.dim):
                    if (a, b) in bal_idx:
                        bi = bal_idx[(a, b)]
                        meta_t.append((J, si, bi))
                        args_t.append((2 * a, n, J3_2, n, J2, 2 * b))
                        mn_t.append((J3_2 + 1) * (2 * b + 1))
                        md_t.append(1)
                        sg_t.append(1 if ((a + n + J) % 2 == 0) else -1)
            J3_pres = []
            for J3_2 in self.J3_2_list:
                if abs(J3_2 - n) <= J2 <= J3_2 + n:
                    sl = np.array([seq_idx[(a, J3_2)] for a in self.j12_by_J3[J3_2]], dtype=np.int64)
                    J3_pres.append((J3_2, sl))
            s12_bal = np.array([1.0 if ((n - a) % 2 == 0) else -1.0 for a, _ in bal], dtype=np.float64)
            s34_bal = np.array([1.0 if ((n - b) % 2 == 0) else -1.0 for _, b in bal], dtype=np.float64)
            p1324 = np.array([bal_idx[(b, a)] for a, b in bal], dtype=np.int64)
            sgn1324 = np.array([1.0 if ((a + b - J) % 2 == 0) else -1.0 for a, b in bal], dtype=np.float64)
            self.blocks_4[J] = {
                "m": m, "bal": bal, "seq": seq, "bal_idx": bal_idx, "seq_idx": seq_idx,
                "J3_present": J3_pres,
                "s12_bal": s12_bal, "s34_bal": s34_bal,
                "s12_mask": np.outer(s12_bal, s12_bal), "s34_mask": np.outer(s34_bal, s34_bal),
                "p1324": p1324, "s1324_mask": np.outer(sgn1324, sgn1324),
                "bal_a": np.array([a for a, _ in bal], dtype=np.int64),
                "T_nlo": np.zeros((m, m), dtype=np.float64), "T_hi": np.zeros((m, m), dtype=np.float64),
            }
        tn, th = batch_6j_iv(lib, args_t, mn_t, md_t, sg_t, n_threads)
        for idx, (J, si, bi) in enumerate(meta_t):
            self.blocks_4[J]["T_nlo"][si, bi] = tn[idx]
            self.blocks_4[J]["T_hi"][si, bi] = th[idx]

        for J in range(self.nJ):
            dJ = self.blocks_4[J]; m = dJ["m"]
            T = IvArr(dJ["T_nlo"], dJ["T_hi"])
            TT = IvArr(dJ["T_nlo"].T.copy(), dJ["T_hi"].T.copy())
            dJ["T"] = T; dJ["TT"] = TT
            # S23_seq block-diagonal from S23_3 -> S23_bal = T^T @ S23_seq @ T
            S23_seq = IvArr.zeros((m, m))
            for J3_2, sl in dJ["J3_present"]:
                S23_seq.nlo[np.ix_(sl, sl)] = self.S23_3[J3_2].nlo
                S23_seq.hi[np.ix_(sl, sl)] = self.S23_3[J3_2].hi
            dJ["S23_bal"] = iv_conj_c(lib, TT, S23_seq, n_threads)
            # S34_seq = T @ diag(s34_bal) @ T^T
            s34 = dJ["s34_bal"]
            Ts_nlo = np.where(s34[None, :] > 0, T.nlo, T.hi)
            Ts_hi  = np.where(s34[None, :] > 0, T.hi, T.nlo)
            dJ["S34_seq"] = iv_matmul_c(lib, IvArr(Ts_nlo, Ts_hi), TT, n_threads)
            # S34m_seq = S34_seq - (1/K) * I (exact since 1/2 = 0.5 is exact!)
            invK = 1.0 / float(K)
            S34m = dJ["S34_seq"].copy()
            idx_d = np.arange(m)
            S34m.nlo[idx_d, idx_d] = np.nextafter(S34m.nlo[idx_d, idx_d] + invK, np.inf)
            S34m.hi[idx_d, idx_d] = np.nextafter(S34m.hi[idx_d, idx_d] - invK, np.inf)
            dJ["S34m_seq"] = S34m

        # 5. Exact seq_slices, Y31_pairs, KL4 weights via exact GMP 6j!
        self.seq_slices = {}
        self.J_for_J3 = {J3_2: [] for J3_2 in self.J3_2_list}
        for J in range(self.nJ):
            for J3_2, sl in self.blocks_4[J]["J3_present"]:
                self.seq_slices[(J, J3_2)] = sl
                self.J_for_J3[J3_2].append((J, sl))

        self.st3_off = {}
        off3 = 0
        for J3_2 in self.J3_2_list:
            self.st3_off[J3_2] = off3
            off3 += len(self.j12_by_J3[J3_2])
        self.n_st3 = off3

        args_kl4, mn_kl4, md_kl4, sg_kl4, meta_kl4 = [], [], [], [], []
        for L in self.L_list:
            for i1, J3_2 in enumerate(self.J3_2_list):
                for i2 in range(i1, len(self.J3_2_list)):
                    K3_2 = self.J3_2_list[i2]
                    if not ((J3_2 + K3_2 + 2 * L) % 2 == 0 and abs(J3_2 - K3_2) <= 2 * L <= J3_2 + K3_2):
                        continue
                    J_lo = max(abs(J3_2 - n), abs(K3_2 - n)) // 2
                    J_hi = min(J3_2 + n, K3_2 + n) // 2
                    for J in range(J_lo, J_hi + 1):
                        meta_kl4.append((L, i1, i2, J3_2, K3_2, J))
                        args_kl4.append((n, J3_2, 2 * J, K3_2, n, 2 * L))
                        mn_kl4.append((2 * J + 1) ** 2)
                        md_kl4.append(1)
                        sg_kl4.append(1 if (J % 2 == 0) else -1)
        k4n, k4h = batch_6j_iv(lib, args_kl4, mn_kl4, md_kl4, sg_kl4, n_threads)
        self.kl4_entries = []
        for idx, tup in enumerate(meta_kl4):
            if k4n[idx] == 0.0 and k4h[idx] == 0.0:
                continue
            self.kl4_entries.append((*tup, float(k4n[idx]), float(k4h[idx])))

        args_y31, mn_y31, md_y31, sg_y31, meta_y31 = [], [], [], [], []
        self.y31_pairs = []
        for i1, J3_2 in enumerate(self.J3_2_list):
            Js1 = [J for J in range(self.nJ) if (J, J3_2) in self.seq_slices]
            for i2 in range(i1, len(self.J3_2_list)):
                K3_2 = self.J3_2_list[i2]
                common_J = [J for J in Js1 if (J, K3_2) in self.seq_slices]
                if not common_J:
                    continue
                base = len(args_y31)
                for J in common_J:
                    for Jp in common_J:
                        args_y31.append((J3_2, n, 2 * J, K3_2, n, 2 * Jp))
                        mn_y31.append((2 * J + 1) ** 2)
                        md_y31.append(1)
                        sg_y31.append(1)
                self.y31_pairs.append((i1, i2, J3_2, K3_2, common_J, base))
        y31n, y31h = batch_6j_iv(lib, args_y31, mn_y31, md_y31, sg_y31, n_threads)
        self.y31_C_adj = []
        for i1, i2, J3_2, K3_2, common_J, base in self.y31_pairs:
            kJ = len(common_J)
            # C_adj[idx_j, idx_p] = (2*J + 1) * 6j(J3_2, n, 2*J; K3_2, n, 2*Jp)
            Cn = y31n[base:base + kJ * kJ].reshape(kJ, kJ)
            Ch = y31h[base:base + kJ * kJ].reshape(kJ, kJ)
            self.y31_C_adj.append((i1, i2, J3_2, K3_2, common_J, IvArr(Cn, Ch)))

        # Flat layout for Y22 C kernel
        self.m_arr = np.array([self.blocks_4[J]["m"] for J in range(self.nJ)], dtype=np.int32)
        self.X_off = np.zeros(self.nJ, dtype=np.int64)
        for J in range(1, self.nJ):
            self.X_off[J] = self.X_off[J - 1] + int(self.m_arr[J - 1]) * int(self.m_arr[J - 1])
        self.total_X_flat = int(self.X_off[-1]) + int(self.m_arr[-1]) * int(self.m_arr[-1])
        self.bal_idx_flat = np.full(self.nJ * self.dim * self.dim, -1, dtype=np.int32)
        for J in range(self.nJ):
            for bi, (a, b) in enumerate(self.blocks_4[J]["bal"]):
                self.bal_idx_flat[J * self.dim * self.dim + a * self.dim + b] = bi

        print(f"  [UNREDUCED GMP OPERATORS READY in {time.time()-t0:.1f}s] n={n}, d={d}, K={K} (ZERO cache, ZERO SVD, ZERO U_bal!)", flush=True)


def verify_witness_once(ops: UnreducedPhysicalOperators, man: dict, arrays: dict, label: str = "GENUINE") -> tuple[bool, dict]:
    t0 = time.time()
    lib = ops.lib
    n, d, K, dim = ops.n, ops.d, ops.K, ops.dim
    nt = ops.n_threads

    tr4 = float(arrays["tr4"][0])
    mu_eq = arrays["mu_eq"]
    v_lin3 = arrays["lin3"]
    psd3_mats = unpack_upper(arrays["psd3_upper"], [int(s) for s in man["psd3_sizes"]])
    J3_sizes = [len(ops.j12_by_J3[J2]) for J2 in ops.J3_2_list]
    y_PT = dict(zip(ops.J3_2_list, unpack_upper(arrays["PT_upper"], J3_sizes)))
    y_Pi2 = dict(zip(ops.J3_2_list, unpack_upper(arrays["Pi2_upper"], J3_sizes)))
    y_KL4 = dict(zip(ops.L_list, unpack_upper(arrays["KL4_upper"], [ops.n_st3] * len(ops.L_list))))
    J4_sizes = [int(ops.blocks_4[J]["m"]) for J in range(ops.nJ)]
    psd4_names = list(man["psd4_blocks"])
    y_psd4 = {b: dict(zip(range(ops.nJ), unpack_upper(arrays[f"{b}_upper"], J4_sizes))) for b in psd4_names}

    # ================================================================
    # 1. CERTIFY CONE MEMBERSHIP: lin3 >= 0, ALL 406 psd3 PD, ALL 605 psd4 PD!
    # ================================================================
    min_lin3 = float(np.min(v_lin3))
    lin3_ok = (min_lin3 >= 0.0)

    psd3_ok = True
    min_psd3_margin = 1e300
    for M in psd3_mats:
        ok, mgn = iv_rump_pd_cert(lib, IvArr.from_point(M), nt)
        if not ok:
            psd3_ok = False
        min_psd3_margin = min(min_psd3_margin, mgn)

    psd4_ok = True
    min_psd4_margin = 1e300
    for b in psd4_names:
        for J in range(ops.nJ):
            ok, mgn = iv_rump_pd_cert(lib, IvArr.from_point(y_psd4[b][J]), nt)
            if not ok:
                psd4_ok = False
            min_psd4_margin = min(min_psd4_margin, mgn)

    # ================================================================
    # 2. OUTWARD-ROUNDED OBJECTIVE UPPER BOUND b^+ (EXACT PHYSICAL CONSTANTS!)
    # ================================================================
    # Accumulate b in certified interval [ -b_nlo, b_hi ] using exact _frac_to_iv constants!
    b_iv = IvArr(np.array([0.0]), np.array([0.0]))

    def add_b(coeff_q: Fraction, scalar_val: float):
        nonlocal b_iv
        cn, ch = _frac_to_iv(coeff_q)
        term = iv_scale_pt_py(IvArr(np.array([cn]), np.array([ch])), float(scalar_val))
        b_iv = iv_add_py(lib, b_iv, term)

    add_b(Fraction(-K ** 4), tr4)
    for r, meta in enumerate(man["eq_meta"]):
        rhs = float(meta["rhs"])
        if rhs != 0.0:
            add_b(Fraction(int(round(rhs))), float(mu_eq[r]))

    # lin3 constants
    off = 2 * dim
    for J in range(dim):
        add_b(Fraction(K * (2 * J + 1), dim), float(v_lin3[off + J]))
    off += dim
    for J in range(dim):
        add_b(Fraction(K * (2 * J + 1), dim), float(v_lin3[off + J]))
    off += dim
    for J in range(dim):
        add_b(Fraction((2 * J + 1) * (dim - 2 * K), dim), float(v_lin3[off + J]))
    off += dim
    for J in range(dim):
        add_b(Fraction((2 * J + 1) * (dim - 2 * K), dim), float(v_lin3[off + J]))

    # ================================================================
    # 3. OUTWARD-ROUNDED UNREDUCED 3-COPY GRADIENT G_X3 AND 4-COPY SLACK W_bal!
    # ================================================================
    G_X3 = {J2: IvArr.zeros((len(ops.j12_by_J3[J2]), len(ops.j12_by_J3[J2]))) for J2 in ops.J3_2_list}
    G_Y3 = {J2: IvArr.zeros((len(ops.j12_by_J3[J2]), len(ops.j12_by_J3[J2]))) for J2 in ops.J3_2_list}
    g_p = IvArr.zeros((dim,))
    g_q = IvArr.zeros((dim,))

    # 3A. lin3 -> g_p, g_q
    o = 0
    g_p = iv_add_py(lib, g_p, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    g_q = iv_add_py(lib, g_q, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    g_p = iv_sub_py(g_p, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    g_q = iv_sub_py(g_q, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    g_p = iv_add_py(lib, g_p, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    g_q = iv_add_py(lib, g_q, IvArr.from_point(v_lin3[o:o + dim])); o += dim
    # A_L: (1/K^2) lam^T @ v
    lamT = IvArr(ops.lam.nlo.T.copy(), ops.lam.hi.T.copy())
    va = iv_matmul_c(lib, lamT, IvArr.from_point(v_lin3[o:o + dim].reshape(dim, 1)), nt)
    o += dim
    g_p = iv_add_py(lib, g_p, iv_scale_pt_py(IvArr(va.nlo[:, 0], va.hi[:, 0]), 1.0 / float(K * K)))
    # BmA_L
    m_bma = dim - min(d, dim)
    if m_bma > 0:
        lam_tail_T = IvArr(ops.lam.nlo[min(d, dim):, :].T.copy(), ops.lam.hi[min(d, dim):, :].T.copy())
        vb = iv_matmul_c(lib, lam_tail_T, IvArr.from_point(v_lin3[o:o + m_bma].reshape(m_bma, 1)), nt)
        vb1 = IvArr(vb.nlo[:, 0], vb.hi[:, 0])
        for J in range(dim):
            c_q = Fraction(int(ops.swap[J]), K) - Fraction(1, K * K)
            cn, ch = _frac_to_iv(c_q)
            t = iv_mul_elem_py(IvArr(np.array([cn]), np.array([ch])), IvArr(np.array([vb1.nlo[J]]), np.array([vb1.hi[J]])))
            g_p.nlo[J] = np.nextafter(g_p.nlo[J] + t.nlo[0], np.inf)
            g_p.hi[J] = np.nextafter(g_p.hi[J] + t.hi[0], np.inf)

    # 3B. psd3 -> G_X3, G_Y3, g_p, b_iv
    blk_i = 0

    def _add_gp_scaled(a_idx: int, iv_val: IvArr, scale_q: Fraction):
        sn, sh = _frac_to_iv(scale_q)
        prod = iv_mul_elem_py(IvArr(np.array([sn]), np.array([sh])), iv_val)
        g_p.nlo[a_idx] = np.nextafter(g_p.nlo[a_idx] + prod.nlo[0], np.inf)
        g_p.hi[a_idx] = np.nextafter(g_p.hi[a_idx] + prod.hi[0], np.inf)

    for J2 in ops.J3_2_list:
        js = ops.j12_by_J3[J2]; m = len(js)
        for par in (0, 1):
            sub_idx = [a for a, j12 in enumerate(js) if (n - j12) % 2 == par]
            if not sub_idx:
                continue
            Zx = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
            Zc = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
            diff = iv_sub_py(Zx, Zc)
            ix = np.ix_(sub_idx, sub_idx)
            G_X3[J2].nlo[ix] = np.nextafter(G_X3[J2].nlo[ix] + diff.nlo, np.inf)
            G_X3[J2].hi[ix]  = np.nextafter(G_X3[J2].hi[ix]  + diff.hi, np.inf)
            for ia, a_pos in enumerate(sub_idx):
                j12 = js[a_pos]
                _add_gp_scaled(j12, IvArr(np.array([Zc.nlo[ia, ia]]), np.array([Zc.hi[ia, ia]])), Fraction(1, 2 * j12 + 1))

        Zpmm = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
        Zmmm = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
        # Exact outward trace contribution to b_iv
        tr_pmm = IvArr(np.array([0.0]), np.array([0.0]))
        tr_mmm = IvArr(np.array([0.0]), np.array([0.0]))
        for r in range(m):
            tr_pmm = iv_add_py(lib, tr_pmm, IvArr(np.array([Zpmm.nlo[r, r]]), np.array([Zpmm.hi[r, r]])))
            tr_mmm = iv_add_py(lib, tr_mmm, IvArr(np.array([Zmmm.nlo[r, r]]), np.array([Zmmm.hi[r, r]])))
        c1n, c1h = _frac_to_iv(Fraction(K, dim))
        c2n, c2h = _frac_to_iv(Fraction(dim - 3 * K, dim))
        b_iv = iv_add_py(lib, b_iv, iv_mul_elem_py(IvArr(np.array([c1n]), np.array([c1h])), tr_pmm))
        b_iv = iv_add_py(lib, b_iv, iv_mul_elem_py(IvArr(np.array([c2n]), np.array([c2h])), tr_mmm))

        G_X3[J2] = iv_add_py(lib, G_X3[J2], iv_sub_py(Zpmm, Zmmm))
        C_s23_pmm = iv_conj_c(lib, ops.S23_3[J2], Zpmm, nt)
        C_s23_mmm = iv_conj_c(lib, ops.S23_3[J2], Zmmm, nt)
        C_s13_mmm = iv_conj_c(lib, ops.S13_3[J2], Zmmm, nt)
        for a_pos, j12 in enumerate(js):
            # -Zpmm[a,a] - C_s23_pmm[a,a] + Zmmm[a,a] + C_s23_mmm[a,a] + C_s13_mmm[a,a]
            acc_a = iv_sub_py(
                IvArr(np.array([Zmmm.nlo[a_pos, a_pos]]), np.array([Zmmm.hi[a_pos, a_pos]])),
                IvArr(np.array([Zpmm.nlo[a_pos, a_pos]]), np.array([Zpmm.hi[a_pos, a_pos]])),
            )
            acc_a = iv_sub_py(acc_a, IvArr(np.array([C_s23_pmm.nlo[a_pos, a_pos]]), np.array([C_s23_pmm.hi[a_pos, a_pos]])))
            acc_a = iv_add_py(lib, acc_a, IvArr(np.array([C_s23_mmm.nlo[a_pos, a_pos]]), np.array([C_s23_mmm.hi[a_pos, a_pos]])))
            acc_a = iv_add_py(lib, acc_a, IvArr(np.array([C_s13_mmm.nlo[a_pos, a_pos]]), np.array([C_s13_mmm.hi[a_pos, a_pos]])))
            _add_gp_scaled(j12, acc_a, Fraction(1, 2 * j12 + 1))

    for J2p in ops.J3_2_list:
        js_p = ops.j12_by_J3[J2p]
        for par in (0, 1):
            sub_idx = [a for a, j12 in enumerate(js_p) if (n - j12) % 2 == par]
            if not sub_idx:
                continue
            Zy = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
            Zyc = IvArr.from_point(psd3_mats[blk_i]); blk_i += 1
            diff = iv_sub_py(Zy, Zyc)
            ix = np.ix_(sub_idx, sub_idx)
            G_Y3[J2p].nlo[ix] = np.nextafter(G_Y3[J2p].nlo[ix] + diff.nlo, np.inf)
            G_Y3[J2p].hi[ix]  = np.nextafter(G_Y3[J2p].hi[ix]  + diff.hi, np.inf)
            for ia, a_pos in enumerate(sub_idx):
                j12 = js_p[a_pos]
                _add_gp_scaled(j12, IvArr(np.array([Zyc.nlo[ia, ia]]), np.array([Zyc.hi[ia, ia]])), Fraction(1, 2 * j12 + 1))

    # 3C. 4-copy equalities PT, Pi2, KL4 + 11 PSD4 blocks -> G_X3, G_Y3, g_p, g_q, W_bal, Z_y31, Z_y22, b_iv!
    W_seq_pt = {J: IvArr.zeros((ops.blocks_4[J]["m"], ops.blocks_4[J]["m"])) for J in range(ops.nJ)}
    M_emb_pi2 = {J: IvArr.zeros((ops.blocks_4[J]["m"], ops.blocks_4[J]["m"])) for J in range(ops.nJ)}
    for J2 in ops.J3_2_list:
        ypt = IvArr.from_point(y_PT[J2])
        ypi2 = IvArr.from_point(y_Pi2[J2])
        G_X3[J2] = iv_sub_py(G_X3[J2], iv_add_py(lib, ypt, ypi2))
        for J, sl in ops.J_for_J3[J2]:
            ix = np.ix_(sl, sl)
            c_pt_n, c_pt_h = _frac_to_iv(Fraction(2 * J + 1, K * (J2 + 1)))
            c_pi_n, c_pi_h = _frac_to_iv(Fraction(2 * J + 1, J2 + 1))
            t_pt = iv_mul_elem_py(IvArr(np.full_like(ypt.nlo, c_pt_n), np.full_like(ypt.hi, c_pt_h)), ypt)
            t_pi = iv_mul_elem_py(IvArr(np.full_like(ypi2.nlo, c_pi_n), np.full_like(ypi2.hi, c_pi_h)), ypi2)
            W_seq_pt[J].nlo[ix] = np.nextafter(W_seq_pt[J].nlo[ix] + t_pt.nlo, np.inf)
            W_seq_pt[J].hi[ix]  = np.nextafter(W_seq_pt[J].hi[ix]  + t_pt.hi, np.inf)
            M_emb_pi2[J].nlo[ix] = np.nextafter(M_emb_pi2[J].nlo[ix] + t_pi.nlo, np.inf)
            M_emb_pi2[J].hi[ix]  = np.nextafter(M_emb_pi2[J].hi[ix]  + t_pi.hi, np.inf)

    W_raw_kl4 = {J: IvArr.zeros((ops.blocks_4[J]["m"], ops.blocks_4[J]["m"])) for J in range(ops.nJ)}
    for L, i1, i2, J3_2, K3_2, J, w6n, w6h in ops.kl4_entries:
        o1 = ops.st3_off[J3_2]; m1 = len(ops.j12_by_J3[J3_2])
        o2 = ops.st3_off[K3_2]; m2 = len(ops.j12_by_J3[K3_2])
        Yblk = IvArr.from_point(y_KL4[L][o1:o1 + m1, o2:o2 + m2])
        prod = iv_mul_elem_py(IvArr(np.full((m1, m2), w6n), np.full((m1, m2), w6h)), Yblk)
        sl1, sl2 = ops.seq_slices[(J, J3_2)], ops.seq_slices[(J, K3_2)]
        ix12 = np.ix_(sl1, sl2)
        W_raw_kl4[J].nlo[ix12] = np.nextafter(W_raw_kl4[J].nlo[ix12] + prod.nlo, np.inf)
        W_raw_kl4[J].hi[ix12]  = np.nextafter(W_raw_kl4[J].hi[ix12]  + prod.hi, np.inf)
        if i1 != i2:
            ix21 = np.ix_(sl2, sl1)
            W_raw_kl4[J].nlo[ix21] = np.nextafter(W_raw_kl4[J].nlo[ix21] + prod.nlo.T, np.inf)
            W_raw_kl4[J].hi[ix21]  = np.nextafter(W_raw_kl4[J].hi[ix21]  + prod.hi.T, np.inf)

    W_bal_tot = {}
    Z_y31_seq = {}
    Z_y22_nlo_flat = np.zeros(ops.total_X_flat, dtype=np.float64)
    Z_y22_hi_flat = np.zeros(ops.total_X_flat, dtype=np.float64)

    def _mask_iv(M: IvArr, sgn_mask: np.ndarray) -> IvArr:
        return IvArr(np.where(sgn_mask > 0, M.nlo, M.hi), np.where(sgn_mask > 0, M.hi, M.nlo))

    c_kdim_n, c_kdim_h = _frac_to_iv(Fraction(K, dim))
    for J in range(ops.nJ):
        dJ = ops.blocks_4[J]; m = dJ["m"]
        T, TT, S23 = dJ["T"], dJ["TT"], dJ["S23_bal"]
        s34_m = dJ["s34_mask"]; p1324 = dJ["p1324"]; s1324_m = dJ["s1324_mask"]
        bal_a = dJ["bal_a"]

        # Symmetrized S34_seq @ M_emb_pi2 + S34m_seq @ W_raw_kl4
        A1 = iv_sym_py(iv_matmul_c(lib, dJ["S34_seq"], M_emb_pi2[J], nt))
        A2 = iv_sym_py(iv_matmul_c(lib, dJ["S34m_seq"], W_raw_kl4[J], nt))
        W_seq_base = iv_add_py(lib, W_seq_pt[J], iv_add_py(lib, A1, A2))

        Z_pppm = IvArr.from_point(y_psd4["M_pppm"][J])
        Z_ppmm = IvArr.from_point(y_psd4["M_ppmm"][J])
        Z_pmmm = IvArr.from_point(y_psd4["M_pmmm"][J])
        Z31_pppp = IvArr.from_point(y_psd4["Y31_pppp"][J])
        Z31_pppm = IvArr.from_point(y_psd4["Y31_pppm"][J])
        Z31_ppmp = IvArr.from_point(y_psd4["Y31_ppmp"][J])
        Z31_ppmm = IvArr.from_point(y_psd4["Y31_ppmm"][J])
        Z22_pppp = IvArr.from_point(y_psd4["Y22_pppp"][J])
        Z22_pppm = IvArr.from_point(y_psd4["Y22_pppm"][J])
        Z22_ppmm = IvArr.from_point(y_psd4["Y22_ppmm"][J])
        Z22_pmpm = IvArr.from_point(y_psd4["Y22_pmpm"][J])

        # Constant from M_pmmm: (K/dim) * Tr(Z_pmmm)
        tr_z = IvArr(np.array([0.0]), np.array([0.0]))
        for r in range(m):
            tr_z = iv_add_py(lib, tr_z, IvArr(np.array([Z_pmmm.nlo[r, r]]), np.array([Z_pmmm.hi[r, r]])))
        b_iv = iv_add_py(lib, b_iv, iv_mul_elem_py(IvArr(np.array([c_kdim_n]), np.array([c_kdim_h])), tr_z))

        # W_seq, W_bal + tr4 * (2J+1) * I
        W_seq = iv_sub_py(W_seq_base, Z_pppm)
        W_bal = iv_sub_py(Z_ppmm, Z_pmmm)
        # Add tr4 * (2J+1) * I to W_bal!
        tr4_w = iv_scale_pt_py(IvArr.from_point(np.array([float(2 * J + 1)])), tr4)
        idx_d = np.arange(m)
        W_bal.nlo[idx_d, idx_d] = np.nextafter(W_bal.nlo[idx_d, idx_d] + tr4_w.nlo[0], np.inf)
        W_bal.hi[idx_d, idx_d]  = np.nextafter(W_bal.hi[idx_d, idx_d]  + tr4_w.hi[0], np.inf)
        W_bal_tot[J] = iv_sym_py(iv_add_py(lib, W_bal, iv_conj_c(lib, TT, W_seq, nt)))

        # GX3_b, GX3_s
        C_s23_pmmm = iv_conj_c(lib, S23, Z_pmmm, nt)
        d_pm = iv_sub_py(Z_pmmm, Z_ppmm)
        GX3_b = iv_add_py(lib, iv_sub_py(d_pm, Z31_ppmm), iv_add_py(lib, _mask_iv(d_pm, s34_m), _mask_iv(C_s23_pmmm, s34_m)))
        GX3_s = iv_add_py(lib, iv_add_py(lib, Z_pppm, Z31_pppm), iv_conj_c(lib, T, GX3_b, nt))

        # GY3_b, GY3_s
        Z22_pmpm_p = IvArr(Z22_pmpm.nlo[p1324][:, p1324].copy(), Z22_pmpm.hi[p1324][:, p1324].copy())
        GY3_b = iv_add_py(
            lib,
            iv_sub_py(iv_sub_py(Z22_pppm, Z22_ppmm), Z22_pmpm),
            iv_add_py(
                lib,
                _mask_iv(iv_sub_py(iv_sub_py(Z31_ppmp, Z31_ppmm), Z22_ppmm), s34_m),
                _mask_iv(iv_neg_py(Z22_pmpm_p), s1324_m),
            ),
        )
        GY3_s = iv_conj_c(lib, T, GY3_b, nt)

        for J2, sl in dJ["J3_present"]:
            ix = np.ix_(sl, sl)
            G_X3[J2].nlo = np.nextafter(G_X3[J2].nlo + GX3_s.nlo[ix], np.inf)
            G_X3[J2].hi  = np.nextafter(G_X3[J2].hi  + GX3_s.hi[ix], np.inf)
            G_Y3[J2].nlo = np.nextafter(G_Y3[J2].nlo + GY3_s.nlo[ix], np.inf)
            G_Y3[J2].hi  = np.nextafter(G_Y3[J2].hi  + GY3_s.hi[ix], np.inf)

        # g_p, g_q diagonal contributions
        C_s23_pmmm_s34 = iv_conj_c(lib, S23, _mask_iv(Z_pmmm, s34_m), nt)
        C_s23_22pmpm = iv_conj_c(lib, S23, Z22_pmpm, nt)
        for r in range(m):
            a_val = int(bal_a[r])
            inv_q = Fraction(1, 2 * a_val + 1)
            # Z_ppmm - Z_pmmm + Z31_ppmm + Z22_ppmm - C_s23_pmmm - C_s23_pmmm_s34
            gp_r = iv_add_py(lib, iv_sub_py(IvArr(np.array([Z_ppmm.nlo[r, r]]), np.array([Z_ppmm.hi[r, r]])),
                                            IvArr(np.array([Z_pmmm.nlo[r, r]]), np.array([Z_pmmm.hi[r, r]]))),
                             iv_add_py(lib, IvArr(np.array([Z31_ppmm.nlo[r, r]]), np.array([Z31_ppmm.hi[r, r]])),
                                            IvArr(np.array([Z22_ppmm.nlo[r, r]]), np.array([Z22_ppmm.hi[r, r]]))))
            gp_r = iv_sub_py(gp_r, IvArr(np.array([C_s23_pmmm.nlo[r, r]]), np.array([C_s23_pmmm.hi[r, r]])))
            gp_r = iv_sub_py(gp_r, IvArr(np.array([C_s23_pmmm_s34.nlo[r, r]]), np.array([C_s23_pmmm_s34.hi[r, r]])))
            _add_gp_scaled(a_val, gp_r, inv_q)
            sn, sh = _frac_to_iv(inv_q)
            gq_t = iv_mul_elem_py(IvArr(np.array([sn]), np.array([sh])),
                                  IvArr(np.array([C_s23_22pmpm.nlo[r, r]]), np.array([C_s23_22pmpm.hi[r, r]])))
            g_q.nlo[a_val] = np.nextafter(g_q.nlo[a_val] + gq_t.nlo[0], np.inf)
            g_q.hi[a_val]  = np.nextafter(g_q.hi[a_val]  + gq_t.hi[0], np.inf)

        # Z_y31_seq, Z_y22_bal
        Z_y31_b = iv_sub_py(Z31_ppmm, Z31_ppmp)
        Z_y31_seq[J] = iv_sym_py(iv_add_py(lib, iv_sub_py(Z31_pppp, Z31_pppm), iv_conj_c(lib, T, Z_y31_b, nt)))
        Zy22 = iv_sym_py(iv_add_py(lib, iv_sub_py(Z22_pppp, Z22_pppm), iv_add_py(lib, Z22_ppmm, Z22_pmpm)))
        offJ = int(ops.X_off[J])
        Z_y22_nlo_flat[offJ:offJ + m * m] = Zy22.nlo.reshape(-1)
        Z_y22_hi_flat[offJ:offJ + m * m] = Zy22.hi.reshape(-1)

    # 3D. Certified Y31 adjoint and certified ZERO-TRUNCATION Y22 adjoint!
    W_y31_seq = {J: IvArr.zeros((ops.blocks_4[J]["m"], ops.blocks_4[J]["m"])) for J in range(ops.nJ)}
    for i1, i2, J3_2, K3_2, common_J, C_adj in ops.y31_C_adj:
        kJ = len(common_J)
        m1, m2 = len(ops.j12_by_J3[J3_2]), len(ops.j12_by_J3[K3_2])
        # Stack Z_y31_seq subblocks as (kJ, m1*m2) interval matrix -> C_adj (kJ x kJ) @ Z_stack (kJ x m1*m2)!
        Zn_st = np.empty((kJ, m1 * m2), dtype=np.float64)
        Zh_st = np.empty((kJ, m1 * m2), dtype=np.float64)
        for ip, Jp in enumerate(common_J):
            ix = np.ix_(ops.seq_slices[(Jp, J3_2)], ops.seq_slices[(Jp, K3_2)])
            Zn_st[ip] = Z_y31_seq[Jp].nlo[ix].reshape(-1)
            Zh_st[ip] = Z_y31_seq[Jp].hi[ix].reshape(-1)
        W_st = iv_matmul_c(lib, C_adj, IvArr(Zn_st, Zh_st), nt)
        for ij, J in enumerate(common_J):
            sl1, sl2 = ops.seq_slices[(J, J3_2)], ops.seq_slices[(J, K3_2)]
            wn_b = W_st.nlo[ij].reshape(m1, m2); wh_b = W_st.hi[ij].reshape(m1, m2)
            ix12 = np.ix_(sl1, sl2)
            W_y31_seq[J].nlo[ix12] = np.nextafter(W_y31_seq[J].nlo[ix12] + wn_b, np.inf)
            W_y31_seq[J].hi[ix12]  = np.nextafter(W_y31_seq[J].hi[ix12]  + wh_b, np.inf)
            if i1 != i2:
                ix21 = np.ix_(sl2, sl1)
                W_y31_seq[J].nlo[ix21] = np.nextafter(W_y31_seq[J].nlo[ix21] + wn_b.T, np.inf)
                W_y31_seq[J].hi[ix21]  = np.nextafter(W_y31_seq[J].hi[ix21]  + wh_b.T, np.inf)

    W_y22_nlo_flat = np.zeros(ops.total_X_flat, dtype=np.float64)
    W_y22_hi_flat = np.zeros(ops.total_X_flat, dtype=np.float64)
    lib.iv_y22_adjoint_omp(
        dim, ops.nJ,
        ops.m_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        ops.X_off.ctypes.data_as(ctypes.POINTER(ctypes.c_longlong)),
        ops.bal_idx_flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        _dp(Z_y22_nlo_flat), _dp(Z_y22_hi_flat),
        _dp(W_y22_nlo_flat), _dp(W_y22_hi_flat), nt,
    )

    # 3E. Combine W_bal_tot[J] + T^T W_y31_seq[J] T + W_y22_bal[J], negate -> Z4, EXACT S_4 GROUP AVERAGE, RUMP PD CHECK!
    delta_4 = 0.0
    min_z4_margin = 1e300
    z4_pd_cnt = 0
    max_z4_width = 0.0
    for J in range(ops.nJ):
        dJ = ops.blocks_4[J]; m = dJ["m"]; offJ = int(ops.X_off[J])
        Wy22 = IvArr(W_y22_nlo_flat[offJ:offJ + m * m].reshape(m, m), W_y22_hi_flat[offJ:offJ + m * m].reshape(m, m))
        Wy31_b = iv_conj_c(lib, dJ["TT"], W_y31_seq[J], nt)
        W_all = iv_sym_py(iv_add_py(lib, W_bal_tot[J], iv_add_py(lib, Wy31_b, Wy22)))
        Z_raw = iv_neg_py(W_all)
        # Exact S_4 group average via 1-conjugation S_4 / D_4 formula!
        # Step 1: V_4 = {e, s12, s34, s12*s34} -> exact parity masking (a%2==a'%2 and b%2==b'%2)!
        v4_keep = (dJ["s12_mask"] > 0) & (dJ["s34_mask"] > 0)
        A4 = IvArr(np.where(v4_keep, Z_raw.nlo, 0.0), np.where(v4_keep, Z_raw.hi, 0.0))
        # Step 2: D_4 = V_4 u s1324*V_4 -> exact signed permutation average (division by 2 is exact!)
        p1324 = dJ["p1324"]; s1324_m = dJ["s1324_mask"]
        A4_p = _mask_iv(IvArr(A4.nlo[p1324][:, p1324].copy(), A4.hi[p1324][:, p1324].copy()), s1324_m)
        A8 = IvArr(np.nextafter(0.5 * (A4.nlo + A4_p.nlo), np.inf), np.nextafter(0.5 * (A4.hi + A4_p.hi), np.inf))
        # Step 3: S_4 = D_4 u s23*D_4 u (s34*s23*s34)*D_4 -> 1 conjugation B = S23 @ A8 @ S23, then (A8 + B + s34_m * B)/3!
        B = iv_conj_c(lib, dJ["S23_bal"], A8, nt)
        B34 = _mask_iv(B, dJ["s34_mask"])
        sum3 = iv_add_py(lib, A8, iv_add_py(lib, B, B34))
        c3n, c3h = _frac_to_iv(Fraction(1, 3))
        Z_bar = iv_sym_py(iv_mul_elem_py(IvArr(np.full((m, m), c3n), np.full((m, m), c3h)), sum3))
        max_z4_width = max(max_z4_width, Z_bar.max_width())

        ok_z, mgn_z = iv_rump_pd_cert(lib, Z_bar, nt)
        if ok_z:
            z4_pd_cnt += 1
            min_z4_margin = min(min_z4_margin, mgn_z)
        else:
            # Compute certified shift d_J > 0 such that Z_bar + d_J*(2J+1)*I passes Rump PD!
            M_mid = Z_bar.mid()
            ev0 = float(np.linalg.eigvalsh(0.5 * (M_mid + M_mid.T))[0])
            d_try = max(1e-9, (-ev0) / float(2 * J + 1) * 1.5 + 1e-8)
            certified_shift = False
            for _ in range(12):
                Z_sh = Z_bar.copy()
                shift_iv = iv_scale_pt_py(IvArr.from_point(np.array([float(2 * J + 1)])), d_try)
                idx_d = np.arange(m)
                Z_sh.nlo[idx_d, idx_d] = np.nextafter(Z_sh.nlo[idx_d, idx_d] + shift_iv.nlo[0], np.inf)
                Z_sh.hi[idx_d, idx_d]  = np.nextafter(Z_sh.hi[idx_d, idx_d]  + shift_iv.hi[0], np.inf)
                ok_s, mgn_s = iv_rump_pd_cert(lib, Z_sh, nt)
                if ok_s:
                    delta_4 = max(delta_4, d_try)
                    certified_shift = True
                    break
                d_try *= 2.0
            if not certified_shift:
                delta_4 = 1e9

    # ================================================================
    # 4. FOLD G_Y3 -> G_X3, g_q -> g_p -> G_X3, SUBTRACT UNREDUCED EQUALITIES mu_eq, S_3 AVERAGE -> eps_3!
    # ================================================================
    for J2p in ops.J3_2_list:
        GYp = iv_sym_py(G_Y3[J2p])
        for J2, ia_p, ib_p, pa, pb, cn, ch in ops.y3_entries[J2p]:
            t = iv_mul_elem_py(IvArr(np.array([cn]), np.array([ch])),
                               IvArr(np.array([GYp.nlo[ia_p, ib_p]]), np.array([GYp.hi[ia_p, ib_p]])))
            G_X3[J2].nlo[pa, pb] = np.nextafter(G_X3[J2].nlo[pa, pb] + t.nlo[0], np.inf)
            G_X3[J2].hi[pa, pb]  = np.nextafter(G_X3[J2].hi[pa, pb]  + t.hi[0], np.inf)

    # Fold g_q -> g_p via Q_2copy^T
    QT = IvArr(ops.Q_2copy.nlo.T.copy(), ops.Q_2copy.hi.T.copy())
    gq_col = IvArr(g_q.nlo.reshape(dim, 1), g_q.hi.reshape(dim, 1))
    gp_from_q = iv_matmul_c(lib, QT, gq_col, nt)
    g_p_tot = iv_add_py(lib, g_p, IvArr(gp_from_q.nlo[:, 0], gp_from_q.hi[:, 0]))

    # Subtract unreduced mu_eq equality gradients!
    # Collect KL3 weights in batch for exact GMP 6j!
    kl3_args, kl3_mn, kl3_md, kl3_sg, kl3_items = [], [], [], [], []
    for r, meta in enumerate(man["eq_meta"]):
        mu = float(mu_eq[r])
        if mu == 0.0:
            continue
        kind = meta["kind"]
        if kind == "trace_p":
            for a in range(dim):
                g_p_tot.nlo[a] = np.nextafter(g_p_tot.nlo[a] + mu, np.inf)
                g_p_tot.hi[a]  = np.nextafter(g_p_tot.hi[a]  - mu, np.inf)
        elif kind == "trace_swap":
            for a in range(dim):
                ms = mu * ops.swap[a]
                g_p_tot.nlo[a] = np.nextafter(g_p_tot.nlo[a] + ms, np.inf)
                g_p_tot.hi[a]  = np.nextafter(g_p_tot.hi[a]  - ms, np.inf)
        elif kind == "KL2":
            L = int(meta["L"])
            for J in range(dim):
                c_q = Fraction(int(ops.swap[J]), K) - Fraction(1, K * K)
                cn, ch = _frac_to_iv(c_q)
                lam_iv = IvArr(np.array([ops.lam.nlo[L, J]]), np.array([ops.lam.hi[L, J]]))
                term = iv_scale_pt_py(iv_mul_elem_py(IvArr(np.array([cn]), np.array([ch])), lam_iv), mu)
                g_p_tot.nlo[J] = np.nextafter(g_p_tot.nlo[J] + term.hi[0], np.inf)
                g_p_tot.hi[J]  = np.nextafter(g_p_tot.hi[J]  + term.nlo[0], np.inf)
        elif kind == "Pi2_3":
            a = int(meta["a"])
            for J2 in ops.J3_2_list:
                pm = ops.pos_in_J3[J2]
                if a not in pm:
                    continue
                ia = pm[a]; m3 = len(ops.j12_by_J3[J2])
                # h = (J2+1) * (sum_c X3[ia,c] S23[c,ia] - X3[ia,ia]/K)
                # grad w.r.t. X3[ia,c] (symmetrized): 0.5*(J2+1)*(e_ia S23[:,ia]^T + S23[:,ia] e_ia^T) - ((J2+1)/K) e_ia e_ia^T
                # Subtract mu * grad from G_X3[J2]:
                S23_col = IvArr(ops.S23_3[J2].nlo[:, ia].copy(), ops.S23_3[J2].hi[:, ia].copy())
                s_col = iv_scale_pt_py(iv_scale_pt_py(S23_col, 0.5 * float(J2 + 1)), mu)
                G_X3[J2].nlo[ia, :] = np.nextafter(G_X3[J2].nlo[ia, :] + s_col.hi, np.inf)
                G_X3[J2].hi[ia, :]  = np.nextafter(G_X3[J2].hi[ia, :]  + s_col.nlo, np.inf)
                G_X3[J2].nlo[:, ia] = np.nextafter(G_X3[J2].nlo[:, ia] + s_col.hi, np.inf)
                G_X3[J2].hi[:, ia]  = np.nextafter(G_X3[J2].hi[:, ia]  + s_col.nlo, np.inf)
                cn_d, ch_d = _frac_to_iv(Fraction(J2 + 1, K))
                c_diag_iv = iv_scale_pt_py(IvArr(np.array([cn_d]), np.array([ch_d])), mu)
                G_X3[J2].nlo[ia, ia] = np.nextafter(G_X3[J2].nlo[ia, ia] + c_diag_iv.nlo[0], np.inf)
                G_X3[J2].hi[ia, ia]  = np.nextafter(G_X3[J2].hi[ia, ia]  + c_diag_iv.hi[0], np.inf)
        elif kind == "KL3":
            L, u, v = int(meta["L"]), int(meta["u"]), int(meta["v"])
            for J2 in ops.J3_2_list:
                pm = ops.pos_in_J3[J2]
                if u in pm and v in pm:
                    kl3_items.append((J2, pm[u], pm[v], mu))
                    kl3_args.append((n, 2 * u, J2, 2 * v, n, 2 * L))
                    kl3_mn.append((J2 + 1) ** 2)
                    kl3_md.append(1)
                    kl3_sg.append(1 if (((J2 + n) // 2) % 2 == 0) else -1)

    # Fold g_p_tot -> G_X3 diagonal
    for J2 in ops.J3_2_list:
        for ia, a in enumerate(ops.j12_by_J3[J2]):
            c_q = Fraction(J2 + 1, K)
            cn, ch = _frac_to_iv(c_q)
            t = iv_mul_elem_py(IvArr(np.array([cn]), np.array([ch])), IvArr(np.array([g_p_tot.nlo[a]]), np.array([g_p_tot.hi[a]])))
            G_X3[J2].nlo[ia, ia] = np.nextafter(G_X3[J2].nlo[ia, ia] + t.nlo[0], np.inf)
            G_X3[J2].hi[ia, ia]  = np.nextafter(G_X3[J2].hi[ia, ia]  + t.hi[0], np.inf)

    # Accumulate KL3 gradients per J2: grad_X3(O[iu,iv]) = R3[:,iu] @ ((S12 - I/K) R3[:,iv])^T!
    if kl3_items:
        k3n, k3h = batch_6j_iv(lib, kl3_args, kl3_mn, kl3_md, kl3_sg, nt)
        # Build W_kl3_O[J2] of shape (m3, m3) where W_kl3_O[iu, iv] += mu * w6 -> grad = R3 @ W_kl3_O @ R3^T @ (S12 - I/K)
        W_kl3_O = {J2: IvArr.zeros((len(ops.j12_by_J3[J2]), len(ops.j12_by_J3[J2]))) for J2 in ops.J3_2_list}
        for idx, (J2, iu, iv, mu) in enumerate(kl3_items):
            t = iv_scale_pt_py(IvArr(np.array([k3n[idx]]), np.array([k3h[idx]])), mu)
            W_kl3_O[J2].nlo[iu, iv] = np.nextafter(W_kl3_O[J2].nlo[iu, iv] + t.nlo[0], np.inf)
            W_kl3_O[J2].hi[iu, iv]  = np.nextafter(W_kl3_O[J2].hi[iu, iv]  + t.hi[0], np.inf)
        for J2 in ops.J3_2_list:
            # Tr(W_O^T R3^T X3 (S12 - I/K) R3) = Tr( ((S12 - I/K) R3 W_O^T R3^T) X3 )
            # Wait: check! In 04_4copy_s4_sdp.py: O = R3^T @ X3 @ (S12 - I/K) @ R3, so O[iu, iv] = R3[:,iu]^T X3 (S12-I/K) R3[:,iv].
            # Thus sum_{iu,iv} W_O[iu,iv] O[iu,iv] = Tr( (R3 @ W_O @ R3^T @ (S12 - I/K))^T X3 ) = Tr( ((S12 - I/K) R3 W_O^T R3^T) X3 )!
            # Symmetrize grad = 0.5*(M + M^T) where M = R3 @ W_O @ R3^T @ diag(S12 - 1/K)!
            R = ops.R3[J2]
            S12m_vec = ops.S12_3[J2] - (1.0 / float(K))
            # T1 = R @ W_O @ R^T (R is symmetric!)
            T1 = iv_matmul_c(lib, iv_matmul_c(lib, R, W_kl3_O[J2], nt), R, nt)
            # Multiply columns by exact S12m_vec (entries are +0.5 or -1.5 — BOTH EXACT IEEE-754 DOUBLES!)
            Mn = np.where(S12m_vec[None, :] >= 0, S12m_vec[None, :] * T1.nlo, (-S12m_vec[None, :]) * T1.hi)
            Mh = np.where(S12m_vec[None, :] >= 0, S12m_vec[None, :] * T1.hi,  (-S12m_vec[None, :]) * T1.nlo)
            M_grad = iv_sym_py(IvArr(np.nextafter(Mn, np.inf), np.nextafter(Mh, np.inf)))
            G_X3[J2] = iv_sub_py(G_X3[J2], M_grad)

    # Exact S_3 group average of G_X3[J2] + certified upper bound eps_3 on Frobenius norm!
    eps3_sq_hi = 0.0
    for J2 in ops.J3_2_list:
        S12 = ops.S12_3[J2]
        s12_m = np.outer(S12, S12)
        G_s = iv_sym_py(G_X3[J2])
        A2 = IvArr(np.where(s12_m > 0, G_s.nlo, 0.0), np.where(s12_m > 0, G_s.hi, 0.0))
        B = iv_conj_c(lib, ops.S23_3[J2], A2, nt)
        B12 = _mask_iv(B, s12_m)
        sum3 = iv_add_py(lib, A2, iv_add_py(lib, B, B12))
        c3n, c3h = _frac_to_iv(Fraction(1, 3))
        m3 = len(S12)
        G_bar = iv_sym_py(iv_mul_elem_py(IvArr(np.full((m3, m3), c3n), np.full((m3, m3), c3h)), sum3))
        # Certified upper bound on |G_bar[i,j]| = max(0, G_bar.nlo[i,j], G_bar.hi[i,j])
        abs_hi = np.maximum(0.0, np.maximum(G_bar.nlo, G_bar.hi))
        sq_hi = np.nextafter(abs_hi * abs_hi, np.inf)
        for v_s in sq_hi.reshape(-1):
            eps3_sq_hi = float(np.nextafter(eps3_sq_hi + float(v_s), np.inf))

    eps_3 = float(np.nextafter(math.sqrt(eps3_sq_hi), np.inf))
    sqrt8_hi = float(np.nextafter(math.sqrt(8.0), np.inf))
    b_hi = float(b_iv.hi[0])
    # Exact outward-rounded contradiction: b^+ + sqrt(8)^+ * eps_3 + 16 * delta_4 < 0
    term_e3 = float(np.nextafter(sqrt8_hi * eps_3, np.inf))
    term_d4 = float(np.nextafter(16.0 * delta_4, np.inf))
    contra_hi = float(np.nextafter(np.nextafter(b_hi + term_e3, np.inf) + term_d4, np.inf))

    passed = (
        lin3_ok and psd3_ok and psd4_ok
        and math.isfinite(b_hi) and math.isfinite(eps_3) and math.isfinite(delta_4) and math.isfinite(contra_hi)
        and (delta_4 < 1e8)
        and (contra_hi < 0.0)
    )
    dt = time.time() - t0
    rep = {
        "label": label, "passed": passed, "elapsed_s": dt,
        "b_hi": b_hi, "b_lo": float(-b_iv.nlo[0]),
        "eps_3": eps_3, "delta_4": delta_4,
        "contra_hi": contra_hi,
        "min_lin3": min_lin3, "psd3_ok": psd3_ok, "min_psd3_margin": min_psd3_margin,
        "psd4_ok": psd4_ok, "min_psd4_margin": min_psd4_margin,
        "z4_pd_cnt": z4_pd_cnt, "z4_total": ops.nJ, "min_z4_margin": min_z4_margin,
        "max_z4_width": max_z4_width,
    }
    print(
        f"  [{label:14s} | {dt:5.1f}s] PASS={passed} | b^+={b_hi:+.8e} | eps_3={eps_3:.3e} | delta_4={delta_4:.3e} | "
        f"b^+ + sqrt(8)*eps_3 + 16*delta_4 = {contra_hi:+.8e}\n"
        f"    cones: lin3>={min_lin3:+.2e} | psd3_Rump={psd3_ok}(min_mgn={min_psd3_margin:+.2e}) | "
        f"psd4_Rump={psd4_ok}(min_mgn={min_psd4_margin:+.2e}) | Z4_bar_Rump={z4_pd_cnt}/{ops.nJ}(min_mgn={min_z4_margin:+.2e}, max_iv_w={max_z4_width:.2e})",
        flush=True,
    )
    return passed, rep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--skip-corruptions", action="store_true")
    args = ap.parse_args()

    t_all = time.time()
    print(f"=== STANDALONE UNREDUCED GMP + FE_UPWARD INTERVAL VERIFIER (__debug__={__debug__}) ===", flush=True)
    lib, c_path, so_path = compile_interval_lib()
    try:
        run_startup_self_tests(lib, args.threads)
        man_p = pathlib.Path(args.manifest)
        man, arrays, sha = load_unreduced_witness(man_p)
        print(f"  Authenticated witness: {man['bin_file']} ({man['bin_size_bytes']:,} B, SHA256={sha})", flush=True)
        ops = UnreducedPhysicalOperators(lib, int(man["n"]), int(man["d"]), int(man["K"]), args.threads)

        ok, rep = verify_witness_once(ops, man, arrays, label="GENUINE")
        _require(ok, f"GENUINE witness FAILED outward-rounded interval verification: {rep}")

        if not args.skip_corruptions:
            print("\n  Running 3/3 corrupted-witness rejection tests:", flush=True)
            # Test 1: Flip tr4 -> breaks b^+ < 0
            a1 = {k: v.copy() for k, v in arrays.items()}; a1["tr4"][0] -= 1.0
            ok1, _ = verify_witness_once(ops, man, a1, label="CORRUPT_TR4")
            _require(not ok1, "CORRUPT_TR4 MUST be rejected!")

            # Test 2: Perturb mu_eq -> breaks unreduced eps_3!
            a2 = {k: v.copy() for k, v in arrays.items()}; a2["mu_eq"][0] += 1e-2
            ok2, _ = verify_witness_once(ops, man, a2, label="CORRUPT_MUEQ")
            _require(not ok2, "CORRUPT_MUEQ MUST be rejected!")

            # Test 3: Inject negative diagonal into psd4 -> breaks Rump psd4 PD!
            a3 = {k: v.copy() for k, v in arrays.items()}; a3["M_pppm_upper"][0] -= 1e-3
            ok3, _ = verify_witness_once(ops, man, a3, label="CORRUPT_PSD4")
            _require(not ok3, "CORRUPT_PSD4 MUST be rejected!")
            print("  3/3 CORRUPTED-WITNESS REJECTION TESTS PASSED!", flush=True)

        print(
            f"\n>>> UNCONDITIONAL UNREDUCED OUTWARD-ROUNDED INTERVAL PROOF VERIFIED FOR n={man['n']}, d={man['d']} "
            f"(b^+ + sqrt(8)^+*eps_3 + 16*delta_4 = {rep['contra_hi']:+.8e} < 0, {time.time()-t_all:.1f}s)!! <<<",
            flush=True,
        )
    finally:
        for p in (c_path, so_path):
            if p.exists():
                try:
                    p.unlink()
                except OSError:
                    pass


if __name__ == "__main__":
    main()
