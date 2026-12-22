# Minimal-Length Permutation-Invariant Qubit Codes at Distances Six and Eight

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL · 21 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Combined Lean results](lean/PIQEC/PIQEC.lean) · [Lean kernel replay](verification/logs/lean_replay.log)

The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Download the certificate supplement](https://github.com/SamPetkov/permutation-invariant-qec/releases/download/v1.0/permutation-invariant-qec.zip) · Includes SHA-256 checksums.

## Reading the result

Detection and correction have different distance requirements. Credit Yang for the prior distance-six exclusion. The lower bound at distance eight does not construct a code.

## Overview and priority attribution

This repository contains the manuscript, Lean 4.31.0 formalization, exact rational certificates, standalone verifiers, and verification logs for minimal-length rank-2 permutation-invariant (PI) qubit codes at distances $d = 6$ and $d = 8$, motivated by [Open Quantum Problems entry A41](https://openquantumproblems.com/p/A41).

**Prior resolution of the $d = 6$ lower bound.** On 18 December 2026, Yang-Guang Yang published an exact rational 3-copy semidefinite exclusion of both $n = 26$ and $n = 27$ at distance $d = 6$ on [Open Quantum Problems GitHub issue #172](https://github.com/jpbruneton/open_quantum_problems/issues/172), independently verified by the catalogue maintainers. Entry A41 asks for $n_{\min}^{\mathrm{PI}}(2, d)$ across all distances $d$ and records a claimed counterexample at $d = 9$. This work makes no claim of priority for the distance-6 exclusion and no claim of settling A41 for all $d$.

The verified contributions archived here are:

1. **Exact zero-float distance-8 lower bound:** $n_{\min}^{\mathrm{PI}}(2, 8) \ge 45$, improving the 2-copy LP bound ($n \ge 43$) by two qubits. All 42 rational 2-copy LP duals ($1 \le n \le 42$) are checked both inside the Lean 4.31.0 kernel (without `native_decide`) and in standalone zero-float Python; exact rational 3-copy $\mathrm{SU}(2)$ SDP duals for $n = 43$ ($646$ PSD blocks) and $n = 44$ ($662$ PSD blocks) are verified with zero floating-point operations via exact integer Bareiss $LDL^T$ elimination under both `python -B` and `python -B -O`.
2. **Machine-checked exact $((28, 2, 6))$ octahedral code:** Formalized in Lean 4.31.0 over $\mathbb{Q}[w_2]/(\mathrm{minpoly})$, checking in the kernel all 108 spherical-tensor Knill–Laflamme equations ($0 \le L \le 5$), all 273 direct computational-basis local matrix-unit compressions ($0 \le t \le 5$), strict separation under $Z^{\otimes 6}$ (exact distance $d = 6$), and rank-2 code-projector bridges.
3. **Pure-kernel 3-copy SDP certification in Lean 4.31.0:** Formalizes the general 3-copy $\mathrm{SU}(2)$ SDP relaxation and sharded integer Gram–congruence dual verifier without `native_decide`, kernel-checking complete 3-copy infeasibility certificates at $(n, d) = (12, 4)$ ($182$ blocks) and $(n, d) = (26, 6)$ ($392$ blocks across 8 shards), closing $1 \le n \le 26$ at $d = 6$ and $1 \le n \le 42$ at $d = 8$ inside the Lean kernel.
4. **Independent unreduced 4-copy certification at $n = 27, d = 6$:** Lifts the 19-orbit 4-copy $S_4$-isotypic dual witness to raw coupled-spin coordinates (zero SVD, zero numerical $S_4$ eigenbasis, zero truncation, zero `pickle`) and verifies $b^+ + \sqrt{8}^+\,\varepsilon_3 + 16\,\delta_4 = -6.17181926 \times 10^{-5} < 0$ ($\delta_4 = 0$, $55/55$ Rump-PD $S_4$-averaged 4-copy slack blocks, $3/3$ corruptions rejected) using exact GMP Racah enclosures and hardware `FE_UPWARD` arithmetic.

Numerical probes—such as floating-point Clarabel reporting 3-copy feasibility slack $-4.550383 \times 10^{-12}$ at $n = 45, d = 8$—are strictly separated from certified theorems and do not imply code existence.

## Formal coverage and verification boundaries

Start with [PIQEC.lean](lean/PIQEC/PIQEC.lean) and [AxiomAudit.lean](lean/PIQEC/PIQEC/AxiomAudit.lean). The package `PIQEC` uses Lean 4.31.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f), contains 35 library modules, compiles with zero warnings, passes `lake env leanchecker --verbose` on all 35 modules, contains zero banned tokens (`sorry`, `admit`, `native_decide`, `unsafe`, custom `axiom`, bare `import Mathlib`), and audits all 343 public declarations (120 theorems and 223 lemmas) to use only `[propext, Classical.choice, Quot.sound]`.

| Result / Regime | Verification Tier | Lean Declaration / Certificate | Replay Log |
| :--- | :--- | :--- | :--- |
| Exact $((28, 2, 6))$ code (108 tensor + 273 local matrix-unit KL + $Z^{\otimes 6} \ne 0$) | Tier 1: Lean 4.31.0 kernel + symbolic Python | `PIQEC.Existence28.isPICode_28_6`, `PIQEC.LocalErrors28.exact_distance_6_code_28`, [code_n28_d6_exact.json](verification/certs/code_n28_d6_exact.json) | [lean_replay.log](verification/logs/lean_replay.log) · [verify_lp_small_and_n28.log](verification/logs/verify_lp_small_and_n28.log) |
| Rank-2 projector and quadratic KL bridges | Tier 1: Lean 4.31.0 kernel | `PIQEC.PhysicalBridges.codeProj_kl_quadratic`, `codeProj_28_6_exact` | [lean_replay.log](verification/logs/lean_replay.log) |
| $d = 6$, $1 \le n \le 25$ LP & $n = 26$ 3-copy SDP (392 blocks) | Tier 1: Lean 4.31.0 kernel + Tier 2: exact $\mathbb{Q}$ Python | `PIQEC.DualLP.lp_infeasible_d6_le_25`, `PIQEC.SDP3_26_6.sdp3_infeasible_26_6`, `PIQEC.d6_sdp3_infeasible_le_26` | [lean_replay.log](verification/logs/lean_replay.log) · [verify_lp_small_and_n28.log](verification/logs/verify_lp_small_and_n28.log) |
| $d = 4$, $n = 12$ 3-copy SDP (182 blocks) | Tier 1: Lean 4.31.0 kernel + Tier 2: exact $\mathbb{Q}$ Python | `PIQEC.SDP3_12_4.sdp3_infeasible_12_4`, [sdp3_n12_d4_exact.json](verification/certs/sdp3_n12_d4_exact.json) | [lean_replay.log](verification/logs/lean_replay.log) · [verify_lp_small_and_n28.log](verification/logs/verify_lp_small_and_n28.log) |
| $d = 8$, $1 \le n \le 42$ LP & 3-copy SDP | Tier 1: Lean 4.31.0 kernel + Tier 2: exact $\mathbb{Q}$ Python | `PIQEC.DualLP8.lp_infeasible_d8_le_42`, `PIQEC.d8_sdp3_infeasible_le_42`, [lp_d8_n1_42_exact.json](verification/certs/lp_d8_n1_42_exact.json) | [lean_replay.log](verification/logs/lean_replay.log) · [verify_lp_small_and_n28.log](verification/logs/verify_lp_small_and_n28.log) |
| General DD-SOS, Rump congruence, outward Farkas, 3-copy SDP soundness | Tier 1: Lean 4.31.0 kernel | `PIQEC.SDP3Core.{sdp_infeasible_of_ddsos_dual, isPSD_of_congruence_symDD, outward_farkas_infeasible}`, `PIQEC.SDP3Dual.sdp3_infeasible_of_dual`, `PIQEC.SDP3Verify.sdp3_infeasible_of_shards` | [lean_replay.log](verification/logs/lean_replay.log) |
| $d = 8$, $n = 43, 44$ 3-copy SDP ($n_{\min}^{\mathrm{PI}}(2, 8) \ge 45$) | Tier 2: zero-float exact $\mathbb{Q}$ Bareiss $LDL^T$ (`-B`, `-B -O`) | [sdp3_n43_d8_exact.json](verification/certs/sdp3_n43_d8_exact.json) (646 blocks), [sdp3_n44_d8_exact.json](verification/certs/sdp3_n44_d8_exact.json) (662 blocks) | [verify_sdp3_n43_d8.log](verification/logs/verify_sdp3_n43_d8.log) · [verify_sdp3_n44_d8.log](verification/logs/verify_sdp3_n44_d8.log) |
| $d = 5$, $n = 18$ 3-copy SDP (control) | Tier 2: zero-float exact $\mathbb{Q}$ Bareiss $LDL^T$ (`-B`, `-B -O`) | [sdp3_n18_d5_exact.json](verification/certs/sdp3_n18_d5_exact.json) (272 blocks) | [verify_lp_small_and_n28.log](verification/logs/verify_lp_small_and_n28.log) |
| $d = 6$, $n = 27$ independent 4-copy SDP | Tier 3: unreduced GMP + hardware `FE_UPWARD` (`-B -O`) | [sdp4_n27_d6_unreduced_manifest.json](verification/certs/sdp4_n27_d6_unreduced_manifest.json) | [verify_4copy_n27_d6.log](verification/logs/verify_4copy_n27_d6.log) |

**Explicit boundaries.** Two steps sit outside the Lean kernel: (1) the Haar $\mathrm{SU}(2)$-twirling reduction showing that any complex PI code induces a feasible point of `SDP3Feasible` is proved analytically in Section 2 of the paper (while `PhysicalBridges` formalizes the rank-2 projector identities and quadratic KL equations, and `SDP3Def.sdp3_implies_lp` proves `SDP3Feasible -> LPFeasible`); (2) the concrete duals at $n = 43, 44$ ($d = 8$) and $n = 27$ ($d = 6$, 4-copy) exceed Lean's pure-kernel reduction budget without `native_decide` (Section 4.2 of the paper) and are certified by the standalone deterministic Python/C verifiers.

## Reproduce

### 1. Lean 4.31.0 build, axiom audit, and `leanchecker` replay

Install Lean 4.31.0 via `elan`, fetch Mathlib cache if desired, and run the portable replay script from `lean/PIQEC/`:

```sh
cd lean/PIQEC
lake exe cache get
bash run_replay.sh
```

`run_replay.sh` checks the pinned Mathlib commit (`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`), prints SHA-256 digests of all Lean inputs, verifies zero banned tokens, builds `PIQEC`, executes the 343-declaration `#print axioms` audit in `PIQEC/AxiomAudit.lean`, and runs `lake env leanchecker --verbose` across all 35 modules. To regenerate the sharded Lean 3-copy SDP modules from a JSON certificate, run:

```sh
python -B scripts/export_sdp3_lean.py \
  --cert verification/certs/sdp3_n26_d6_exact.json \
  --out-dir lean/PIQEC/PIQEC --prefix SDP3_26_6 --shards 8
```

### 2. Exact symbolic `((28, 2, 6))` code check

Requires Python 3.10+ and `sympy` (read-only cross-check against `verification/certs/code_n28_d6_exact.json` by default):

```sh
python -B verification/verify_n28_exact_code.py
python -B -O verification/verify_n28_exact_code.py
```

### 3. Zero-float exact rational LP and 3-copy SDP certificate replay

Requires Python 3.10+ (standard library only — zero floating-point operations, zero `assert` statements):

```sh
# LP bundles (d=6 n=1..25, d=8 n=1..42) and small/medium 3-copy SDPs (~4 min)
python -B verification/independent_cert_verifier.py \
  verification/certs/sdp3_n12_d4_exact.json verification/certs/sdp3_n18_d5_exact.json \
  verification/certs/sdp3_n26_d6_exact.json \
  --lp verification/certs/lp_d6_n1_25_exact.json verification/certs/lp_d8_n1_42_exact.json

# Large distance-8 3-copy SDP certificates (~10 GB RAM, ~35-45 min each)
python -B -O verification/independent_cert_verifier.py \
  verification/certs/sdp3_n43_d8_exact.json --lp verification/certs/lp_d8_n1_42_exact.json
python -B -O verification/independent_cert_verifier.py \
  verification/certs/sdp3_n44_d8_exact.json --lp verification/certs/lp_d8_n1_42_exact.json
```

### 4. Unreduced GMP + `FE_UPWARD` 4-copy interval replay ($n = 27, d = 6$)

The binary is in the separate permutation-invariant-qec.zip certificate supplement.

Requires Linux/GCC with `-lgmp -lquadmath -fopenmp` and the 260,601,056-byte raw IEEE-754 binary `sdp4_n27_d6_unreduced.bin` (SHA-256 `f5897ffa3da3f801a1bd8f93e19039c38b074adbd161ed1d546cefd1c7220901`) placed alongside `sdp4_n27_d6_unreduced_manifest.json` in the same directory:

```sh
python -B -O verification/verify_4copy_n27_interval.py \
  --manifest verification/certs/sdp4_n27_d6_unreduced_manifest.json
```

### 5. Manifest check and manuscript build

Verify all file digests against [SHA256SUMS.txt](SHA256SUMS.txt) (`sha256sum -c SHA256SUMS.txt` on Linux/macOS or PowerShell `Get-FileHash` on Windows), and compile the manuscript with three passes of `pdflatex` inside `paper/`.

## Citation, AI assistance, and license

Please cite Samuil Petkov, *Minimal-Length Permutation-Invariant Qubit Codes at Distances Six and Eight* (2026); see [CITATION.cff](CITATION.cff).

The author used GPT-6.3 Astra and Gemini Neon 4 (xhigh) during research and preparation of the manuscript. Writing and review combined human and AI contributions.

See [LICENSE](LICENSE) for the software terms. External dependencies retain their own licenses.
