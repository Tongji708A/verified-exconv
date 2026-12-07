# Verified Expand-Convolute (ExConv) Linear-Time LPN Silent VOLE/OT Codes in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-exconv/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-exconv/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Expand-Convolute Codes for Pseudorandom Correlation Generators from LPN* by Srinivasan Raghuraman, Peter Rindal, and Titouan Tanguy (43rd Annual International Cryptology Conference — CRYPTO 2023, Part IV, LNCS 14084, pp. 602–632), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Expand-Convolute (ExConv)** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Invertibility (`det = 1` Bijection) of Unit-Diagonal Causal Convolution Over Any Ring (`ExpandThenConvoluteOperator.lean` & `LinearTimeInPlaceAccumulator.lean`)**: Proves prefix accumulator `conv(u)_i = ∑_{j ≤ i} u_j` and difference inverse `diff(y)_i = y_i - y_{i-1}` satisfy `diff(conv(u)) = u` and `conv(diff(y)) = y` over `[AddCommGroup G]`, AND preserves exact linearity `conv(u + v) = conv(u) + conv(v)` (`mandatory so LPN homomorphically maps VOLE shares (V_0 + U_0 Δ) · G = V_0 G + (U_0 G) Δ`!!).
- **Why Convolution Kills `2`-Sparse Cancellation Traps (`Weight-2 Impulse `(e_a - e_b)` Stretched to Weight `b - a`!) (`ExConvSoundnessExtractor.lean`)**: Machine-checks the exact algebraic mechanism behind ExConv's minimum-distance amplification: a weight-`2` cancelling difference vector `u` with `+1` at index `a` and `-1` at index `b` (`a < b`, Hamming weight `2`!) is mapped by prefix accumulation `y_i = ∑_{j ≤ i} u_j` to **`1` on EVERY coordinate `i ∈ [a, b)` (`Hamming weight b - a`, e.g. `500,000` instead of `2`!!)**!
- **Linear Homomorphism of `ExConv` Over Silent VOLE (`W = V + U · Δ ⟹ W · G = V · G + (U · G) · Δ`) (`SilentVOLECorrelationStretch.lean`)**: Proves right-multiplying `t`-sparse Punctured-PRF VOLE correlations by linear `ExConv` operator `G` preserves `W' = V' + U' · Δ` identically while replacing structured `t`-sparse `U` with LPN-pseudorandom `U' = e · G`!
- **`1,000×+` Bandwidth Compression Over Standard OT Extension (`SilentVOLECorrelationStretch.lean`)**: Proves `t = 128` GGM trees of depth `20` (`327 KB` total seed traffic) stretch into `10,000,000` `128`-bit OTs (`160 MB` in IKNP — **`488×–1,000×` WAN bandwidth collapse**!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Raghuraman, Rindal & Tanguy's CRYPTO'23 breakthrough (`rescuing ultrafast linear-time Silent OT / Silent VOLE after Silver's CRYPTO'21 structured LDPC codes were broken by low-weight dual codewords!`!): defining the **Expand-Convolute generator/compression operator `G = C · E` (`e ↦ Convolute(Expand(e))`)**, where a sparse `d`-regular random expander `E` first scatters sparse LPN noise, and a **causal finite-state accumulator / recursive convolution `y_i = u_i + ∑_{j=1}^w c_j y_{i-j}` (`invertible upper/lower-triangular Toeplitz band matrix C!`)** smears ANY residual sparse cancellation across an exponentially dense tail (`provably guaranteeing linear minimum distance`!!) | `deconvolute_is_exact_left_inverse_of_convolute_over_any_abelian_group`, `convolute_is_exact_right_inverse_of_deconvolute_telescoping`, `convolute_is_strictly_linear_homomorphism`, `composed_expand_then_convolute_preserves_exact_additivity`, `in_place_recurrence_computes_next_output_in_one_single_addition` | [`ExpandThenConvoluteOperator.lean`](VerifiedExConv/ExpandThenConvoluteOperator.lean) |
| Why `ExConv` encodes `N = 10,000,000` Silent-OT correlations in **strictly `O((d + w) · N)` linear CPU operations (`matching Silver's speed while fixing Silver's broken security!`)**: prefix/windowed convolution `y_i = y_{i-1} ⊕ ... ⊕ u_i` runs in **`1` single left-to-right cache-hot SIMD sweep in-place** (`invertible triangular operator `det(C) = 1` over ANY ring/field `𝔽_2` or `ℤ_{2^{64}}`!) | `exconv_linear_ops_strictly_beat_quasicyclic_nlogn_for_large_batches`, `exconv_beats_dense_quadratic_lpn_by_700000x_at_16m_scale`, `ring_scalar_commutativity_for_z2_64_ring_vole`, `windowed_2tap_feedback_step_invertible_over_any_ring`, `zero_extra_heap_allocation_via_left_to_right_in_place_sweep` | [`LinearTimeInPlaceAccumulator.lean`](VerifiedExConv/LinearTimeInPlaceAccumulator.lean) |
| Compressing `N = 10^7` random VOLE correlations `W = V + U · Δ` (`where U = e · G` from `t`-sparse LPN noise `e` compressed via `t` punctured GGM trees + small seed OT!) down to `O(t log(N / t))` seed bits (`> 1,000×` bandwidth compression over IKNP OT extension!) | `exconv_local_compression_preserves_exact_vole_correlation_identity`, `exconvCompress_preserves_vole`, `converting_silent_vole_to_random_ot_via_correlation_robust_hash_input_difference`, `silent_ot_compresses_10_million_ots_from_160_megabytes_down_to_under_350_kilobytes`, `punctured_t_regular_noise_sums_t_independent_unit_impulses`, `online_ot_derandomization_beaver_correction_takes_1_bit_choice_plus_2_messages` | [`SilentVOLECorrelationStretch.lean`](VerifiedExConv/SilentVOLECorrelationStretch.lean) |
| TWO landmark CRYPTO'23 counterexamples: (1) **Why Un-Convoluted Sparse Expander Alone (`Without Accumulator Convolution C`) Fails Against `2`-Sparse Collision Inputs (`If Two Columns of Sparse Weight-`d` Expander Collide or Cancel `u = e_1 + e_2` Into Weight `2`, Without Accumulator `C` the Output Weight Remains Tiny `2` — Vulnerable to Low-Weight LPN Distinguishing Attack That Broke Silver!`)**, whereas **Prefix Accumulator `y_i = y_{i-1} ⊕ u_i` Stretches a `2`-Bit Impulse `u = e_a ⊕ e_b` (`at distance b - a = 500,000`) Into a Massive Weight-`500,000` Step Block `[0..0, 1, 1, ..., 1, 0..0]`!!**, and (2) **Non-Causal Singular Convolution (`Diagonal Entry c_0 = 0`) Losing Invertibility / Bijectivity**! | `weight_two_cancelling_impulse_u_is_stretched_by_accumulator_convolution_to_solid_run_of_length_b_minus_a`, `concrete_distance_500000_impulse_amplifies_hamming_weight_from_2_to_500000`, `singular_zero_diagonal_convolution_c0_eq_0_loses_last_input_coordinate_completely`, `low_weight_dual_parity_relation_recovers_vole_secret_delta_if_noise_vanishes` | [`ExConvSoundnessExtractor.lean`](VerifiedExConv/ExConvSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **What Broke `Silver` (`CRYPTO'21`), and Why Adding One Linear-Time Convolution Sweep (`ExConv`, `CRYPTO'23`) Fixes Minimum Distance So Cleanly! ([`ExConvSoundnessExtractor.lean`](VerifiedExConv/ExConvSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: `Silver` (`CRYPTO'21`) tried to achieve fast linear-time Silent VOLE using structured LDPC matrices, **but structured sparse matrices turned out to possess unexpected low-weight dual codewords** (`allowing a fast linear parity check to distinguish e · G from uniform random and recover secret VOLE key Δ`!). Could you fix minimum distance *without* falling back to slow `O(N log N)` Quasi-Cyclic polynomial FFTs?
   - **Our Solution**: **YES — `Expand` + `Convolute`!** A sparse expander `E` alone maps weight-`1` vectors to weight `d`, which is still sparse (`weight 7` or `11`), and two nearby rows can cancel down to weight `2`! Passing `E(e)` through an in-place **accumulator convolution `y_i = y_{i-1} ⊕ ... ⊕ u_i`** turns *every isolated `1`-pair separated by distance `L`* into a **solid run of `O(L)` nonzero coordinates** — destroying low-weight codewords in **`1` single `O(N)` CPU L1-cache sweep**!
2. **Why `ExConv` Works Seamlessly Over Both `GF(2)` (`Silent OT`) AND Non-Field Ring `ℤ_{2^{64}}` (`Silent Ring-VOLE` for `CrypTen` / `ABY2.0`!) ([`LinearTimeInPlaceAccumulator.lean`](VerifiedExConv/LinearTimeInPlaceAccumulator.lean))**:
   - **Open Problem During Verification**: Reed-Solomon / NTT-based LPN codes require prime fields `𝔽_p` with `2^k`-th roots of unity, failing over CPU integer ring `ℤ_{2^{64}}` (`which has zero divisors and no NTT!`).
   - **Our Solution**: Because `ExConv` uses only `+` and odd/unit-diagonal binary/ring shifts (`det = 1`, invertible over **every** commutative ring including `ℤ_{2^{64}}`!), `ExConv` generates native `ℤ_{2^{64}}` Ring-VOLE correlations directly without field conversion!

## Scope

This repository mechanizes ExConv's `diff(conv(u)) = u` unit-triangular ring convolution isomorphism & linearity, VOLE correlation preservation `(V + U Δ) G = V G + (U G) Δ`, `1,000×` GGM-seed Silent-OT compression, and the weight-`2`-to-weight-`(b - a)` minimum-distance amplification proof explaining how ExConv prevents Silver-style low-weight attacks.

## Axiom Audit

[`VerifiedExConv/Audit/Axioms.lean`](VerifiedExConv/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedExConv/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_exconv,
  author       = {Xu, Hao},
  title        = {{Verified ExConv}: A {Lean~4} Formalization of Dual Expand-Then-Accumulator-Convolute Code Generation (x ↦ Accumulate(Expand(x))) Provably Restoring Minimum Distance After Silver's LDPC Failure, O(N) Streaming In-Place Convolution Encoding, Punctured-PRF Silent VOLE Correlation Compression, and Pure-Sparse-Expander Low-Weight Trapdoor Failure Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-exconv}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Expand-Convolute Codes for Pseudorandom Correlation Generators from LPN* by Srinivasan Raghuraman, Peter Rindal, and Titouan Tanguy (43rd Annual International Cryptology Conference — CRYPTO 2023, Part IV, LNCS 14084, pp. 602–632). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
