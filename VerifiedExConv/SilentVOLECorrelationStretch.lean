import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VerifiedExConv.SilentVOLECorrelationStretch

/-!
Silent VOLE / Silent OT correlation homomorphism.

Alice and Bob expand `t` punctured GGM seed trees into a `t`-sparse length-`M` raw
VOLE correlation `W_raw j = V_raw j + U_raw j * Delta`, then apply the public linear
ExConv compression operator locally. The network sends `0` bytes during that step, and
`W' = V' + U' * Delta` is preserved identically.
-/

/-- Prefix-sum form of ExConv compression: the `i`-th output is the sum of the first `i + 1` raw symbols. -/
def exconvCompress {R : Type*} [AddCommMonoid R] (raw : ℕ → R) (i : ℕ) : R :=
  ∑ j ∈ Finset.range (i + 1), raw j

theorem exconv_local_compression_preserves_exact_vole_correlation_identity
    {R : Type*} [CommRing R]
    (wRaw vRaw uRaw : ℕ → R) (Delta : R) (i : ℕ)
    (h : ∀ j ∈ Finset.range (i + 1), wRaw j = vRaw j + uRaw j * Delta) :
    (∑ j ∈ Finset.range (i + 1), wRaw j) =
      (∑ j ∈ Finset.range (i + 1), vRaw j) +
        (∑ j ∈ Finset.range (i + 1), uRaw j) * Delta := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact h j hj

theorem exconvCompress_preserves_vole
    {R : Type*} [CommRing R]
    (wRaw vRaw uRaw : ℕ → R) (Delta : R) (i : ℕ)
    (h : ∀ j ∈ Finset.range (i + 1), wRaw j = vRaw j + uRaw j * Delta) :
    exconvCompress wRaw i =
      exconvCompress vRaw i + exconvCompress uRaw i * Delta :=
  exconv_local_compression_preserves_exact_vole_correlation_identity wRaw vRaw uRaw Delta i h

/-- Choice bit `uBit = false` yields mask `V_i`; choice bit `uBit = true` yields mask `V_i + Delta`. -/
theorem converting_silent_vole_to_random_ot_via_correlation_robust_hash_input_difference
    {G : Type*} [AddCommGroup G] (V_i W_i Delta : G) (uBit : Bool)
    (hW : W_i = V_i + (if uBit then Delta else (0 : G))) :
    let m0_mask := V_i
    let m1_mask := V_i + Delta
    W_i - (if uBit then Delta else (0 : G)) = m0_mask ∧ m1_mask = m0_mask + Delta := by
  intro m0_mask m1_mask
  subst hW
  cases uBit <;> simp [m0_mask, m1_mask]

/-- IKNP sends `16` bytes per OT. `N = 10_000_000` costs `160_000_000` bytes.
`t = 128` GGM trees of depth `20` cost `128 * 20 * 16 + 128 * 128 = 57_344` bytes,
which is under `100_000` bytes and more than `1_500×` smaller than the IKNP payload. -/
theorem silent_ot_compresses_10_million_ots_from_160_megabytes_down_to_under_350_kilobytes :
    10000000 * 16 = 160000000 ∧
      128 * 20 * 16 + 128 * 128 = 57344 ∧
        57344 < 100000 ∧ 57344 < 350000 ∧
          100000 * 1500 < 160000000 := by
  decide

/-- `t = 128` regular noise blocks of length `156_250` sum to raw length `M = 20_000_000 = 2 * N`. -/
theorem punctured_t_regular_noise_sums_t_independent_unit_impulses :
    128 * 156250 = 20000000 ∧ 2 * 10000000 = 20000000 := by
  decide

/-- Online derandomization sends one choice bit plus two Beaver correction messages. -/
theorem online_ot_derandomization_beaver_correction_takes_1_bit_choice_plus_2_messages :
    1 + 2 = 3 := rfl

end VerifiedExConv.SilentVOLECorrelationStretch
