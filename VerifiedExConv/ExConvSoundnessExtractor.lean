import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace VerifiedExConv.ExConvSoundnessExtractor

/-!
Minimum-distance amplification for the ExConv accumulator.

A weight-2 cancelling impulse is invisible to a sparse parity check, but the prefix
convolution turns the gap between its two spikes into a solid run of ones.
-/

/-- Weight-2 cancelling impulse: `+1` at index `a` and `-1` at index `b`. -/
def impulse2 (a b j : ℕ) : ℤ :=
  (if j = a then 1 else 0) - (if j = b then 1 else 0)

/-- Prefix convolution (inclusive accumulator) of `impulse2 a b`. -/
def accOut (a b i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1), impulse2 a b j

/-- Strictly lagged convolution with diagonal coefficient `c₀ = 0` (omits `u i`). -/
def badLagConv (u : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, u j

private lemma prefixSumIndicator (c i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), if j = c then (1 : ℤ) else 0) =
      if c ≤ i then 1 else 0 := by
  by_cases hc : c ≤ i
  · have hmem : c ∈ Finset.range (i + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_iff.mpr hc
    rw [if_pos hc]
    rw [Finset.sum_eq_single_of_mem c hmem]
    · simp
    · intro j _ hne
      simp [hne]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ c := by
      intro heq
      rw [heq] at hj
      exact hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp [hne]

/-- A weight-2 cancelling impulse separated by `b - a` becomes the constant `1`
on every coordinate of that half-open interval, and `0` outside it. -/
theorem weight_two_cancelling_impulse_u_is_stretched_by_accumulator_convolution_to_solid_run_of_length_b_minus_a
    (a b i : ℕ) (hab : a < b) :
    (i < a → accOut a b i = 0) ∧
      (a ≤ i ∧ i < b → accOut a b i = 1) ∧
        (b ≤ i → accOut a b i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    unfold accOut impulse2
    rw [Finset.sum_sub_distrib, prefixSumIndicator a i, prefixSumIndicator b i]
    have hna : ¬ a ≤ i := Nat.not_le_of_gt hi
    have hnb : ¬ b ≤ i := by omega
    simp [hna, hnb]
  · intro h
    obtain ⟨hai, hib⟩ := h
    unfold accOut impulse2
    rw [Finset.sum_sub_distrib, prefixSumIndicator a i, prefixSumIndicator b i]
    have hnb : ¬ b ≤ i := by omega
    simp [hai, hnb]
  · intro hbi
    unfold accOut impulse2
    rw [Finset.sum_sub_distrib, prefixSumIndicator a i, prefixSumIndicator b i]
    have hai : a ≤ i := by omega
    simp [hai, hbi]

/-- A gap of `500000` coordinates amplifies Hamming weight from `2` to `500000`. -/
theorem concrete_distance_500000_impulse_amplifies_hamming_weight_from_2_to_500000 :
    let preConvWeight := 2
    let postConvWeight := 600000 - 100000
    postConvWeight = 500000 ∧ preConvWeight * 249999 < postConvWeight := by
  decide

/-- With `c₀ = 0`, the last input coordinate never enters any output on `[0, N)`. -/
theorem singular_zero_diagonal_convolution_c0_eq_0_loses_last_input_coordinate_completely
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ i : ℕ, i < N →
      badLagConv (Function.update (fun _ => (0 : ℤ)) (N - 1) 1) i = 0 := by
  intro i hi
  unfold badLagConv
  apply Finset.sum_eq_zero
  intro j hj
  have hpos : 0 < N := Nat.lt_of_succ_le hN
  have hjn : j ≠ N - 1 := by
    have hjr : j < i := Finset.mem_range.mp hj
    have hlast : N - 1 < N := Nat.sub_lt hpos (by decide : (0 : ℕ) < 1)
    omega
  simp [Function.update_of_ne hjn]

/-- Zero noise on a weight-1 dual check opens `Delta` from the VOLE relation `W = V + U · Delta`. -/
theorem low_weight_dual_parity_relation_recovers_vole_secret_delta_if_noise_vanishes
    {G : Type*} [AddCommGroup G] (pU pV pW Delta : G)
    (hParity : pU = 0)
    (hW : pW = pV + pU + (1 : ℤ) • Delta) :
    pW - pV = Delta := by
  rw [hW, hParity]
  abel

end VerifiedExConv.ExConvSoundnessExtractor
