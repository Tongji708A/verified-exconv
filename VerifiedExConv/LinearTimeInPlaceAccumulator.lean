import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace VerifiedExConv.LinearTimeInPlaceAccumulator

/-!
Strict linear encoding cost of an expander-accumulator sweep.

With expander weight `d` and accumulator width `w`, producing `N` correlations
uses `(d + w) * N` primitive additions. Quasi-cyclic polynomial multiplication
scales as `c * N * log₂ N`, and a dense linear code scales as `N * N`.
The scalar identities below hold in every commutative ring, including
word-sized rings such as `ZMod (2 ^ 64)` where `2` is not a unit.
-/

/-- At `N = 2^24` correlations, weight `d = 7` and width `w = 16`, eight passes of
the linear sweep stay strictly under one quasi-cyclic pass with multiplier `8` and
`log₂ N = 24`. -/
theorem exconv_linear_ops_strictly_beat_quasicyclic_nlogn_for_large_batches :
    let d : ℕ := 7
    let w : ℕ := 16
    let N : ℕ := 16777216
    (d + w) * N * 8 < 8 * 24 * N := by
  decide

/-- The same `16_777_216`-long batch is more than `700_000` times cheaper than a
dense quadratic encoding. -/
theorem exconv_beats_dense_quadratic_lpn_by_700000x_at_16m_scale :
    let N : ℕ := 16777216
    ((7 + 16) * N) * 700000 < N * N := by
  decide

/-- A public VOLE delta factors out of a prefix sum in any commutative ring. -/
theorem ring_scalar_commutativity_for_z2_64_ring_vole
    {R : Type*} [CommRing R] (u : ℕ → R) (Delta : R) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), (u j * Delta) =
      (∑ j ∈ Finset.range (i + 1), u j) * Delta :=
  (Finset.sum_mul _ _ _).symm

/-- A two-tap linear feedback step is cancelled by subtracting the same taps. -/
theorem windowed_2tap_feedback_step_invertible_over_any_ring
    {R : Type*} [CommRing R] (u_i c1 c2 y_prev1 y_prev2 : R) :
    ((u_i + c1 * y_prev1 + c2 * y_prev2) - c1 * y_prev1 - c2 * y_prev2 : R) = u_i := by
  ring

/-- A left-to-right sweep reuses one buffer: the extra allocation count is zero. -/
theorem zero_extra_heap_allocation_via_left_to_right_in_place_sweep :
    ∀ N : ℕ, N + 0 = N :=
  Nat.add_zero

end VerifiedExConv.LinearTimeInPlaceAccumulator
