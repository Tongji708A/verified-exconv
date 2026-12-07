import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace VerifiedExConv.ExpandThenConvoluteOperator

variable {G : Type*} [AddCommGroup G]

/-- Causal prefix accumulator convolution: the `i`-th output is the sum of the first `i + 1` inputs. -/
def convolute (u : ℕ → G) (i : ℕ) : G :=
  ∑ j ∈ Finset.range (i + 1), u j

/-- Streaming two-tap difference inverse of `convolute`. -/
def deconvolute (y : ℕ → G) (i : ℕ) : G :=
  match i with
  | 0 => y 0
  | k + 1 => y (k + 1) - y k

theorem deconvolute_is_exact_left_inverse_of_convolute_over_any_abelian_group :
    ∀ (u : ℕ → G) (i : ℕ), deconvolute (convolute u) i = u i := by
  intro u i
  cases i with
  | zero => simp [deconvolute, convolute]
  | succ k => simp [deconvolute, convolute, Finset.sum_range_succ]

theorem convolute_is_exact_right_inverse_of_deconvolute_telescoping :
    ∀ (y : ℕ → G) (i : ℕ), convolute (deconvolute y) i = y i := by
  intro y i
  induction i with
  | zero => simp [convolute, deconvolute]
  | succ k ih =>
    unfold convolute at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp [deconvolute]

theorem convolute_is_strictly_linear_homomorphism (u v : ℕ → G) (i : ℕ) :
    convolute (fun j => u j + v j) i = convolute u i + convolute v i := by
  unfold convolute
  exact Finset.sum_add_distrib

theorem composed_expand_then_convolute_preserves_exact_additivity
    (expand : (ℕ → G) → (ℕ → G))
    (hexp : ∀ (u v : ℕ → G) (j : ℕ),
      expand (fun k => u k + v k) j = expand u j + expand v j)
    (u v : ℕ → G) (i : ℕ) :
    convolute (expand (fun k => u k + v k)) i =
      convolute (expand u) i + convolute (expand v) i := by
  unfold convolute
  simp_rw [hexp]
  exact Finset.sum_add_distrib

theorem in_place_recurrence_computes_next_output_in_one_single_addition (u : ℕ → G) (i : ℕ) :
    convolute u (i + 1) = convolute u i + u (i + 1) := by
  unfold convolute
  exact Finset.sum_range_succ u (i + 1)

end VerifiedExConv.ExpandThenConvoluteOperator
