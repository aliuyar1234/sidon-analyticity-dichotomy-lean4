module

public import Dichotomy.OffDiagonal

/-! A two-sided use of the finite Gram matrix identity. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def offSum (A : Finset ℤ) (f : ℤ → ℤ → ℝ) :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, f a b

lemma off_mono {A : Finset ℤ} {f g : ℤ → ℤ → ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A.erase a, f a b ≤ g a b) : offSum A f ≤ offSum A g :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => h a ha b hb

lemma off_mul (A : Finset ℤ) (f : ℤ → ℤ → ℝ) (r : ℝ) :
    offSum A (fun i j => r * f i j) = r * offSum A f := by
  simp only [offSum,Finset.mul_sum]

lemma off_add (A : Finset ℤ) (f g : ℤ → ℤ → ℝ) :
    offSum A (fun i j => f i j + g i j) = offSum A f + offSum A g := by
  simp only [offSum,sum_add_distrib]

lemma off_comm (A J : Finset ℤ) (f : ℤ → ℤ → ℤ → ℝ) :
    (∑ i ∈ J, offSum A (f i)) = offSum A (fun a b => ∑ i ∈ J, f i a b) := by
  unfold offSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma double_diag (A : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, f i j) = (∑ i ∈ A, f i i) + offSum A f := by
  unfold offSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => (add_sum_erase _ (f i) hi).symm

def gram (J : Finset ℤ) (v : ℤ → ℤ → ℂ) (a b : ℤ) :=
  ∑ i ∈ J, v a i * conj (v b i)

lemma gram_diag (J : Finset ℤ) (v : ℤ → ℤ → ℂ) (a : ℤ) :
    ‖gram J v a a‖ = ∑ i ∈ J, ‖v a i‖ ^ 2 := by
  simp only [gram,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

lemma gram_expansion (J A : Finset ℤ) (v : ℤ → ℤ → ℂ) (z : ℤ → ℂ) :
    ((∑ i ∈ J, ‖∑ a ∈ A, z a * v a i‖ ^ 2 : ℝ) : ℂ) =
    ∑ a ∈ A, ∑ b ∈ A, z a * conj (z b) * gram J v a b := by
  rw [Complex.ofReal_sum]
  have he (i : ℤ) :
      ((‖∑ a ∈ A, z a * v a i‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, z a * conj (z b) * (v a i * conj (v b i)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [map_mul]
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [gram,Finset.mul_sum]

theorem gram_bound (J A : Finset ℤ) (v : ℤ → ℤ → ℂ) (z u : ℤ → ℂ)
    (hu : ∀ i ∈ J, ‖u i‖ = 1) :
    ‖∑ a ∈ A, z a * (∑ i ∈ J, u i * v a i)‖^2 ≤
      J.card * ((∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ J, ‖v a i‖^2) +
         offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram J v a b‖)) := by
  have he : (∑ a ∈ A, z a * ∑ i ∈ J, u i * v a i) =
      ∑ i ∈ J, u i * ∑ a ∈ A, z a * v a i := by
    simp only [Finset.mul_sum,mul_left_comm (z _) (u _)]
    exact sum_comm
  rw [he]
  have hnorm : ‖∑ i ∈ J, u i * ∑ a ∈ A, z a * v a i‖ ≤
      ∑ i ∈ J, ‖∑ a ∈ A, z a * v a i‖ := by
    apply (norm_sum_le _ _).trans_eq
    exact sum_congr rfl fun i hi => by rw [norm_mul,hu i hi,one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ((cauchy_count _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := congrArg Complex.re (gram_expansion J A v z)
  simp only [Complex.ofReal_re,Complex.re_sum] at hh
  rw [hh]
  refine le_trans (b := ∑ a ∈ A, ∑ b ∈ A, ‖z a‖ * ‖z b‖ * ‖gram J v a b‖) ?_ ?_
  · apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])
  · rw [double_diag]
    simp only [gram_diag,← sq]
    exact le_rfl

end Green411
