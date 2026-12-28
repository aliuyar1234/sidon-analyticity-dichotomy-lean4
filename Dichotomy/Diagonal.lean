module

public import Dichotomy.Gram

/-! The diagonal estimate uses only distinctness within a row. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma coeff_diag {A : Finset ℤ} {z : ℤ → ℂ} {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) :
    ‖z a‖ * ‖z b‖ ≤ ∑ j ∈ A, ‖z j‖^2 := by
  have hh (i : ℤ) (hi : i ∈ A) : ‖z i‖^2 ≤ ∑ j ∈ A, ‖z j‖^2 :=
    single_le_sum (f := fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) hi
  nlinarith only [hh a ha,hh b hb,sq_nonneg (‖z a‖ - ‖z b‖)]

lemma unitRow_mul (J : Finset ℤ) (x : T) : (J.card:ℂ) * unitRow J x = raw J x := by
  rcases Nat.eq_zero_or_pos J.card with h|h
  · rw [card_eq_zero.mp h]
    simp [raw]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h.ne')

lemma gram_unit (J : Finset ℤ) (d : ℤ → T) (a b : ℤ) :
    ‖gram J (fun j i => χ i (d j)) a b‖ = J.card * ‖unitRow J (d a - d b)‖ := by
  rw [← Complex.norm_natCast,← norm_mul,unitRow_mul]
  simp only [gram,raw,χ_minus]

theorem diagonal {J : Finset ℤ} (hj : 0 < J.card) (A : Finset ℤ) (d : ℤ → T) (y : T) :
    (∑ a ∈ A, ‖unitRow J (y+d a)‖^2) ≤ 1 + offSum A (fun a b => ‖unitRow J (d a-d b)‖) := by
  let z (a : ℤ) := conj (unitRow J (y+d a))
  let v (a i : ℤ) := χ i (d a)
  let u (i : ℤ) := χ i y
  let S := ∑ a ∈ A, ‖unitRow J (y+d a)‖^2
  let B := offSum A (fun a b => ‖unitRow J (d a-d b)‖)
  have hc : ∑ a ∈ A, ‖z a‖^2 = S := by simp [S,z]
  have hi (a : ℤ) : (∑ i ∈ J, u i * v a i) = (J.card:ℂ) * unitRow J (y+d a) := by
    simp only [u,v,unitRow_mul,raw,χ_plus]
  have hl : ‖∑ a ∈ A, z a * (∑ i ∈ J, u i * v a i)‖ = J.card * S := by
    have he (a : ℤ) : z a * (∑ i ∈ J, u i * v a i) =
        (J.card:ℂ) * ((‖unitRow J (y+d a)‖^2:ℝ):ℂ) := by
      rw [hi]
      unfold z
      rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [he,← Finset.mul_sum,← Complex.ofReal_sum,norm_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  have he : (∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ J, ‖v a i‖^2) = S * J.card := by
    simp only [v,norm_χ,one_pow,sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul,hc]
  have hb : offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram J v a b‖) ≤ S * J.card * B := by
    unfold B
    rw [← off_mul]
    apply off_mono
    intro a ha b hb
    unfold v
    rw [gram_unit,← mul_assoc]
    have h := coeff_diag (z := z) ha (mem_erase.mp hb).2
    rw [hc] at h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (norm_nonneg _)
  have h := gram_bound J A v z u (fun _ _ => norm_χ _ _)
  rw [hl,he] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by positivity))
  change S ≤ 1+B
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with hz|hz
  · have hb' : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have hJ : (0:ℝ) < J.card := by exact_mod_cast hj
    apply le_of_mul_le_mul_left _ (show 0 < (J.card:ℝ)^2 * S by positivity)
    linarith only [hh]

end Green411
