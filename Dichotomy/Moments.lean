module

public import Dichotomy.Averages

/-! Rotating the coefficients of a positive trigonometric sum cannot
increase its exponential integral. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma int_exp_series {f : T → ℝ} (hf : Continuous f) :
    HasSum (fun k : ℕ => (∫ x, f x ^ k ∂H) / k.factorial) (∫ x, exp (f x) ∂H) := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  let g (k : ℕ) (x : T) := f x ^ k / (k.factorial:ℝ)
  have he (x : T) : ∑' k, g k x = exp (f x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f x)).tsum_eq
  have hc (k : ℕ) : Continuous (g k) := by unfold g; fun_prop
  have hg : Summable (fun k => ∫ x, ‖g k x‖ ∂H) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (NormedSpace.expSeries_div_hasSum_exp ‖f y‖).summable
    intro k
    apply avg_le_of_le (hc k).norm
    intro x
    simp only [g,norm_div,norm_pow,Real.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hy (Set.mem_univ _)) _)
      (Nat.cast_nonneg _)
  have hh := hasSum_integral_of_summable_integral_norm (fun k => int_cont (hc k)) hg
  simp_rw [he] at hh
  simpa only [g,integral_div] using hh

def angular (P : Finset ℤ) (w : ℤ → ℝ) (r y : T) :=
  ∑ n ∈ P, w n * (χ n y * χ 1 r).re

@[fun_prop] lemma cont_angular (P : Finset ℤ) (w : ℤ → ℝ) (r : T) :
    Continuous (angular P w r) := continuous_finsetSum _ fun _ _ => by fun_prop

def powerInt (P : Finset ℤ) (w : ℤ → ℝ) (r : T) (k : ℕ) (i : ℤ) :=
  ∫ y, χ i y * (angular P w r y : ℂ)^k ∂H

lemma powerInt_succ (P : Finset ℤ) (w : ℤ → ℝ) (r : T) (k : ℕ) (i : ℤ) :
    powerInt P w r (k+1) i = ∑ n ∈ P, (w n / 2 : ℂ) *
      (χ 1 r * powerInt P w r k (i+n) + conj (χ 1 r) * powerInt P w r k (i-n)) := by
  let g (j : ℤ) (y : T) := χ j y * (angular P w r y : ℂ)^k
  have he (y : T) : χ i y * (angular P w r y : ℂ)^(k+1) =
      ∑ n ∈ P, (w n / 2 : ℂ) * (χ 1 r * g (i+n) y + conj (χ 1 r) * g (i-n) y) := by
    rw [pow_succ,← mul_assoc]
    change g i y * ((∑ n ∈ P, w n * (χ n y * χ 1 r).re : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul,Complex.re_eq_add_conj,map_mul]
    unfold g
    rw [χ_add,χ_sub]
    ring
  have hc (j : ℤ) : Continuous (g j) := by unfold g; fun_prop
  unfold powerInt
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
  apply sum_congr rfl
  intro n _
  rw [integral_const_mul,integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_const_mul,integral_const_mul]

lemma powerInt_le {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n)
    (r : T) (k : ℕ) (i : ℤ) :
    ‖powerInt P w r k i‖ ≤ (powerInt P w 0 k i).re := by
  induction k generalizing i with
  | zero =>
    simp [powerInt,int_char]
    split <;> simp
  | succ k ih =>
    rw [powerInt_succ,powerInt_succ,Complex.re_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul, norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n hn),
      Complex.norm_ofNat,χ_at_zero,map_one,one_mul,one_mul,Complex.mul_re]
    norm_num
    apply mul_le_mul_of_nonneg_left _ (by have := hw n hn; positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_χ,one_mul,one_mul]
    exact add_le_add (ih _) (ih _)

lemma angular_int_le {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) (r : T) :
    (∫ y, exp (angular P w r y) ∂H) ≤ ∫ y, exp (angular P w 0 y) ∂H := by
  refine hasSum_le ?_ (int_exp_series (cont_angular P w r)) (int_exp_series (cont_angular P w 0))
  intro k
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := powerInt_le hw r k 0
  simp only [powerInt,χ_zero,one_mul,← Complex.ofReal_pow,integral_complex_ofReal,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

def field (P : Finset ℤ) (w : ℤ → ℝ) (y : T) := ∑ n ∈ P, w n * cosi n y
@[fun_prop] lemma cont_field (P : Finset ℤ) (w : ℤ → ℝ) :
    Continuous (field P w) := continuous_finsetSum _ fun _ _ => by fun_prop

def part (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :=
  ∫ y, exp (t * field P w y) ∂H

lemma part_pos (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) : 0 < part P w t :=
  int_positive (by fun_prop) (fun _ => exp_pos _)

lemma angular_part {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) (r : T)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, exp (t * angular P w r y) ∂H) ≤ part P w t := by
  simpa only [part,angular,field,cosi,χ_at_zero,mul_one,Finset.mul_sum,mul_assoc]
    using angular_int_le (P := P) (w := fun n => t * w n)
      (fun n hn => mul_nonneg ht (hw n hn)) r

end Green411
