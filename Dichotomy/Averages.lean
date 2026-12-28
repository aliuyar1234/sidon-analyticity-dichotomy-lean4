module

public import Dichotomy.Cutoff

/-! Compact parameter integrals and continuous probability densities. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

section Compact
variable {X Y V : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    {μ : Measure Y} [IsFiniteMeasure μ]

lemma cont_avg {f : X → Y → V} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

variable [IsProbabilityMeasure μ]

lemma int_positive {f : Y → ℝ} (hf : Continuous f) (hp : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂μ := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hh := integral_mono (μ := μ) (integrable_const (f y)) (int_cont hf)
    (fun z => hy (Set.mem_univ z))
  exact lt_of_lt_of_le (hp y) (by simpa using hh)

lemma avg_le_of_le {f : Y → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ y, f y ≤ c) :
    (∫ y, f y ∂μ) ≤ c := by
  simpa using integral_mono (μ := μ) (int_cont hf) (integrable_const c) h

lemma exists_le_avg [Nonempty Y] {f : Y → ℝ} (hf : Continuous f) :
    ∃ y, f y ≤ ∫ z, f z ∂μ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  use y
  simpa using integral_mono (μ := μ) (integrable_const (f y)) (int_cont hf)
    (fun z => hy (Set.mem_univ z))

lemma avg_log_le {f : Y → ℝ} (hf : Continuous f) (hp : ∀ y, 0 < f y) {a : ℝ}
    (h : (∫ y, f y ∂μ) ≤ a) : (∫ y, log (f y) ∂μ) ≤ log a := by
  have ha := (int_positive hf hp).trans_le h
  have he (y : Y) : log (f y) ≤ f y / a - 1 + log a := by
    have hh := log_le_sub_one_of_pos (div_pos (hp y) ha)
    rw [log_div (hp y).ne' ha.ne'] at hh
    linarith
  have ih := integral_mono (μ := μ) (int_cont (hf.log (fun y => (hp y).ne')))
    (int_cont (show Continuous (fun y => f y / a - 1 + log a) by fun_prop)) he
  rw [integral_add (int_cont (by fun_prop)) (integrable_const _),
    integral_sub (int_cont (by fun_prop)) (integrable_const _), integral_div] at ih
  simp only [integral_const,probReal_univ,one_smul] at ih
  linarith only [ih,(div_le_one ha).mpr h]

lemma exp_tangent (a b : ℝ) : exp a * (b-a+1) ≤ exp b := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le).trans_eq ?_
  rw [← exp_add, add_sub_cancel]

omit [IsProbabilityMeasure μ] in
lemma exp_avg_le {f h : Y → ℝ} (hf : Continuous f) (hc : Continuous h) (hn : ∀ y, 0 ≤ h y)
    (hm : (∫ y, h y ∂μ) = 1) {B : ℝ} (hb : ∀ y, h y ≤ B) :
    exp (∫ y, h y * f y ∂μ) ≤ B * (∫ y, exp (f y) ∂μ) := by
  let c := ∫ y, h y * f y ∂μ
  have he (y : Y) : exp c * (h y * f y + h y * (1-c)) ≤ B * exp (f y) := by
    calc
      _ = h y * (exp c * (f y - c + 1)) := by ring
      _ ≤ h y * exp (f y) := mul_le_mul_of_nonneg_left (exp_tangent _ _) (hn _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le
  have ih := integral_mono (μ := μ)
    (int_cont (show Continuous (fun y => exp c * (h y * f y + h y * (1-c))) by fun_prop))
    (int_cont (show Continuous (fun y => B * exp (f y)) by fun_prop)) he
  rw [integral_const_mul, integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_mul_const,hm,integral_const_mul] at ih
  change exp c * (c + 1 * (1-c)) ≤ _ at ih
  simpa only [one_mul, add_sub_cancel, mul_one] using ih
end Compact

def cosi (n : ℤ) (x : T) := (χ n x).re
def sini (n : ℤ) (x : T) := (χ n x).im
@[fun_prop] lemma cont_cosi (n : ℤ) : Continuous (cosi n) := (cont_χ _).re
@[fun_prop] lemma cont_sini (n : ℤ) : Continuous (sini n) := (cont_χ _).im

lemma cosi_bound (n : ℤ) (x : T) : |cosi n x| ≤ 1 := re_χ_le n x
lemma cosi_le (n : ℤ) (x : T) : cosi n x ≤ 1 := (abs_le.mp (cosi_bound n x)).2
lemma neg_le_cosi (n : ℤ) (x : T) : -1 ≤ cosi n x := (abs_le.mp (cosi_bound n x)).1
lemma cosi_sub (n : ℤ) (u v : T) :
    cosi n (u-v) = cosi n u * cosi n v + sini n u * sini n v := by
  simp [cosi,sini,χ_minus,Complex.mul_re]
lemma cosi_add (n : ℤ) (u v : T) :
    cosi n (u+v) = cosi n u * cosi n v - sini n u * sini n v := by
  simp [cosi,sini,χ_plus,Complex.mul_re]
lemma cosi_prod (n m : ℤ) (x : T) :
    cosi n x * cosi m x = (cosi (n+m) x + cosi (n-m) x) / 2 := by
  simp [cosi,χ_add,χ_sub,Complex.mul_re]

lemma int_re {f : T → ℂ} (hf : Continuous f) :
    (∫ x, (f x).re ∂H) = (∫ x, f x ∂H).re := integral_re (int_cont hf)

lemma int_cosi {n : ℤ} (hn : n ≠ 0) : (∫ x, cosi n x ∂H) = 0 := by
  unfold cosi
  rw [int_re (cont_χ _), int_char, ite_eq_right hn, Complex.zero_re]

def moment (w : T → ℝ) (n : ℤ) := ∫ x, w x * cosi n x ∂H

structure Law where
  f : T → ℝ
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  mass : (∫ x, f x ∂H) = 1

attribute [fun_prop] Law.cont

def Law.cf (μ : Law) (n : ℤ) := ∫ x, (μ.f x : ℂ) * χ n x ∂H

lemma Law.cf_re (μ : Law) (n : ℤ) : (μ.cf n).re = moment μ.f n := by
  rw [Law.cf, ← int_re (by fun_prop)]
  simp [moment,cosi]

lemma Law.moment_le (μ : Law) (n : ℤ) : moment μ.f n ≤ 1 := by
  unfold moment
  refine le_trans ?_ μ.mass.le
  exact integral_mono (int_cont (by fun_prop)) (int_cont μ.cont)
    (fun x => mul_le_of_le_one_right (μ.nn _) (cosi_le n x))

def Law.ent (μ : Law) := ∫ x, μ.f x * log (μ.f x) ∂H

lemma Law.relative (μ : Law) (hμ : ∀ x, 0 < μ.f x) {w : T → ℝ} (hw : Continuous w)
    (hp : ∀ x, 0 < w x) :
    (∫ x, μ.f x * log (w x) ∂H) - log (∫ x, w x ∂H) ≤ μ.ent := by
  let Z := ∫ x, w x ∂H
  have hz : 0 < Z := int_positive hw hp
  have hc : Continuous (fun x => log (μ.f x)) := μ.cont.log (fun x => (hμ x).ne')
  have hc' : Continuous (fun x => log (w x)) := hw.log (fun x => (hp x).ne')
  have hh (x : T) :
      μ.f x * log (w x) - μ.f x * log Z - μ.f x * log (μ.f x) ≤ w x / Z - μ.f x := by
    have h := log_le_sub_one_of_pos (div_pos (div_pos (hp x) hz) (hμ x))
    rw [log_div (div_pos (hp x) hz).ne' (hμ x).ne', log_div (hp x).ne' hz.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (μ.nn x)
    rw [mul_sub (μ.f x) (w x / Z / μ.f x), mul_div_cancel₀ _ (hμ x).ne', mul_one] at h'
    linarith
  have hi := integral_mono (μ := H)
    (int_cont (show Continuous (fun x =>
      μ.f x * log (w x) - μ.f x * log Z - μ.f x * log (μ.f x)) from
      ((μ.cont.mul hc').sub (μ.cont.mul continuous_const)).sub (μ.cont.mul hc)))
    (int_cont (show Continuous (fun x => w x / Z - μ.f x) by fun_prop)) hh
  have ic : Integrable (fun x => μ.f x * log (μ.f x)) H := int_cont (μ.cont.mul hc)
  have ic' : Integrable (fun x => μ.f x * log (w x)) H := int_cont (μ.cont.mul hc')
  have ic'' : Integrable (fun x => μ.f x * log (w x) - μ.f x * log Z) H :=
    ic'.sub ((int_cont μ.cont).mul_const _)
  rw [integral_sub ic'' ic,
    integral_sub ic' (int_cont (by fun_prop)),integral_mul_const,
    integral_sub (int_cont (by fun_prop)) (int_cont μ.cont),integral_div,
    μ.mass,one_mul,show (∫ x, w x ∂H) = Z from rfl,div_self hz.ne'] at hi
  exact sub_nonpos.mp (hi.trans (sub_self (1:ℝ)).le)

lemma Law.ent_nonneg (μ : Law) (hμ : ∀ x, 0 < μ.f x) : 0 ≤ μ.ent := by
  simpa using μ.relative hμ (w := fun _ => 1) continuous_const (fun _ => one_pos)

end Green411
