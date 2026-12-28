module

public import Dichotomy.Continuity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Exponential Fourier decay implies real analyticity in the sine chart. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators Real
namespace Green411

def argPoint (x : ℝ) : T := ((x / (2 * π) : ℝ) : T)

lemma χ_argPoint (n : ℤ) (x : ℝ) :
    χ n (argPoint x) = Complex.exp (n * (x : ℂ) * Complex.I) := by
  unfold argPoint
  rw [χ_real, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  field_simp

lemma Im_argPoint (x : ℝ) : (χ 1 (argPoint x)).im = Real.sin x := by
  rw [χ_argPoint, Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_im]

lemma repr_argPoint (x : T) : ∃ t : ℝ, x = argPoint t := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨y*(2*π),?_⟩
    unfold argPoint
    rw [mul_div_cancel_right₀ _ (by positivity)]

lemma abs_cast_eq (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma summable_exp_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * n.natAbs)) := by
  have hh := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [← Real.exp_natCast_mul,mul_comm] using hh

theorem analytic_decay (g : C(T,ℂ)) {M η : ℝ} (hm : 0 ≤ M) (hη : 0 < η)
    (hc : ∀ n : ℤ, ‖AddCircle.fourierCoeff g n‖ ≤ M*Real.exp (-η*n.natAbs)) :
    AnalyticAt ℝ (fun x => g (argPoint x)) 0 := by
  let c := AddCircle.fourierCoeff g
  let v (n : ℤ) (w : ℂ) := c n * Complex.exp (n*w*Complex.I)
  let r := η / 2
  have hr : 0 < r := by unfold r; positivity
  have hu := (summable_exp_int hr).mul_left M
  have hbound (n : ℤ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) :
      ‖v n w‖ ≤ M * Real.exp (-r*n.natAbs) := by
    have hw' : ‖w‖ < r := by simpa [Metric.mem_ball] using hw
    have he : ((n:ℂ)*w*Complex.I).re ≤ (n.natAbs : ℝ)*r := by
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,abs_cast_eq]
      exact mul_le_mul_of_nonneg_left hw'.le (by positivity)
    unfold v
    rw [norm_mul, Complex.norm_exp]
    refine (mul_le_mul (hc n) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add, show -η * (n.natAbs : ℝ) + n.natAbs*r = -r*n.natAbs by
      unfold r; ring]
  have hd : DifferentiableOn ℂ (fun w => ∑' n : ℤ, v n w) (Metric.ball (0:ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => (show Differentiable ℂ (v i) by unfold v; fun_prop).differentiableOn)
      Metric.isOpen_ball hbound
  have ha := hd.analyticAt (Metric.ball_mem_nhds (0:ℂ) hr)
  have hc' : Summable c := (Summable.of_norm_bounded ((summable_exp_int hη).mul_left M) hc)
  have hreal : AnalyticAt ℝ (fun w : ℂ => ∑' n : ℤ, v n w) 0 :=
    ha.restrictScalars
  apply (hreal.comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)).congr
  filter_upwards with x
  have he := (AddCircle.hasSum_fourier_series_apply_of_summable (f := g) hc' (argPoint x)).tsum_eq
  change (∑' n, c n * χ n (argPoint x)) = _ at he
  simp_rw [χ_argPoint] at he
  exact he

theorem analytic_sine_chart {F : ℝ → ℂ} {a : ℝ} (ha : 0 < a) {g : C(T,ℂ)}
    (hg : ∀ t, g t = F (a * (χ 1 t).im)) {M η : ℝ} (hm : 0 ≤ M) (hη : 0 < η)
    (hc : ∀ n : ℤ, ‖AddCircle.fourierCoeff g n‖ ≤ M * Real.exp (-η * n.natAbs)) :
    AnalyticAt ℝ F 0 := by
  have h := analytic_decay g hm hη hc
  simp_rw [hg,Im_argPoint] at h
  have hp : AnalyticAt ℝ (fun t => a * Real.sin t) 0 :=
    analyticAt_const.fun_mul Real.analyticAt_sin
  have hd := ((Real.hasDerivAt_sin 0).const_mul a).deriv
  have hn : deriv (fun t => a * Real.sin t) 0 ≠ 0 := by simpa [hd] using ha.ne'
  have hu := (analyticAt_comp_iff_of_deriv_ne_zero (g := F) hp hn).mp h
  simpa using hu

end Green411
