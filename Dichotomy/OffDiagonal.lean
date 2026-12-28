module

public import Dichotomy.Smooth

/-! Uniform off-diagonal control from dissociation and one smoothing law. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411.Rows

variable {E : Set ℤ} {m : ℕ} (D : Rows E m) {t : ℝ}

def weight (t : ℝ) (x : T) (z : Plane) := exp (t * ‖D.major x z‖)
def volume (t : ℝ) (x : T) := ∫ z, D.weight t x z ∂H₂
def error (t : ℝ) (x : T) := (2 * D.height + log (D.volume t x)) / t

@[fun_prop] lemma cont_weight (t : ℝ) (x : T) : Continuous (D.weight t x) := by
  unfold weight; fun_prop

lemma joint_weight (t : ℝ) : Continuous (Function.uncurry (D.weight t)) :=
  (continuous_const.fun_mul D.cont_major_joint.norm).rexp
@[fun_prop] lemma cont_volume (t : ℝ) : Continuous (D.volume t) := cont_avg (D.joint_weight t)
lemma volume_pos (t : ℝ) (x : T) : 0 < D.volume t x :=
  int_positive (D.cont_weight _ _) (fun _ => exp_pos _)
lemma cont_log_volume (t : ℝ) : Continuous (fun x => log (D.volume t x)) :=
  (D.cont_volume _).log (fun _ => (D.volume_pos _ _).ne')
@[fun_prop] lemma cont_error (t : ℝ) : Continuous (D.error t) :=
  (continuous_const.add (D.cont_log_volume t)).div_const _

lemma cross_bound (ht : 0 < t) (x : T) (z : Plane) : ‖D.cross x z‖ ≤ D.error t x := by
  let f (u : Plane) := t * ‖D.major x (z+u)‖
  have hn (u : Plane) : 0 ≤ D.pairLaw u := mul_nonneg (D.ν.nn _) (D.ν.nn _)
  have he : t * ‖D.cross x z‖ ≤ ∫ u, D.pairLaw u * f u ∂H₂ := by
    rw [← D.major_average]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht.le) ?_
    rw [← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn u)]
    exact mul_left_comm _ _ _
  have hb (u : Plane) : D.pairLaw u ≤ exp (2*D.height) := by
    rw [two_mul,exp_add]
    exact mul_le_mul (D.bounded _) (D.bounded _) (D.ν.nn _) (exp_pos _).le
  have hh := exp_avg_le (μ := H₂) (f := f) (by unfold f; fun_prop)
    D.cont_pairLaw hn D.pair_mass hb
  have hu : (∫ u, exp (f u) ∂H₂) = D.volume t x :=
    integral_add_left_eq_self (μ := H₂) (D.weight t x) z
  rw [hu] at hh
  rw [error,le_div_iff₀ ht,mul_comm]
  apply exp_le_exp.mp
  rw [exp_add,exp_log (D.volume_pos _ _)]
  exact (exp_le_exp.mpr he).trans hh

lemma mean_weight (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 1/16) (z : Plane) :
    (∫ x, D.weight t x z ∂H) ≤ 4 * exp (128*t^2*D.centers.card) := by
  apply gauss_abs (c := fun i => D.Y i z.1 * conj (D.Y i z.2)) D.diss _ ht ht'
  intro i hi
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (D.Y_bound hm hi _) (D.Y_bound hm hi _) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

lemma mean_volume (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, log (D.volume t x) ∂H) ≤ log 4 + 128*t^2*D.centers.card := by
  have hi : Integrable (Function.uncurry (D.weight t)) (H.prod H₂) := int_cont (D.joint_weight t)
  have hh : (∫ x, D.volume t x ∂H) ≤ 4 * exp (128*t^2*D.centers.card) := by
    unfold volume
    rw [integral_integral_swap hi]
    have hu := integral_mono hi.integral_prod_right (integrable_const _) (D.mean_weight hm ht ht')
    simpa using hu
  have he := avg_log_le (D.cont_volume t) (D.volume_pos t) hh
  rwa [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he

theorem mean_error (hm : 2 ≤ m) (ht : 0 < t) (ht' : t ≤ 1/16)
    (hb : D.height ≤ t^2 * D.centers.card) :
    (∫ x, D.error t x ∂H) ≤ 150*t*D.centers.card := by
  unfold error
  rw [integral_div,integral_add (integrable_const _) (int_cont (D.cont_log_volume t)),
    integral_const,probReal_univ,one_smul,div_le_iff₀ ht]
  linarith only [D.mean_volume (by omega) ht.le ht', hb, D.height_low hm,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Green411.Rows
