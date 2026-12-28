module

public import Dichotomy.Averages
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A multiplicative update producing a short list of frequencies. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def mass (w : T → ℝ) := ∫ x, w x ∂H
def lin (p : ℝ) (n : ℤ) (x : T) := 1 + p * cosi n x
def riesz (a : ℕ → ℤ) (s : Finset ℕ) (p : ℝ) (x : T) := ∏ i ∈ s, lin p (a i) x
def gain (μ : Law) (w : T → ℝ) := (∫ x, μ.f x * log (w x) ∂H) - log (mass w)

@[fun_prop] lemma cont_lin (p : ℝ) (n : ℤ) : Continuous (lin p n) := by unfold lin; fun_prop
@[fun_prop] lemma cont_riesz (a : ℕ → ℤ) (s : Finset ℕ) (p : ℝ) : Continuous (riesz a s p) :=
  continuous_finsetProd s (fun _i _ => cont_lin _ _)

lemma lin_bound {p : ℝ} (hp : 0 ≤ p) (n : ℤ) (x : T) :
    1-p ≤ lin p n x ∧ lin p n x ≤ 1+p := by
  unfold lin
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (neg_le_cosi n x) hp]
  · linarith only [mul_le_mul_of_nonneg_left (cosi_le n x) hp]

lemma lin_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (n : ℤ) (x : T) : 0 < lin p n x :=
  lt_of_lt_of_le (sub_pos.mpr hp') (lin_bound hp n x).1
lemma riesz_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (a : ℕ → ℤ) (s : Finset ℕ) (x : T) :
    0 < riesz a s p x := prod_pos (fun _ _ => lin_pos hp hp' _ _)
lemma mass_riesz_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (a : ℕ → ℤ) (s : Finset ℕ) :
    0 < mass (riesz a s p) :=
  int_positive (cont_riesz _ _ _) (riesz_pos hp hp' _ _)

lemma riesz_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (p : ℝ) (x : T) :
    riesz a (insert i s) p x = lin p (a i) x * riesz a s p x := prod_insert hi

lemma mass_mul_lin {w : T → ℝ} (hw : Continuous w) (p : ℝ) (n : ℤ) :
    mass (fun x => lin p n x * w x) = mass w + p * moment w n := by
  have he (x : T) : lin p n x * w x = w x + p * (w x * cosi n x) := by unfold lin; ring
  unfold mass moment
  simp_rw [he]
  rw [integral_add (int_cont hw) (int_cont (by fun_prop)),integral_const_mul]

lemma log_lin {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (n : ℤ) (x : T) :
    p * cosi n x - 2*p^2 ≤ log (lin p n x) := by
  let y := p * cosi n x
  have hy : |y| ≤ p := by
    unfold y
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (cosi_bound _ _)
  have hlo : 1/2 ≤ 1+y := by linarith only [(abs_le.mp hy).1,hp']
  have hh : 0 < 1+y := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at h
  have hs : y^2 ≤ p^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  change y - 2*p^2 ≤ log (1+y)
  have hc : y - 2*p^2 ≤ 1 - (1+y)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ hh]
    linarith only [hs,mul_le_mul_of_nonneg_left hlo (sq_nonneg p)]
  linarith only [hc,h]

lemma int_log_lin (μ : Law) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (n : ℤ) :
    p * moment μ.f n - 2*p^2 ≤ ∫ x, μ.f x * log (lin p n x) ∂H := by
  have hc := (cont_lin p n).log (fun x => (lin_pos hp (by linarith) n x).ne')
  have he (x : T) : p * (μ.f x * cosi n x) - μ.f x * (2*p^2) ≤ μ.f x * log (lin p n x) := by
    linarith only [mul_le_mul_of_nonneg_left (log_lin hp hp' n x) (μ.nn x)]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => p * (μ.f x * cosi n x) - μ.f x * (2*p^2)) by fun_prop))
    (int_cont (μ.cont.fun_mul hc)) he
  rw [integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_const_mul,integral_mul_const,μ.mass,one_mul] at hh
  exact hh

theorem gain_step (μ : Law) {δ : ℝ} (hp : 0 < δ) (hp' : δ ≤ 1) {n : ℤ}
    (hn : δ ≤ moment μ.f n) {w : T → ℝ} (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    (hbad : moment w n < δ/2 * mass w) :
    gain μ w + δ^2/32 ≤ gain μ (fun x => lin (δ/8) n x * w x) := by
  let p := δ/8
  have hu : 0 ≤ p := by unfold p; positivity
  have hv : p ≤ 1/2 := by unfold p; linarith
  have hpos := lin_pos hu (by linarith) n
  have hw0 : 0 < mass w := int_positive hw hw'
  have hb : log (mass (fun x => lin p n x * w x)) ≤ log (mass w) + p * (δ/2) := by
    have hm : 0 < mass (fun x => lin p n x * w x) :=
      int_positive (by fun_prop) fun x => mul_pos (hpos x) (hw' x)
    apply le_trans (log_le_log hm (y := mass w * (1+p*(δ/2))) ?_)
    · rw [log_mul hw0.ne' (by positivity)]
      linarith only [log_le_sub_one_of_pos (show 0 < 1+p*(δ/2) by positivity)]
    · rw [mass_mul_lin hw]
      linarith only [mul_le_mul_of_nonneg_left hbad.le hu]
  have hc := (cont_lin p n).log (fun x => (hpos x).ne')
  have hd := hw.log (fun x => (hw' x).ne')
  have he (x : T) : μ.f x * log (lin p n x * w x) =
      μ.f x * log (lin p n x) + μ.f x * log (w x) := by
    rw [log_mul (hpos x).ne' (hw' x).ne',mul_add]
  change gain μ w + _ ≤ gain μ (fun x => lin p n x * w x)
  unfold gain
  simp_rw [he]
  rw [integral_add (int_cont (μ.cont.fun_mul hc)) (int_cont (μ.cont.fun_mul hd))]
  have hh := int_log_lin μ hu hv n
  have hn' := mul_le_mul_of_nonneg_left hn hu
  unfold p at *
  linarith only [hb,hh,hn']

end Green411
