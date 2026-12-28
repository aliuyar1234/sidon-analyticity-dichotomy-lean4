module

public import Dichotomy.Discrete

/-! Variance bounds for changing one of many identical increments. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Green411.Discrete

variable (Q : Discrete)
def vary (f : ℤ → ℝ) := Q.av (fun i => f i ^ 2) - Q.av f ^ 2
def cov (w f : ℤ → ℝ) := Q.av (fun i => w i * f i) - Q.av w * Q.av f
def after (h : ℕ) (f : ℤ → ℝ) (i : ℤ) := (Q.walk h).av (fun j => f (i+j))
def perturb (h : ℕ) (w f : ℤ → ℝ) := Q.cov w (Q.after h f)

lemma cov_sq {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (f : ℤ → ℝ) :
    Q.cov w f ^ 2 ≤ Q.vary f := by
  have he : Q.cov w f = Q.av (fun i => w i * (f i - Q.av f)) := by
    simp only [cov,mul_sub,av_sub,av_rmul]
  have hh (i : ℤ) : (w i * (f i - Q.av f))^2 ≤
      f i ^ 2 - 2*Q.av f * f i + Q.av f ^ 2 := by
    rw [mul_pow,show f i ^ 2 - 2*Q.av f * f i + Q.av f ^ 2 = (f i - Q.av f)^2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw i).1 (hw i).2)
  rw [he]
  refine (Q.av_sq _).trans ((Q.av_mono hh).trans_eq ?_)
  rw [av_add,av_sub,av_lmul,av_const,vary]
  ring

lemma perturb_succ (h : ℕ) (w f : ℤ → ℝ) :
    Q.perturb (h+1) w f = Q.av (fun i => Q.perturb h w (fun z => f (i+z))) := by
  unfold perturb cov after
  simp only [av_walk,av_sub,av_lmul]
  have hc := Q.commute Q (fun i k => w i * (Q.walk h).av (fun j => f (i+(k+j))))
  simp only [av_lmul] at hc
  rw [hc]
  have he (i k j : ℤ) : i+(k+j) = k+(i+j) := by omega
  congr 1
  apply congrArg Q.av
  funext k
  apply congrArg Q.av
  funext i
  simp only [he i k]

lemma variance_walk (h : ℕ) (f : ℤ → ℝ) :
    (Q.walk (h+1)).vary f = Q.vary (Q.after h f) +
      Q.av (fun i => (Q.walk h).vary (fun z => f (i+z))) := by
  unfold vary after
  simp only [av_walk,av_sub]
  ring

theorem perturb_sq (h : ℕ) {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (f : ℤ → ℝ) :
    ((h:ℝ)+1) * Q.perturb h w f ^ 2 ≤ (Q.walk (h+1)).vary f := by
  induction h generalizing f with
  | zero =>
    rw [Q.variance_walk]
    have hc : 0 ≤ Q.av (fun i => (Q.walk 0).vary (fun z => f (i+z))) := by
      exact sum_nonneg fun i _ => mul_nonneg (Q.nn _) (sub_nonneg.mpr ((Q.walk 0).av_sq _))
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (Q.cov_sq hw _).trans (le_add_of_nonneg_right hc)
  | succ h ih =>
    rw [Q.variance_walk]
    have h1 : Q.perturb (h+1) w f ^ 2 ≤ Q.vary (Q.after (h+1) f) := Q.cov_sq hw _
    have h2 : ((h:ℝ)+1) * Q.perturb (h+1) w f ^ 2 ≤
        Q.av (fun i => (Q.walk (h+1)).vary (fun z => f (i+z))) := by
      rw [Q.perturb_succ]
      refine le_trans (mul_le_mul_of_nonneg_left (Q.av_sq _) (by positivity)) ?_
      rw [← av_lmul]
      exact Q.av_mono (fun i => ih (fun z => f (i+z)))
    rw [Nat.cast_succ]
    linarith only [h1,h2]

lemma perturb_bound (h : ℕ) {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |Q.perturb h w f| ≤ 1 / √((h:ℝ)+1) := by
  have h1 : (Q.walk (h+1)).vary f ≤ 1 := by
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((Q.walk (h+1)).av_le fun i => pow_le_one₀ (hf i).1 (hf i).2)
  have he := (Q.perturb_sq h hw f).trans h1
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  rw [sq_abs,div_pow,sq_sqrt (by positivity),one_pow,le_div_iff₀ (by positivity),mul_comm]
  exact he

end Green411.Discrete
