module

public import Dichotomy.Band

/-! Uniform control of the relative error, including the Fourier bias. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def budget (r : ℕ) (L : ℝ) := ⌈20 * r * L⌉₊

lemma budget_error {L : ℝ} (hL : 100 ≤ L) {r : ℕ} (hr : 0 < r) :
    (2:ℝ)^r / 2^budget r L ≤ exp (-L) / 100 * (1/2)^r := by
  let N := budget r L
  have hn : 20 * (r:ℝ) * L ≤ N := Nat.le_ceil _
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : 100 ≤ exp L := by linarith [add_one_le_exp L]
  have hl : exp (L + r * log 2) ≤ exp (-L + (N:ℝ) * log 2 - r * log 2) := by
    rw [exp_le_exp]
    have h1 : (r:ℝ) ≤ r*L := le_mul_of_one_le_right (by positivity) (by linarith)
    have h2 : L ≤ r*L := le_mul_of_one_le_left (by linarith) hr'
    linarith only [hn,h1,h2,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
        (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) N)]
  rw [exp_add,exp_sub,exp_add,exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num)] at hl
  rw [div_pow,one_pow]
  change 2^r / (2:ℝ)^N ≤ _
  have h := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^r)).trans hl
  field_simp at h ⊢
  linarith only [h]

lemma relative_square {δ u v : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hu : 0 < u)
    (h : |u-v| ≤ δ/100 * u) : 0 < v ∧ |u^2-v^2| ≤ δ/32 * u^2 := by
  have h' := mul_le_mul_of_nonneg_right hd' hu.le
  have he := abs_le.mp h
  have hv : 0 < v := by linarith
  have hv' : |u+v| ≤ 3 * u := by rw [abs_of_pos (by positivity)]; linarith
  refine ⟨hv,?_⟩
  rw [sq_sub_sq,abs_mul]
  have hs : |u-v| * |u+v| ≤ δ/100 * u * (3*u) :=
    mul_le_mul h hv' (abs_nonneg _) (by positivity)
  linarith only [hs,mul_pos hd (sq_pos_of_pos hu)]

lemma transfer_bias {g f : T → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hg' : ∀ x, 0 ≤ g x) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ∀ x, |g x-f x| ≤ δ/32 * g x) {n : ℤ} (h : δ/8 * mass g ≤ moment g n) :
    δ/32 * mass f ≤ moment f n := by
  have hm : mass f ≤ 2 * mass g := by
    unfold mass
    rw [← integral_const_mul]
    apply integral_mono (int_cont hf) (int_cont (by fun_prop))
    intro x
    linarith only [(abs_le.mp (he x)).1, mul_le_mul_of_nonneg_right hd' (hg' x), hg' x]
  have hc : moment g n - moment f n ≤ δ/32 * mass g := by
    unfold mass moment
    rw [← integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),← integral_const_mul]
    apply integral_mono (int_cont (by fun_prop)) (int_cont (by fun_prop))
    intro x
    change g x * cosi n x - f x * cosi n x ≤ _
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosi_bound _ _)).trans (he _)
  have hg0 : 0 ≤ mass g := integral_nonneg hg'
  linarith only [h,hc,mul_le_mul_of_nonneg_left hm hd.le,mul_nonneg hd.le hg0]

theorem truncate (a : ℕ → ℤ) {s : Finset ℕ} (hs : s.Nonempty)
    {L δ : ℝ} (hL : 100 ≤ L) (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ (A : Finset ℤ) (c : ℤ → ℂ), (∀ n ∈ A, Word a s (budget s.card L) n) ∧
      0 < mass (fun x => ‖poly A c x‖^2) ∧
      ∀ n, hit a (δ/2) n s →
      δ/32 * mass (fun x => ‖poly A c x‖^2) ≤ moment (fun x => ‖poly A c x‖^2) n := by
  obtain ⟨f,hf,⟨A,c,hA,hpol⟩,he⟩ := approx_geo a s (budget s.card L)
  have hd0 := lt_of_lt_of_le (exp_pos _) hl
  have hh (x : T) : 0 < f x ∧ |heavy a s x - f x^2| ≤ δ/32 * heavy a s x := by
    apply relative_square hd0 hd (geo_pos _ _ _)
    exact (he x).trans ((budget_error hL hs.card_pos).trans
      (mul_le_mul (div_le_div_of_nonneg_right hl (by norm_num)) (geo_low _ _ _)
        (by positivity) (by positivity)))
  have heq : (fun x => ‖poly A c x‖^2) = fun x => f x^2 := by
    rw [← hpol]
    funext x
    simp
  refine ⟨A,c,hA,?_,?_⟩
  · rw [heq]
    exact int_positive (by fun_prop) (fun x => sq_pos_of_pos (hh x).1)
  · rw [heq]
    intro n hn
    have hu := hit_heavy hn
    rw [show δ/2/4 = δ/8 by ring] at hu
    exact transfer_bias (cont_heavy a s) (by fun_prop) (fun x => (heavy_pos a s x).le)
      hd0 hd (fun x => (hh x).2) hu

end Green411
