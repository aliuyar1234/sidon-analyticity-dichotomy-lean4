module

public import Dichotomy.Reverse

/-! The numerical contraction and its uniform consequences. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Green411

def U := 1 - η^2/4
def V := η^2/16

lemma U_pos : 0 < U := main_pos
lemma V_pos : 0 < V := by norm_num [V,η]
lemma support_main : mainWt^7 ≤ U^3 := by
  exact pow_le_pow_of_le_one main_pos.le main_lt.le (by norm_num)
lemma support_side : sideWt^7 ≤ V^3 := by norm_num [sideWt,V,η]

lemma uv_decay : U+V ≤ exp (-6 * γ₀) := by
  refine le_trans ?_ (add_one_le_exp _)
  norm_num [U,V,γ₀,η]

lemma scale_seven (m j : ℕ) :
    scale m j ^ 7 ≤ (V^j * U^(m-j))^3 := by
  rw [scale,mul_comm (mainWt ^ _),mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm j 7,Nat.mul_comm (m-j) 7,Nat.mul_comm j 3,Nat.mul_comm (m-j) 3,
    pow_mul,pow_mul,pow_mul,pow_mul]
  have := side_pos
  have := main_pos
  have := V_pos
  gcongr
  · exact support_side
  · exact support_main

lemma contraction {m j : ℕ} (hj : j ∈ range (m+1)) :
    level m j ^ 3 * scale m j ^ 7 ≤ exp (-18 * γ₀ * m) := by
  have hh : V^j * U^(m-j) * level m j ≤ (V+U)^m := by
    rw [add_pow]
    have := V_pos
    have := U_pos
    exact single_le_sum (f := fun i => V^i * U^(m-i) * (m.choose i:ℝ))
      (fun _ _ => by positivity) hj
  have hl := level_nn m j
  have hs : V^j * U^(m-j) * level m j ≤ exp (-6 * γ₀ * m) := by
    rw [mul_comm (-6 * γ₀),exp_natCast_mul]
    exact hh.trans (pow_le_pow_left₀ (add_nonneg V_pos.le U_pos.le)
      (by rw [add_comm]; exact uv_decay) _)
  calc
    _ ≤ level m j ^ 3 * (V^j * U^(m-j))^3 :=
      mul_le_mul_of_nonneg_left (scale_seven m j) (pow_nonneg hl _)
    _ = (V^j * U^(m-j) * level m j)^3 := by ring
    _ ≤ exp (-6 * γ₀ * m)^3 := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (pow_nonneg V_pos.le _) (pow_nonneg U_pos.le _)) hl) hs _
    _ = _ := by rw [← exp_natCast_mul]; push_cast; congr 1; ring

lemma scale_le (m j : ℕ) : scale m j ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg side_pos.le _)
    (pow_le_one₀ main_pos.le main_lt.le)).trans
    (pow_le_one₀ side_pos.le (side_le_main.trans main_lt.le))

lemma level_scale_le (m j : ℕ) : level m j * scale m j ≤ exp m := by
  apply le_trans (mul_le_of_le_one_right (level_nn _ _) (scale_le _ _))
  have ht : level m j ≤ (2:ℝ)^m := by unfold level; exact_mod_cast Nat.choose_le_two_pow m j
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply ht.trans
  simpa only [← exp_natCast_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he m

def gap (m j : ℕ) := beta m / ((m+1:ℝ) * level m j * scale m j)
def small (m j : ℕ) := gap m j / 100000000
def cost (m : ℕ) := 10^22 * ((m:ℝ)+1)^2 * exp (-γ₀*m)
def window (m : ℕ) := 1000000000 * ((m:ℝ)+1)

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity
lemma window_one (m : ℕ) : 1 ≤ window m := by unfold window; linarith [Nat.cast_nonneg (α := ℝ) m]
lemma small_pos {m j : ℕ} (hj : j ∈ range (m+1)) : 0 < small m j := by
  have := level_pos hj
  have := scale_pos m j
  have := beta_pos m
  unfold small gap
  positivity

lemma small_eq (m j : ℕ) :
    small m j = 1 / (800000000 * ((m:ℝ)+1) * exp (loss*m) * (level m j * scale m j)) := by
  unfold small gap beta
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma small_lb {m j : ℕ} (hj : j ∈ range (m+1)) :
    exp (-window m) ≤ small m j := by
  have hl := level_pos hj
  have hs := scale_pos m j
  rw [small_eq,exp_neg,one_div]
  apply inv_anti₀ (by positivity)
  have he : exp (loss*m) ≤ exp (m:ℝ) := exp_le_exp.mpr
    (mul_le_of_le_one_left (by positivity) (by norm_num [loss,γ₀,η]))
  calc
    _ ≤ exp 800000000 * exp m * exp m * exp m := by
      have hh : (800000000:ℝ) ≤ exp 800000000 := by linarith [add_one_le_exp 800000000]
      exact mul_le_mul (mul_le_mul (mul_le_mul hh (add_one_le_exp _) (by positivity)
        (by positivity)) he (by positivity) (by positivity)) (level_scale_le _ _)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      unfold window
      linarith [Nat.cast_nonneg (α := ℝ) m]

lemma level_cost {m j : ℕ} (hj : j ∈ range (m+1)) :
    (3:ℝ)^4 ≤ (level m j * cost m)^4 * small m j ^ 7 := by
  have hl := level_pos hj
  have hs := scale_pos m j
  have he : exp (loss*m)^7 * (level m j ^ 3 * scale m j ^ 7) ≤ exp (-γ₀*m)^4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (contraction hj) (by positivity)) ?_
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add]
    push_cast
    unfold loss
    exact le_of_eq (congrArg exp (by ring))
  have hk : (3:ℝ)^4 * 800000000^7 ≤ (10^22)^4 := by norm_num
  have hn : ((m:ℝ)+1)^7 ≤ (((m:ℝ)+1)^2)^4 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by simp) (by norm_num)
  rw [small_eq,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  let X := level m j ^ 4
  calc
    _ = X * ((3^4 * 800000000^7 * ((m:ℝ)+1)^7) *
        (exp (loss*m)^7 * (level m j ^ 3 * scale m j ^ 7))) := by
      unfold X
      ring
    _ ≤ X * (((10^22)^4 * (((m:ℝ)+1)^2)^4) * exp (-γ₀*m)^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hk hn (by positivity) (by positivity))
        he (by positivity) (by positivity)) (pow_nonneg hl.le _)
    _ = _ := by unfold cost X; ring

theorem cost_bound {m j : ℕ} (hj : j ∈ range (m+1)) {D d q : ℝ} (hd : 0 ≤ d)
    (hD : level m j * D ≤ 3*d) (hD' : 0 ≤ D) (hq : 0 ≤ q) (he : q^4 = small m j) :
    D ≤ d * cost m * q^7 := by
  have hc := cost_pos m
  have hl := level_pos hj
  apply le_of_mul_le_mul_left _ hl
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (3*d)^4 := pow_le_pow_left₀ (mul_nonneg hl.le hD') hD _
    _ = d^4 * 3^4 := by ring
    _ ≤ d^4 * ((level m j * cost m)^4 * small m j^7) :=
      mul_le_mul_of_nonneg_left (level_cost hj) (by positivity)
    _ = _ := by rw [← he]; ring

end Green411
