module

public import Dichotomy.Rows

/-! A small parameter exponential bound for dissociated sums. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma product_int {J : Finset ℤ} (hd : AddDissociated (J:Set ℤ)) (c : ℤ → ℂ) (t : ℝ) :
    (∫ x, ∏ i ∈ J, (1+t*(c i * χ i x).re) ∂H) = 1 := by
  classical
  have hh : AddDissociated ((J.image embed : Finset DualT) : Set DualT) := by
    rw [coe_image]
    exact diss_image embed embed_inj hd
  let d := Function.extend embed (fun i => conj (c i)) (fun _ => 0)
  have he (y : GroupT) : Sidon.Riesz.product (J.image embed) d t y =
      ∏ i ∈ J, (1+t*(c i * χ i y.toAdd).re) := by
    simp only [Sidon.Riesz.product,prod_image embed_inj.injOn,d,embed_inj.extend_apply,
      embed_apply,← map_mul,Complex.conj_re]
  have h := Sidon.Riesz.integral_product hh d t
  simp_rw [he] at h
  exact h

lemma small_exp {x b : ℝ} (hb : |x| ≤ b) (hb' : b ≤ 1/2) :
    exp x ≤ exp (2*b^2) * (1+x) := by
  have hx : 1/2 ≤ 1+x := by linarith [(abs_le.mp hb).1]
  have hp : 0 < 1+x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have h1 : x - 2*b^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
    linarith only [sq_le_sq.mpr (hb.trans (le_abs_self _)),
      mul_le_mul_of_nonneg_left hx (sq_nonneg b)]
  calc
    _ ≤ exp (2*b^2 + log (1+x)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add,exp_log hp]

variable {J : Finset ℤ} {c : ℤ → ℂ} {t : ℝ}

lemma gauss_real (hd : AddDissociated (J:Set ℤ)) (hc : ∀ i ∈ J, ‖c i‖ ≤ 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, exp (2*t*(poly J c x).re) ∂H) ≤ exp (128*t^2*J.card) := by
  have he (x : T) : exp (2*t*(poly J c x).re) ≤
      exp (128*t^2*J.card) * (∏ i ∈ J, (1+2*t*(c i * χ i x).re)) := by
    unfold poly
    rw [Complex.re_sum,Finset.mul_sum,exp_sum,
      show 128*t^2*J.card = (J.card:ℝ)*(2*(8*t)^2) by ring,exp_natCast_mul,
      ← prod_const,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i hi
    apply small_exp _ (by linarith)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    have hb : |(c i * χ i x).re| ≤ 4 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_mul,norm_χ,mul_one]; exact hc i hi)
    linarith only [mul_le_mul_of_nonneg_left hb ht]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => exp (2*t*(poly J c x).re)) by fun_prop))
    (int_cont (show Continuous (fun x => exp (128*t^2*J.card) *
      (∏ i ∈ J, (1+2*t*(c i * χ i x).re))) by fun_prop)) he
  rwa [integral_const_mul,product_int hd,mul_one] at hh

def orient : Finset ℂ := {1,-1,Complex.I,-Complex.I}

lemma orient_norm {z : ℂ} (hz : z ∈ orient) : ‖z‖ = 1 := by
  simp only [orient,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp

lemma orient_card : orient.card ≤ 4 := by
  unfold orient
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)

lemma orient_large (z : ℂ) : ∃ u ∈ orient, ‖z‖ ≤ 2 * (u*z).re := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with hr|hi
  · rcases le_total 0 z.re with hp|hn
    · exact ⟨1,by simp [orient],by rw [one_mul]; rw [abs_of_nonneg hp] at hr h; linarith⟩
    · refine ⟨-1,by simp [orient],?_⟩
      simp only [neg_mul,one_mul,Complex.neg_re]
      rw [abs_of_nonpos hn] at hr h
      linarith
  · rcases le_total 0 z.im with hp|hn
    · refine ⟨-Complex.I,by simp [orient],?_⟩
      rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
      rw [abs_of_nonneg hp] at hi h
      linarith
    · refine ⟨Complex.I,by simp [orient],?_⟩
      rw [Complex.I_mul_re]
      rw [abs_of_nonpos hn] at hi h
      linarith

theorem gauss_abs (hd : AddDissociated (J:Set ℤ)) (hc : ∀ i ∈ J, ‖c i‖ ≤ 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, exp (t*‖poly J c x‖) ∂H) ≤ 4 * exp (128*t^2*J.card) := by
  let f (z : ℂ) (x : T) := exp (2*t*(poly J (fun i => z*c i) x).re)
  have hf (z : ℂ) : Continuous (f z) := by unfold f; fun_prop
  have he (x : T) : exp (t*‖poly J c x‖) ≤ ∑ z ∈ orient, f z x := by
    obtain ⟨u,hu,hu'⟩ := orient_large (poly J c x)
    refine le_trans ?_ (single_le_sum (f := fun z => f z x) (fun _ _ => (exp_pos _).le) hu)
    have hh : poly J (fun i => u*c i) x = u * poly J c x := by
      simp only [poly,Finset.mul_sum,mul_assoc]
    unfold f
    rw [hh,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu' ht]
  refine (integral_mono (int_cont (by fun_prop))
    (int_cont (continuous_finsetSum orient (fun i _ => hf i))) he).trans ?_
  rw [integral_finsetSum _ (fun i _ => int_cont (hf i))]
  have hh (z : ℂ) (hz : z ∈ orient) : (∫ x, f z x ∂H) ≤ exp (128*t^2*J.card) :=
    gauss_real hd (fun i hi => by rw [norm_mul,orient_norm hz,one_mul]; exact hc i hi) ht ht'
  apply le_trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast orient_card) (exp_pos _).le

end Green411
