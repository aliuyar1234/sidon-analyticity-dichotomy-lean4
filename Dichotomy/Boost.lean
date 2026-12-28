module

public import Dichotomy.Cube
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! A variance estimate boosts a small increasing event after forcing at most one coordinate. -/

@[expose] public section
noncomputable section
open Finset
namespace Green411.Cube

variable {s : Finset ℕ} {a i : ℕ} {p q : ℝ} {f : Test}

/-- A monotone Boolean function on subsets. -/
structure Event (f : Test) : Prop where
  mono : Monotone f
  bit : ∀ t, f t = 0 ∨ f t = 1

lemma Event.includeAt (h : Event f) (i : ℕ) : Event (inc i f) := by
  refine ⟨?_, fun _ => h.bit _⟩
  intro t t' htt'
  exact h.mono (insert_subset_insert _ htt')

lemma Event.diff_bit (h : Event f) (i : ℕ) (t : Finset ℕ) :
    diff i f t = 0 ∨ diff i f t = 1 := by
  have hh : f (t.erase i) ≤ f (insert i t) :=
    h.mono ((erase_subset i t).trans (subset_insert i t))
  unfold diff
  rcases h.bit (insert i t) with h1|h1 <;> rcases h.bit (t.erase i) with h2|h2 <;>
    simp only [h1,h2] at hh ⊢ <;> first | left; linarith | right; linarith

lemma Event.av_nonneg (h : Event f) (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ av s p f := by
  rw [← av_const s p 0]
  apply av_mono hp hp'
  intro t _
  rcases h.bit t with e|e <;> simp [e]

lemma Event.diff_nonneg (h : Event f) (s : Finset ℕ) (i : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ av s p (diff i f) := by
  rw [← av_const s p 0]
  apply av_mono hp hp'
  intro t _
  rcases h.diff_bit i t with e|e <;> simp [e]

lemma Event.av_mono_param (h : Event f) (s : Finset ℕ) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) : av s p f ≤ av s q f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha, av_insert ha]
    have hinc : av s q f ≤ av s q (inc a f) :=
      av_mono (hp.trans hpq) hq (fun t _ => h.mono (subset_insert a t))
    linarith only [mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (hpq.trans hq)),
      mul_le_mul_of_nonneg_left (ih (h.includeAt a)) hp,
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hinc)]

lemma Event.deriv_lower (h : Event f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hsmall : av s p f ≤ 1/10) (hi : ∀ i ∈ s, av s p (inc i f) ≤ 1/10) :
    3 * av s p f ≤ 2*p * ∑ i ∈ s, av s p (diff i f) := by
  have hh := second_order s hp hp' f
  have he : variance s p f = av s p f - (av s p f)^2 := by
    unfold variance
    congr 1
    apply av_congr
    intro t _
    rcases h.bit t with e|e <;> simp [e]
  have hdiff : ∀ i, (fun t => (diff i f t)^2) = diff i f := by
    intro i
    funext t
    rcases h.diff_bit i t with e|e <;> simp [e]
  have hsum : (∑ i ∈ s, (av s p (diff i f))^2) ≤
      (1/10) * ∑ i ∈ s, av s p (diff i f) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i him
    have hu : av s p (diff i f) ≤ 1/10 := by
      refine le_trans (av_mono hp hp' (g := inc i f) ?_) (hi i him)
      intro t _
      unfold diff inc
      exact sub_le_self _ (show (0 : ℝ) ≤ f (t.erase i) by rcases h.bit (t.erase i) with e|e <;> simp [e])
    rw [sq]
    exact mul_le_mul_of_nonneg_right hu (h.diff_nonneg _ _ hp hp')
  rw [he] at hh
  simp only [energy, level, hdiff] at hh
  have hnn := h.av_nonneg s hp hp'
  have ht := sum_nonneg (s := s) fun i _ => h.diff_nonneg s i hp hp'
  have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hp (sub_nonneg.mpr hp'))
  linarith only [hh, hm, mul_nonneg (sq_nonneg p) ht, mul_nonneg hp ht,
    mul_le_mul_of_nonneg_left hsmall hnn]

private lemma ratio_mono (h : Event f) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hsmall : av s q f ≤ 1/10) (hi : ∀ i ∈ s, av s q (inc i f) ≤ 1/10) :
    (av s p f)^2 / p^3 ≤ (av s q f)^2 / q^3 := by
  let g (t : ℝ) := (av s t f)^2 / t^3
  let d (t : ℝ) := (∑ i ∈ s, av s t (diff i f))
  have hd (t : ℝ) (ht : t ∈ Set.Icc p q) :
      HasDerivAt g ((2 * av s t f * d t * t^3 - (av s t f)^2 * (3*t^2)) / (t^3)^2) t := by
    have ht0 := hp.trans_le ht.1
    simpa [g,d] using (((av_deriv s t f).fun_pow 2).fun_div
      ((hasDerivAt_id' t).fun_pow 3) (by change t^3 ≠ 0; positivity))
  have hmono : MonotoneOn g (Set.Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p q)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hx : t ∈ Set.Icc p q := interior_subset ht
    have ht0 := hp.trans_le hx.1
    have ht1 := hx.2.trans hq
    have hv : 3 * av s t f ≤ 2*t * d t :=
      h.deriv_lower ht0.le ht1 ((h.av_mono_param s ht0.le hx.2 hq).trans hsmall)
        (fun i him => ((h.includeAt i).av_mono_param s ht0.le hx.2 hq).trans (hi i him))
    rw [(hd t hx).deriv]
    apply div_nonneg _ (sq_nonneg _)
    linarith only [mul_nonneg (sub_nonneg.mpr hv)
      (mul_nonneg (h.av_nonneg s ht0.le ht1) (sq_nonneg t))]
  exact hmono ⟨le_rfl,hpq⟩ ⟨hpq,le_rfl⟩ hpq

/-- Raising the inclusion probability or forcing a single coordinate gives
a fixed lower bound. The condition on the two scales is left explicit. -/
theorem one_coordinate (h : Event f) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hbig : p^3 < (av s p f)^2 * q^3) :
    1/10 < av s q f ∨ ∃ i ∈ s, 1/10 < av s q (inc i f) := by
  by_contra! hfail
  have hle := ratio_mono h hp hpq hq hfail.1 hfail.2
  have hq0 := hp.trans_le hpq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hsq : (av s q f)^2 ≤ 1 := by
    nlinarith [h.av_nonneg s hq0.le hq, hfail.1]
  linarith only [hle, hbig, mul_le_mul_of_nonneg_right hsq (show 0 ≤ p^3 by positivity)]

end Green411.Cube
