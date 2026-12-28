module

public import Dichotomy.Boost

/-! Stochastic domination and the extraction of a single successful subset. -/

@[expose] public section
noncomputable section
open Finset
namespace Green411.Cube

variable {s : Finset ℕ} {a i : ℕ} {p q : ℝ} {f g : Test}

lemma av_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, 0 ≤ f t) :
    0 ≤ av s p f := by
  exact sum_nonneg fun t ht => mul_nonneg (wt_nonneg hp hp' _ _) (hf t (mem_powerset.mp ht))

lemma av_le {b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, f t ≤ b) :
    av s p f ≤ b := (av_mono hp hp' (g := fun _ => b) hf).trans_eq (av_const _ _ _)

lemma le_av {b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, b ≤ f t) :
    b ≤ av s p f := (av_const s p b).symm.le.trans (av_mono hp hp' hf)

lemma av_sum {α : Type*} (s : Finset ℕ) (p : ℝ) (u : Finset α) (h : α → Test) :
    av s p (fun t => ∑ i ∈ u, h i t) = ∑ i ∈ u, av s p (h i) := by
  unfold av
  simp only [Finset.mul_sum]
  exact sum_comm

lemma av_card (s : Finset ℕ) (p : ℝ) : av s p (fun t => (t.card : ℝ)) = p*s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he : av s p (inc a (fun t => (t.card : ℝ))) =
        av s p (fun t => (t.card : ℝ) + 1) := by
      apply av_congr
      intro t ht
      simp [inc, card_insert_of_notMem (show a ∉ t from fun e => ha (ht e))]
    rw [av_insert ha, he, av_add, av_const, ih, card_insert_of_notMem ha]
    push_cast
    ring

lemma av_mono_param (hf : Monotone f) (s : Finset ℕ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    av s p f ≤ av s q f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha, av_insert ha]
    have hinc : av s q f ≤ av s q (inc a f) :=
      av_mono (hp.trans hpq) hq (fun t _ => hf (subset_insert a t))
    have hmf : Monotone (inc a f) := fun _ _ ht => hf (insert_subset_insert _ ht)
    linarith only [mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr (hpq.trans hq)),
      mul_le_mul_of_nonneg_left (ih hmf) hp, mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hinc)]

/-- Domination by independent inclusion using only pointwise conditional odds. -/
theorem tilted_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hf : Monotone f)
    (hg : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → p*(1-q) * g (insert i t) ≤ q*(1-p) * g t) :
    av s p (fun t => f t * g t) ≤ av s q f * av s p g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert a s ha ih =>
    have incl := subset_insert a s
    have hu := ih hf (g := g) fun i hi t ht => hg i (incl hi) t (ht.trans incl)
    have hv := ih (f := inc a f) (g := inc a g)
      (fun _ _ h => hf (insert_subset_insert _ h)) (by
        intro i hi t ht hit
        have hia : i ≠ a := fun e => ha (e ▸ hi)
        have hgi := hg i (incl hi) (insert a t) (insert_subset_insert _ ht) (by simp [hia,hit])
        simpa [inc, insert_comm i a] using hgi)
    have hw : p*(1-q) * av s p (inc a g) ≤ q*(1-p) * av s p g := by
      rw [← av_mul, ← av_mul]
      exact av_mono hp hp' (fun t ht => hg a (mem_insert_self _ _) t (ht.trans incl)
        (fun e => ha (ht e)))
    have hd : av s q f ≤ av s q (inc a f) :=
      av_mono hq hq' (fun t _ => hf (subset_insert a t))
    rw [av_insert ha, av_insert ha, av_insert ha]
    change (1-p)*av s p (fun t => f t * g t) +
      p*av s p (fun t => inc a f t * inc a g t) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hv hp, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hw)]

theorem exists_good {α : Type*} [DecidableEq α] (u : Finset α) (hu : u.Nonempty)
    (s : Finset ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hpos : 0 < q * s.card)
    (P : α → Finset ℕ → Prop) [∀ i t, Decidable (P i t)]
    (h : ∀ i ∈ u, 1/10 ≤ av s q (fun t => if P i t then 1 else 0)) :
    ∃ t ⊆ s, (t.card : ℝ) ≤ 20 * (q * s.card) ∧
      (u.card : ℝ) / 20 ≤ ((u.filter fun i => P i t).card : ℝ) := by
  let d := q * (s.card : ℝ)
  let score (t : Finset ℕ) : ℝ := ((u.filter fun i => P i t).card : ℝ)
  have he : (u.card : ℝ) / 10 ≤ av s q score := by
    have hid : score = fun t => ∑ i ∈ u, if P i t then (1:ℝ) else 0 := by
      funext t
      simp [score]
    rw [hid, av_sum s q u (fun i t => if P i t then 1 else 0)]
    simpa [div_eq_mul_inv] using (sum_le_sum h)
  have hp : (0:ℝ) < u.card := by exact_mod_cast hu.card_pos
  by_contra! hfail
  let penalty : Test := fun t => (u.card : ℝ) / (20*d) * t.card
  have hd : 0 < d := hpos
  have hpval : av s q penalty = (u.card : ℝ) / 20 := by
    unfold penalty
    rw [av_mul, av_card]
    change _ * d = _
    field_simp
  have hlt : ∀ t ⊆ s, score t - penalty t < (u.card : ℝ)/20 := by
    intro t ht
    by_cases hsize : (t.card : ℝ) ≤ 20 * d
    · have hlt : score t < (u.card : ℝ)/20 := hfail t ht hsize
      exact lt_of_le_of_lt (sub_le_self _ (by unfold penalty; positivity)) hlt
    · have hh : score t ≤ (u.card : ℝ) := by
        unfold score
        exact_mod_cast card_filter_le u (fun i => P i t)
      have hpen : (u.card : ℝ) < penalty t := by
        unfold penalty
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (lt_of_not_ge hsize) hp
      linarith
  obtain ⟨t,ht,hm⟩ := s.powerset.exists_max_image (fun t => score t - penalty t)
    (by exact ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  have hh : av s q (fun v => score v - penalty v) ≤ score t - penalty t :=
    av_le hq hq' (fun v hv => hm v (mem_powerset.mpr hv))
  rw [av_sub, hpval] at hh
  linarith only [hh, he, hlt t (mem_powerset.mp ht)]

end Green411.Cube
