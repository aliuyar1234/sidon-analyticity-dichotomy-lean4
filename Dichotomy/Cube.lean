module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
Independent retention on a finite set and the first two levels of the variance.
The ambient type for indices is ℕ so repeated frequencies can use different labels.
-/

@[expose] public section
noncomputable section

open Finset
namespace Green411.Cube

abbrev Test := Finset ℕ → ℝ

def wt (s : Finset ℕ) (p : ℝ) (t : Finset ℕ) : ℝ :=
  ∏ i ∈ s, if i ∈ t then p else 1 - p

def av (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  ∑ t ∈ s.powerset, wt s p t * f t

def inc (i : ℕ) (f : Test) : Test := fun t => f (insert i t)

def diff (i : ℕ) (f : Test) : Test := fun t => f (insert i t) - f (t.erase i)

def variance (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  av s p (fun t => (f t)^2) - (av s p f)^2

def level (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  (p * (1 - p)) * ∑ i ∈ s, (av s p (diff i f))^2

def energy (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  (p * (1 - p)) * ∑ i ∈ s, av s p (fun t => (diff i f t)^2)

variable {s : Finset ℕ} {a i : ℕ} {p : ℝ}

@[simp] lemma av_empty (p : ℝ) (f : Test) : av ∅ p f = f ∅ := by
  simp [av, wt]

lemma av_congr {f g : Test} (h : ∀ t ⊆ s, f t = g t) : av s p f = av s p g := by
  apply sum_congr rfl
  intro t ht
  rw [h t (mem_powerset.mp ht)]

lemma av_sub (s : Finset ℕ) (p : ℝ) (f g : Test) :
    av s p (fun t => f t - g t) = av s p f - av s p g := by
  simp [av, mul_sub, sum_sub_distrib]

lemma av_add (s : Finset ℕ) (p : ℝ) (f g : Test) :
    av s p (fun t => f t + g t) = av s p f + av s p g := by
  simp [av, mul_add, sum_add_distrib]

lemma av_mul (s : Finset ℕ) (p c : ℝ) (f : Test) :
    av s p (fun t => c * f t) = c * av s p f := by
  simp only [av, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma wt_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (s t : Finset ℕ) : 0 ≤ wt s p t := by
  exact prod_nonneg fun _ _ => by split <;> linarith

lemma av_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Test}
    (h : ∀ t ⊆ s, f t ≤ g t) : av s p f ≤ av s p g := by
  exact sum_le_sum fun t ht =>
    mul_le_mul_of_nonneg_left (h t (mem_powerset.mp ht)) (wt_nonneg hp hp' _ _)

lemma av_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    av (insert a s) p f = (1-p) * av s p f + p * av s p (inc a f) := by
  have hn : ∀ t ∈ s.powerset, a ∉ t := fun t ht h => ha (mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact hn _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
    intro u hu v hv e
    simpa [erase_insert (hn _ hu), erase_insert (hn _ hv)] using
      congrArg (fun t : Finset ℕ => t.erase a) e
  unfold av
  rw [powerset_insert, sum_union hd, sum_image hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    simp [wt, prod_insert ha, hn t ht, mul_assoc]
  · apply sum_congr rfl
    intro t ht
    have hh : wt s p (insert a t) = wt s p t := by
      apply prod_congr rfl
      intro i hi
      have hia : i ≠ a := by rintro rfl; contradiction
      simp [hia]
    rw [show wt (insert a s) p (insert a t) = p * wt s p (insert a t) by
      simp [wt, prod_insert ha], hh]
    simp [inc, mul_assoc]

@[simp] lemma av_const (s : Finset ℕ) (p c : ℝ) : av s p (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha]
    rw [show inc a (fun _ => c) = (fun _ => c) from rfl, ih]
    ring

lemma inc_diff_comm (h : i ≠ a) (f : Test) : inc a (diff i f) = diff i (inc a f) := by
  funext t
  simp only [inc, diff, erase_insert_of_ne h.symm, insert_comm i a]

lemma diff_inc_self (a : ℕ) (f : Test) : inc a (diff a f) = diff a f := by
  funext t
  simp [inc, diff]

lemma av_diff_self (ha : a ∉ s) (p : ℝ) (f : Test) :
    av (insert a s) p (diff a f) = av s p (inc a f) - av s p f := by
  rw [av_insert ha, diff_inc_self, ← av_sub]
  have hh : av s p (diff a f) = av s p (fun t => inc a f t - f t) := by
    apply av_congr
    intro t ht
    simp [diff, inc, erase_eq_of_notMem (show a ∉ t from fun h => ha (ht h))]
  rw [hh]
  ring

lemma variance_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    variance (insert a s) p f = (1-p) * variance s p f + p * variance s p (inc a f) +
      (p*(1-p)) * (av s p (inc a f) - av s p f)^2 := by
  unfold variance
  rw [av_insert ha, av_insert ha,
    show inc a (fun t => (f t)^2) = (fun t => (inc a f t)^2) from rfl]
  ring


lemma diff_inc_sub (h : i ≠ a) (p : ℝ) (s : Finset ℕ) (f : Test) :
    av s p (diff i (diff a f)) =
      av s p (inc a (diff i f)) - av s p (fun t => diff i f (t.erase a)) := by
  rw [← av_sub]
  apply av_congr
  intro t _
  simp only [diff, inc, erase_insert_of_ne h, erase_insert_of_ne h.symm, insert_comm i a, erase_right_comm]
  ring

lemma av_diff_diff (ha : a ∉ s) (h : i ≠ a) (p : ℝ) (f : Test) :
    av s p (diff i (diff a f)) =
      av s p (diff i (inc a f)) - av s p (diff i f) := by
  rw [diff_inc_sub h, inc_diff_comm h]
  congr 1
  apply av_congr
  intro t ht
  rw [erase_eq_of_notMem (show a ∉ t from fun e => ha (ht e))]

lemma diff_out (ha : a ∉ s) (p : ℝ) (f : Test) :
    av s p (diff a f) = av s p (inc a f) - av s p f := by
  rw [← av_sub]
  apply av_congr
  intro t ht
  simp [diff, inc, erase_eq_of_notMem (show a ∉ t from fun e => ha (ht e))]

lemma level_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    level (insert a s) p f =
    (1-p) * level s p f + p * level s p (inc a f) +
      (p*(1-p)) * ((av s p (diff a f))^2 - level s p (diff a f)) := by
  have hh : (∑ i ∈ s, (av (insert a s) p (diff i f))^2) =
      (1-p) * (∑ i ∈ s, (av s p (diff i f))^2) +
      p * (∑ i ∈ s, (av s p (diff i (inc a f)))^2) -
      p*(1-p) * (∑ i ∈ s, (av s p (diff i (diff a f)))^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have h : i ≠ a := fun e => ha (e ▸ hi)
    rw [av_insert ha, inc_diff_comm h, av_diff_diff ha h]
    ring
  unfold level
  rw [sum_insert ha, hh, av_diff_self ha, diff_out ha]
  ring

lemma energy_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    energy (insert a s) p f =
    (1-p) * energy s p f + p * energy s p (inc a f) +
      (p*(1-p)) * av s p (fun t => (diff a f t)^2) := by
  have hh : (∑ i ∈ s, av (insert a s) p (fun t => (diff i f t)^2)) =
      (1-p) * (∑ i ∈ s, av s p (fun t => (diff i f t)^2)) +
      p * (∑ i ∈ s, av s p (fun t => (diff i (inc a f) t)^2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h : i ≠ a := fun e => ha (e ▸ hi)
    rw [av_insert ha]
    have h' : inc a (fun t => (diff i f t)^2) = fun t => (diff i (inc a f) t)^2 := by
      funext t
      exact congrArg (fun z : ℝ => z^2) (congrFun (inc_diff_comm h f) t)
    rw [h']
  have hh' : inc a (fun t => (diff a f t)^2) = fun t => (diff a f t)^2 := by
    funext t
    exact congrArg (fun z : ℝ => z^2) (congrFun (diff_inc_self a f) t)
  unfold energy
  rw [sum_insert ha, hh, av_insert ha, hh']
  ring

lemma level_nonneg (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    0 ≤ level s p f := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sum_nonneg fun _ _ => sq_nonneg _)

lemma level_le (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    level s p f ≤ variance s p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [level, variance]
  | @insert a s ha ih =>
    rw [level_insert ha, variance_insert ha, diff_out ha]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (inc a f)) hp))
      (mul_le_mul_of_nonneg_left (sub_le_self _ (level_nonneg s hp hp' _))
        (mul_nonneg hp (sub_nonneg.mpr hp')))

lemma second_order (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    2 * variance s p f ≤ energy s p f + level s p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [level, variance, energy]
  | @insert a s ha ih =>
    rw [level_insert ha, variance_insert ha, energy_insert ha, ← diff_out ha]
    have h := level_le s hp hp' (diff a f)
    unfold variance at h
    linarith only [mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left (ih (inc a f)) hp,
      mul_le_mul_of_nonneg_left h (mul_nonneg hp (sub_nonneg.mpr hp'))]

lemma av_deriv (s : Finset ℕ) (p : ℝ) (f : Test) :
    HasDerivAt (fun q => av s q f) (∑ i ∈ s, av s p (diff i f)) p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using (hasDerivAt_const p (f ∅))
  | @insert a s ha ih =>
    have hh : (∑ i ∈ s, av (insert a s) p (diff i f)) =
        (1-p) * (∑ i ∈ s, av s p (diff i f)) +
        p * (∑ i ∈ s, av s p (diff i (inc a f))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have h : i ≠ a := fun e => ha (e ▸ hi)
      rw [av_insert ha, inc_diff_comm h]
    rw [sum_insert ha, av_diff_self ha, hh]
    simp only [av_insert ha]
    convert (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (inc a f))) using 1
    simp only [Pi.sub_apply]
    ring

end Green411.Cube
