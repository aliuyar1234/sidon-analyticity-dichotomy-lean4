module

public import Dichotomy.Variation

/-! Overlap of two shifted laws and the gain from convolution. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Green411

lemma shift_sum (S : Finset ℤ) (t : ℤ) {f g : ℤ → ℝ} (hf : ∀ i, i ∉ S → f i = 0)
    (hg : ∀ i, i ∉ S → g i = 0) (he : ∀ i, f i = g (i+t)) :
    ∑ i ∈ S, f i = ∑ i ∈ S, g i := by
  have hi : Set.InjOn (· + t) (S : Set ℤ) := by intro i _ j _ e; exact add_right_cancel e
  rw [sum_congr (s₂ := S) (g := fun i => g (i+t)) rfl (fun i _ => he i),← sum_image hi]
  apply sum_congr_of_eq_on_inter
  · exact fun i _ h => hg i h
  · intro i _ h
    have hh : i-t ∉ S := fun h' => h (mem_image.mpr ⟨i-t,h',sub_add_cancel _ _⟩)
    simpa [he] using hf (i-t) hh
  · exact fun _ _ _ => rfl

namespace Discrete
variable (Q : Discrete)
def affinity (t : ℤ) := ∑ i ∈ Q.S, √(Q.p i) * √(Q.p (i+t))
def overlap (t : ℤ) := ∑ i ∈ Q.S, min (Q.p i) (Q.p (i+t))
def tilt (t i : ℤ) := min (Q.p i) (Q.p (i+t)) / Q.p i

lemma overlap_nn (t : ℤ) : 0 ≤ Q.overlap t :=
  sum_nonneg fun _ _ => le_min (Q.nn _) (Q.nn _)

lemma affinity_sq (t : ℤ) : Q.affinity t ^ 2 ≤ 2 * Q.overlap t := by
  let f (i : ℤ) := min (Q.p i) (Q.p (i+t))
  let g (i : ℤ) := max (Q.p i) (Q.p (i+t))
  have hf (i : ℤ) : 0 ≤ f i := le_min (Q.nn _) (Q.nn _)
  have hg (i : ℤ) : 0 ≤ g i := (Q.nn _).trans (le_max_left _ _)
  have hu : ∑ i ∈ Q.S, g i ≤ 2 := by
    have hh : ∑ i ∈ Q.S, g i ≤ ∑ i ∈ Q.S, (Q.p i + Q.p (i+t)) := by
      exact sum_le_sum (fun i _ => max_le (le_add_of_nonneg_right (Q.nn _))
        (le_add_of_nonneg_left (Q.nn _)))
    rw [sum_add_distrib,Q.total] at hh
    linarith only [hh,Q.shifted_sum t]
  have he : Q.affinity t = ∑ i ∈ Q.S, √(f i)*√(g i) := by
    apply sum_congr rfl
    intro i _
    rw [← sqrt_mul (Q.nn i),← sqrt_mul (hf i)]
    unfold f g
    rw [min_mul_max]
  rw [he]
  refine le_trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
    (sum_sqrt_mul_sqrt_le Q.S hf hg) 2) ?_
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => hf _),sq_sqrt (sum_nonneg fun _ _ => hg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Q.overlap_nn _)

lemma tilt_bounds (t i : ℤ) : 0 ≤ Q.tilt t i ∧ Q.tilt t i ≤ 1 := by
  have hp := Q.nn i
  have hq := Q.nn (i+t)
  unfold tilt
  rcases hp.eq_or_lt with h|h
  · simp [←h]
  · exact ⟨div_nonneg (le_min hp hq) hp,(div_le_one h).mpr (min_le_left _ _)⟩

lemma tilt_weight (t i : ℤ) : Q.p i * Q.tilt t i = min (Q.p i) (Q.p (i+t)) := by
  unfold tilt
  rcases (Q.nn i).eq_or_lt with h|h
  · rw [← h,zero_mul,min_eq_left (Q.nn _)]
  · exact mul_div_cancel₀ _ h.ne'

lemma tilt_mean (t : ℤ) : Q.av (Q.tilt t) = Q.overlap t := by
  simp only [av,tilt_weight,overlap]

lemma tilt_switch (t : ℤ) (f : ℤ → ℝ) :
    Q.av (fun i => Q.tilt t i * f (i+t)) = Q.av (fun i => Q.tilt (-t) i * f i) := by
  unfold av
  apply shift_sum _ t
  · intro i hi; rw [Q.off _ hi,zero_mul]
  · intro i hi; rw [Q.off _ hi,zero_mul]
  · intro i
    rw [← mul_assoc,← mul_assoc,tilt_weight,tilt_weight,add_neg_cancel_right,min_comm]

lemma tilt_symm (t : ℤ) : Q.av (Q.tilt t) = Q.av (Q.tilt (-t)) := by
  simpa only [mul_one] using Q.tilt_switch t (fun _ => 1)

lemma perturb_shift (h : ℕ) (t : ℤ) (f : ℤ → ℝ) :
    Q.perturb h (Q.tilt (-t)) f - Q.perturb h (Q.tilt t) (fun z => f (z+t)) =
      Q.overlap t * ((Q.walk (h+1)).av (fun z => f (z+t)) - (Q.walk (h+1)).av f) := by
  have he (i : ℤ) : Q.after h (fun z => f (z+t)) i = Q.after h f (i+t) := by
    unfold after
    simp only [add_right_comm i _ t]
  unfold perturb cov
  rw [← tilt_symm,tilt_mean,← tilt_switch]
  have hs : Q.av (fun i => Q.tilt t i * Q.after h (fun z => f (z+t)) i) =
      Q.av (fun i => Q.tilt t i * Q.after h f (i+t)) := by simp_rw [he]
  rw [hs,av_walk,av_walk]
  unfold after
  ring

def Near (t : ℤ) : Prop :=
  ∀ f : ℤ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → |Q.av (fun z => f (z+t)) - Q.av f| ≤ 1/4

theorem walk_near (h : ℕ) (t : ℤ)
    (hs : 16 ≤ Q.affinity t ^ 2 * √((h:ℝ)+1)) : (Q.walk (h+1)).Near t := by
  intro f hf
  have he := mul_le_mul_of_nonneg_right (Q.affinity_sq t)
    (sqrt_nonneg ((h:ℝ)+1))
  have hp : 0 < √((h:ℝ)+1) := by positivity
  have hbig : 8 ≤ Q.overlap t * √((h:ℝ)+1) := by linarith
  have ho : 0 < Q.overlap t := by
    by_contra! h
    linarith only [hbig,mul_nonpos_of_nonpos_of_nonneg h hp.le]
  apply le_of_mul_le_mul_left _ ho
  rw [← abs_of_pos ho,← abs_mul,← perturb_shift,abs_of_pos ho]
  refine le_trans (abs_sub _ _) ?_
  refine le_trans (add_le_add (Q.perturb_bound h (Q.tilt_bounds _) hf)
    (Q.perturb_bound h (Q.tilt_bounds _) (fun i => hf (i+t)))) ?_
  rw [← add_div,div_le_iff₀ hp]
  linarith only [hbig]

lemma overlap_affinity (t : ℤ) : Q.overlap t ≤ Q.affinity t := by
  apply sum_le_sum
  intro i _
  rw [← sqrt_mul (Q.nn _)]
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (Q.nn _) (Q.nn _)) (Q.nn _)

lemma affinity_diff {x y : ℤ} (hx : Q.Near x) (hy : Q.Near y) : 1/2 ≤ Q.affinity (x-y) := by
  let t := x-y
  let f (z : ℤ) : ℝ := if Q.p z < Q.p (z-t) then 1 else 0
  have hf (z : ℤ) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f; split <;> norm_num
  have he (z : ℤ) :
      min (Q.p z) (Q.p (z+t)) = Q.p z - Q.p z * f (z+t) + Q.p (z+t) * f (z+t) := by
    unfold f
    rw [add_sub_cancel_right]
    split
    · rename_i h; rw [min_eq_right h.le]; ring
    · rename_i h; rw [min_eq_left (le_of_not_gt h)]; ring
  have hs : (∑ z ∈ Q.S, Q.p (z+t) * f (z+t)) = ∑ z ∈ Q.S, Q.p z * f z := by
    apply shift_sum _ t
    · intro z hz
      have hh := Q.nn (z+t)
      simp [f,Q.off z hz,not_lt.mpr hh]
    · intro z hz; simp [Q.off z hz]
    · exact fun _ => rfl
  have hh : Q.overlap t = 1 - Q.av (fun z => f (z+t)) + Q.av f := by
    simp only [overlap,he,sum_add_distrib,sum_sub_distrib,Q.total,hs,av]
  have hx' := (abs_le.mp (hx (fun z => f (z-y)) (fun _ => hf _))).2
  have hy' := (abs_le.mp (hy (fun z => f (z-y)) (fun _ => hf _))).1
  simp only [add_sub_cancel_right] at hy'
  simp only [add_sub_assoc] at hx'
  refine le_trans ?_ (Q.overlap_affinity t)
  rw [hh]
  unfold t
  linarith only [hx',hy']

end Discrete
end Green411
