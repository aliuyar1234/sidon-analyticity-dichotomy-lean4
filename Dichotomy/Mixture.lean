module

public import Dichotomy.List
public import Dichotomy.Selection

/-! Interpreting a weak product as a mixture of stronger products. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def active (a : ℕ → ℤ) (s : Finset ℕ) := riesz a s (1/4)

@[fun_prop] lemma cont_active (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (active a s) :=
  cont_riesz _ _ _
lemma active_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < active a s x :=
  riesz_pos (by norm_num) (by norm_num) a s x
lemma active_mass (a : ℕ → ℤ) (s : Finset ℕ) : 0 < mass (active a s) :=
  mass_riesz_pos (by norm_num) (by norm_num) a s

lemma active_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    active a (insert i s) x = lin (1/4) (a i) x * active a s x := riesz_insert a hi _ _

lemma mix_value (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) (x : T) :
    Cube.av s (δ/2) (fun t => active a t x) = riesz a s (δ/8) x := by
  induction s using Finset.induction_on with
  | empty => simp [active,riesz]
  | @insert i s hi ih =>
    have he : Cube.av s (δ/2) (Cube.inc i (fun t => active a t x)) =
        lin (1/4) (a i) x * Cube.av s (δ/2) (fun t => active a t x) := by
      rw [← Cube.av_mul]
      exact Cube.av_congr (fun t ht => active_insert a (show i ∉ t from fun e => hi (ht e)) x)
    rw [Cube.av_insert hi,he,ih,riesz_insert a hi]
    unfold lin
    ring

lemma mix_mass (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) :
    Cube.av s (δ/2) (fun t => mass (active a t)) = mass (riesz a s (δ/8)) := by
  unfold mass
  simp_rw [← mix_value,Cube.av]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  simp only [integral_const_mul]

lemma mix_moment (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) (n : ℤ) :
    Cube.av s (δ/2) (fun t => moment (active a t) n) = moment (riesz a s (δ/8)) n := by
  unfold moment
  simp_rw [← mix_value,Cube.av,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  simp only [integral_const_mul]

lemma active_ratio (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    3/4 * mass (active a s) ≤ mass (active a (insert i s)) ∧
    mass (active a (insert i s)) ≤ 5/4 * mass (active a s) := by
  unfold mass
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (int_cont (by fun_prop)) (int_cont (by fun_prop))
    intro x
    rw [active_insert a hi]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(lin_bound (by norm_num : (0:ℝ) ≤ 1/4) (a i) x).1]) (active_pos _ _ _).le
  · apply integral_mono (int_cont (by fun_prop)) (int_cont (by fun_prop))
    intro x
    rw [active_insert a hi]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(lin_bound (by norm_num : (0:ℝ) ≤ 1/4) (a i) x).2]) (active_pos _ _ _).le

def hit (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (s : Finset ℕ) : Prop :=
  ∃ t ⊆ s, δ/4 * mass (active a t) ≤ moment (active a t) n
def flag (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (s : Finset ℕ) : ℝ := if hit a δ n s then 1 else 0

lemma hit_mono (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) : Monotone (hit a δ n) := by
  intro s t h hs
  obtain ⟨r,hr,h⟩ := hs
  exact ⟨r,hr.trans ‹s ≤ t›,h⟩

lemma flag_event (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) : Cube.Event (flag a δ n) := by
  constructor
  · intro s t h
    by_cases hs : hit a δ n s
    · simp [flag,hs,hit_mono a δ n h hs]
    · simp [flag,hs]; split <;> norm_num
  · intro s
    unfold flag
    split <;> simp

lemma flag_bound (a : ℕ → ℤ) {δ : ℝ} (hd : 0 ≤ δ) (n : ℤ) (t : Finset ℕ) :
    moment (active a t) n - δ/4 * mass (active a t) ≤ flag a δ n t * mass (active a t) := by
  have hm := active_mass a t
  unfold flag
  split
  · rw [one_mul]
    apply le_trans (sub_le_self _ (by positivity))
    exact integral_mono (int_cont (by fun_prop)) (int_cont (cont_active a t))
      (fun x => mul_le_of_le_one_right (active_pos a t x).le (cosi_le n x))
  · rename_i h
    exact (sub_nonpos.mpr (le_of_not_ge (fun hh => h ⟨t,Subset.rfl,hh⟩))).trans_eq (zero_mul _).symm

theorem Trained.hit_prob {F : Finset ℤ} {s : Finset ℕ} {a : ℕ → ℤ} {δ : ℝ}
    (h : Trained F δ s a) (hp : 0 < δ) (hp' : δ ≤ 1) {n : ℤ} (hn : n ∈ F) :
    δ/4 ≤ Cube.av s δ (flag a δ n) := by
  let g (t : Finset ℕ) := mass (active a t)
  have he (i : ℕ) (_ : i ∈ s) (t : Finset ℕ) (_ : t ⊆ s) (hi : i ∉ t) :
      δ/2 * (1-δ) * g (insert i t) ≤ δ * (1-δ/2) * g t := by
    have hu : 0 ≤ δ/2 * (1-δ) := mul_nonneg (by positivity) (sub_nonneg.mpr hp')
    refine le_trans (mul_le_mul_of_nonneg_left (active_ratio a hi).2 hu) ?_
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (active_mass _ _).le
  have he' := Cube.tilted_le (by positivity : 0 ≤ δ/2) (by linarith) hp.le hp'
    (flag_event a δ n).mono he
  have h1 := (Cube.av_mono (s := s) (by positivity : 0 ≤ δ/2) (by linarith)
    (f := fun t => moment (active a t) n - δ/4 * mass (active a t))
    (g := fun t => flag a δ n t * mass (active a t))
    (fun t _ => flag_bound a hp.le n t)).trans he'
  unfold g at h1
  rw [Cube.av_sub,Cube.av_mul,mix_mass,mix_moment] at h1
  apply le_of_mul_le_mul_right _ (mass_riesz_pos (by positivity : 0 ≤ δ/8) (by linarith) a s)
  linarith only [h1,h.done n hn]

end Green411
