module

public import Dichotomy.Mixture

/-! A successful sample needs at most one extra coordinate per frequency. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def win (s : Finset ℕ) (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (t : Finset ℕ) : Prop :=
  hit a δ n t ∨ ∃ i ∈ s, hit a δ n (insert i t)

variable {s t : Finset ℕ} {a : ℕ → ℤ} {F : Finset ℤ} {q δ : ℝ} {n : ℤ}

lemma win_prob (h : Trained F (q^4) s a) (hq : 0 < q) (hq' : q ≤ 1/100)
    (hn : n ∈ F) : 1/10 ≤ Cube.av s q (fun t => if win s a (q^4) n t then 1 else 0) := by
  have hq1 : q ≤ 1 := by linarith
  have hp : q^4 ≤ q := by
    simpa using pow_le_pow_of_le_one hq.le hq1 (by norm_num : (1:ℕ) ≤ 4)
  have he := h.hit_prob (by positivity) (hp.trans hq1) hn
  have hbig : (q^4)^3 < (Cube.av s (q^4) (flag a (q^4) n))^2 * q^3 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he 2) (by positivity))
    have hh := mul_lt_mul_of_pos_left (show q < 1/16 by linarith)
      (show 0 < q^11 by positivity)
    linarith only [hh]
  rcases Cube.one_coordinate (flag_event a (q^4) n) (by positivity) hp hq1 hbig with h0|h1
  · apply le_trans h0.le
    apply Cube.av_mono hq.le hq1
    intro t _
    by_cases ht : hit a (q^4) n t
    · simp [flag,win,ht]
    · simp [flag,ht]; split <;> norm_num
  · obtain ⟨i,hi,hh⟩ := h1
    apply le_trans hh.le
    apply Cube.av_mono hq.le hq1
    intro t _
    by_cases ht : hit a (q^4) n (insert i t)
    · have hwin : win s a (q^4) n t := Or.inr ⟨i,hi,ht⟩
      simp [Cube.inc,flag,ht,hwin]
    · simp [Cube.inc,flag,ht]; split <;> norm_num

def pivots (a : ℕ → ℤ) (s : Finset ℕ) :=
  insert 0 ((s.image a) ∪ s.image (fun i => -a i))

lemma pivots_count (a : ℕ → ℤ) (s : Finset ℕ) : (pivots a s).card ≤ 2*s.card + 1 := by
  refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul _).symm)

lemma active_moment {i : ℕ} (hi : i ∉ t) (a : ℕ → ℤ) (n : ℤ) :
    moment (active a (insert i t)) n = moment (active a t) n +
      1/8 * (moment (active a t) (n+a i) + moment (active a t) (n-a i)) := by
  have he (x : T) : active a (insert i t) x * cosi n x =
      active a t x * cosi n x + 1/8 * (active a t x * cosi (n+a i) x +
        active a t x * cosi (n-a i) x) := by
    rw [active_insert a hi,lin]
    linear_combination (norm := ring) (active a t x / 4) * cosi_prod n (a i) x
  unfold moment
  simp_rw [he]
  rw [integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),integral_const_mul,
    integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop))]

lemma hit_unshifted (h : hit a δ n t) (hd : 0 < δ) (s : Finset ℕ) :
    ∃ b ∈ pivots a s, hit a (δ/2) (n-b) t := by
  obtain ⟨r,hr,hr'⟩ := h
  refine ⟨0,mem_insert_self _ _,?_⟩
  rw [sub_zero]
  exact ⟨r,hr,(mul_le_mul_of_nonneg_right (by linarith) (active_mass a r).le).trans hr'⟩

lemma win_residual (h : win s a δ n t) (hd : 0 < δ) :
    ∃ b ∈ pivots a s, hit a (δ/2) (n-b) t := by
  rcases h with h|⟨i,hi,r,hr,hr'⟩
  · exact hit_unshifted h hd s
  by_cases hir : i ∈ r
  · let u := r.erase i
    have hut : u ⊆ t := by
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_erase.mp hj
      exact (mem_insert.mp (hr hj2)).resolve_left hj1
    have hu : i ∉ u := notMem_erase _ _
    have he : r = insert i u := (insert_erase hir).symm
    rw [he,active_moment hu] at hr'
    have hmass := (active_ratio a hu).1
    by_contra! hfail
    have hv (b : ℤ) (hb : b ∈ pivots a s) :
        moment (active a u) (n-b) < δ/2/4 * mass (active a u) :=
      lt_of_not_ge (fun e => hfail b hb ⟨u,hut,e⟩)
    have h1 := hv 0 (mem_insert_self _ _)
    have h2 := hv (a i) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem a hi)))
    have h3 := hv (-a i) (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem (fun j => -a j) hi)))
    rw [sub_zero] at h1
    rw [sub_neg_eq_add] at h3
    linarith only [h1,h2,h3,hr',mul_le_mul_of_nonneg_left hmass hd.le,
      mul_pos hd (active_mass a u)]
  · have hrt : r ⊆ t := by
      intro j hj
      exact (mem_insert.mp (hr hj)).resolve_left (by rintro rfl; contradiction)
    exact hit_unshifted ⟨r,hrt,hr'⟩ hd s

theorem sample_residual (h : Trained F (q^4) s a) (hf : F.Nonempty) (hz : 0 ∉ F)
    (hq : 0 < q) (hq' : q ≤ 1/100) :
    ∃ t ⊆ s, (t.card:ℝ) ≤ 20 * (q * s.card) ∧ ∃ U ⊆ F, F.card ≤ 20 * U.card ∧
      ∀ n ∈ U, ∃ b ∈ pivots a s, hit a (q^4/2) (n-b) t := by
  have hs : (0:ℝ) < s.card := by exact_mod_cast (h.nonempty hf hz (by positivity)).card_pos
  obtain ⟨t,ht,ht',hu⟩ := Cube.exists_good F hf s hq.le (by linarith)
    (mul_pos hq hs) (win s a (q^4)) (fun _ hn => win_prob h hq hq' hn)
  refine ⟨t,ht,ht',F.filter (fun n => win s a (q^4) n t),filter_subset _ _,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm] at hu
    exact_mod_cast hu
  · exact fun _ hn => win_residual (mem_filter.mp hn).2 (by positivity)

end Green411
