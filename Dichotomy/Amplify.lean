module

public import Dichotomy.Correlation

/-! One density amplifies all residuals simultaneously. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def steps (L : ℝ) := ⌈exp (6*L)⌉₊

lemma steps_gain {L δ p : ℝ} (hL : 20000 ≤ L) (hl : exp (-L) ≤ δ) (hp : δ/32 ≤ p) :
    16 ≤ p^2 * √((steps L:ℝ)+1) := by
  have he : exp (3*L) ≤ √((steps L:ℝ)+1) := by
    apply le_sqrt_of_sq_le
    rw [sq,← exp_add,show 3*L + 3*L = 6*L by ring]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hh : exp (-L) / 32 ≤ p := (div_le_div_of_nonneg_right hl (by norm_num)).trans hp
  calc
    _ ≤ exp L / 1024 := by linarith [add_one_le_exp L]
    _ = (exp (-L) / 32)^2 * exp (3*L) := by
      rw [div_pow,sq,← exp_add,div_mul_eq_mul_div,← exp_add,
        show -L + -L + 3*L = L by ring]
      norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) he (by positivity) (sq_nonneg _)

lemma steps_cost {r : ℕ} (hr : 0 < r) {L : ℝ} (hL : 20000 ≤ L) :
    exp (-(10*L)) * (((steps L + 1) * budget r L : ℕ) : ℝ) ≤ r := by
  have hL0 : 0 < L := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : (steps L:ℝ)+1 ≤ 3 * exp (6*L) := by
    unfold steps
    linarith [Nat.ceil_lt_add_one (exp_pos (6*L)).le,one_le_exp (show 0 ≤ 6*L by positivity)]
  have hb : (budget r L:ℝ) ≤ 21*r*L := by
    unfold budget
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * (r:ℝ) * L),
      le_mul_of_one_le_left hL0.le hr']
  have hh : 63*L ≤ exp (4*L) := by
    rw [show 4*L = 2*L + 2*L by ring,exp_add]
    have hx : 63 ≤ exp (2*L) := by linarith [add_one_le_exp (2*L)]
    exact mul_le_mul hx (by linarith [add_one_le_exp (2*L)]) hL0.le (exp_pos _).le
  push_cast
  calc
    _ ≤ exp (-(10*L)) * (3*exp (6*L)*(21*r*L)) := by gcongr
    _ = r * (63 * L) * exp (-(4*L)) := by
      rw [show -(4*L) = -(10*L)+6*L by ring,exp_add]
      ring
    _ ≤ r * exp (4*L) * exp (-(4*L)) := by gcongr
    _ = _ := by rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

lemma walk_size {s : Finset ℕ} (hs : s.Nonempty) {L : ℝ} (hL : 20000 ≤ L)
    {Q : Discrete} {a : ℕ → ℤ} (ha : ∀ n ∈ Q.S, Word a s (budget s.card L) n) :
    ((Q.walk (steps L+1)).S.card:ℝ) ≤ exp (16 * s.card * L) := by
  refine (word_count (by linarith : 0 ≤ 10*L) (Q.word_walk ha _)).trans ?_
  rw [exp_le_exp]
  linarith only [steps_cost hs.card_pos hL, mul_le_mul_of_nonneg_left hL
    (Nat.cast_nonneg (α := ℝ) s.card),Nat.cast_nonneg (α := ℝ) s.card]

lemma empty_hit {a : ℕ → ℤ} {δ : ℝ} (hd : 0 < δ) {n : ℤ} (h : hit a δ n ∅) : n = 0 := by
  obtain ⟨t,ht,he⟩ := h
  have hh := subset_empty.mp ht
  by_contra hn
  simp [hh,mass,moment,int_cosi hn,active,riesz] at he
  linarith

theorem amplify (a : ℕ → ℤ) (s : Finset ℕ) {L δ : ℝ} (hL : 20000 ≤ L)
    (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ ν : Law, (∀ x, ν.f x ≤ exp (16 * s.card * L)) ∧
      ∀ i j, hit a (δ/2) i s → hit a (δ/2) j s → 1/2 ≤ (ν.cf (i-j)).re := by
  rcases s.eq_empty_or_nonempty with h|hs
  · subst s
    have hδ := (exp_pos _).trans_le hl
    refine ⟨⟨fun _ => 1,continuous_const,fun _ => zero_le_one,by simp⟩,by simp,?_⟩
    intro i j hi hj
    rw [empty_hit (by positivity) hi,empty_hit (by positivity) hj]
    norm_num [Law.cf]
  obtain ⟨Q,hQ,hb⟩ := finite_spectrum a hs (by linarith : 100 ≤ L) hl hd
  let R := Q.walk (steps L+1)
  have hh (n : ℤ) (hn : hit a (δ/2) n s) : R.Near n :=
    Q.walk_near _ n (steps_gain hL hl (hb n hn))
  refine ⟨R.density,fun x => (R.density_bound x).trans (walk_size hs hL hQ),?_⟩
  intro i j hi hj
  rw [Discrete.density_cf,Complex.ofReal_re]
  exact R.affinity_diff (hh _ hi) (hh _ hj)

end Green411
