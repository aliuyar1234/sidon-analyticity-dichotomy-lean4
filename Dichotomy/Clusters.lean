module

public import Dichotomy.Amplify
public import Dichotomy.Bias
public import Dichotomy.Pivot

/-! Extract large classes with a common smoothing law. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def radius (m : ℕ) := exp (10 * window m)
lemma window_big (m : ℕ) : 20000 ≤ window m := by unfold window; linarith [Nat.cast_nonneg (α := ℝ) m]
lemma radius_large (m : ℕ) : 2 ≤ radius m := by
  unfold radius
  linarith only [window_big m,add_one_le_exp (10*window m)]

lemma cost_le_exp (m : ℕ) : cost m ≤ exp (3*window m) := by
  have he : window m ≤ exp (window m) := by linarith only [add_one_le_exp (window m)]
  have he' : exp (-γ₀*m) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr γ₀_pos.le) (by positivity))
  unfold cost
  refine le_trans (mul_le_of_le_one_right (by positivity) he') ?_
  have hw : 0 ≤ window m := by linarith only [window_big m]
  have h3 := pow_le_pow_left₀ hw he 3
  rw [← exp_natCast_mul] at h3
  push_cast at h3
  refine le_trans ?_ h3
  unfold window
  nlinarith only [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

lemma slope_upper (m : ℕ) : slope (2*radius m) ≤ 30*window m := by
  unfold slope radius
  rw [← mul_assoc,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [window_big m,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4*2)]

lemma expense {m : ℕ} {d q : ℝ} (hd : 1/2 ≤ d) (hq : 0 < q) (hq' : q ≤ 1)
    (hl : exp (-window m) ≤ q^4) {s : Finset ℕ}
    (hs : q*s.card ≤ 32*d*cost m) (a : ℕ → ℤ) :
    40 * ((m:ℝ)+1) * ((pivots a s).card:ℝ) * m ≤ radius m * d := by
  let L := window m
  have hd0 : 0 ≤ d := by linarith
  have ho : exp (-L) ≤ q := hl.trans (by
    simpa using pow_le_pow_of_le_one hq.le hq' (by norm_num : (1:ℕ) ≤ 4))
  have hs' : (s.card:ℝ) ≤ 32*d * exp (4*L) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-L))
    calc
      _ ≤ q*s.card := by gcongr
      _ ≤ 32*d*cost m := hs
      _ ≤ 32*d*exp (3*L) := mul_le_mul_of_nonneg_left (cost_le_exp m) (by positivity)
      _ = exp (-L) * (32*d * exp (4*L)) := by
        rw [mul_left_comm,← exp_add]
        congr 2
        ring
  have hL : 20000 ≤ L := window_big _
  have hb : ((pivots a s).card:ℝ) ≤ 66*d * exp (4*L) := by
    have hh : ((pivots a s).card:ℝ) ≤ 2*(s.card:ℝ) + 1 := by exact_mod_cast pivots_count a s
    have hl' : 1 ≤ exp (4*L) := one_le_exp (by linarith)
    linarith only [hh,hs',le_trans hd (le_mul_of_one_le_right hd0 hl')]
  have he : 40 * ((m:ℝ)+1) * 66 * m ≤ exp (6*L) := by
    have hm : 40 * ((m:ℝ)+1) * 66 ≤ exp (3*L) := by
      have hh := add_one_le_exp (3*L)
      unfold L window at *
      linarith only [hh,Nat.cast_nonneg (α := ℝ) m]
    have hn : (m:ℝ) ≤ exp (3*L) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show 6*L = 3*L+3*L by ring,exp_add]
    exact mul_le_mul hm hn (by positivity) (exp_pos _).le
  calc
    _ ≤ 40 * ((m:ℝ)+1) * (66*d * exp (4*L)) * m := by gcongr
    _ = (40 * ((m:ℝ)+1) * 66 * m) * exp (4*L) * d := by ring
    _ ≤ exp (6*L) * exp (4*L) * d := by gcongr
    _ = _ := by rw [← exp_add,show 6*L + 4*L = 10*L by ring]; rfl

lemma prune {U B : Finset ℤ} {m : ℕ} (C : ℤ → Finset ℤ)
    (hc : ∀ b, C b ⊆ U) (hu : ∀ n ∈ U, ∃ b ∈ B, n ∈ C b)
    (hs : 2 * B.card * m ≤ U.card) :
    ∃ V ⊆ U, U.card ≤ 2 * V.card ∧
      ∀ n ∈ V, ∃ b ∈ B, n ∈ C b ∧ m ≤ (C b).card := by
  let D := B.filter (fun b => m ≤ (C b).card)
  let V := D.biUnion C
  have hv : V ⊆ U := by
    intro n hn
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hn
    exact hc b h
  refine ⟨V,hv,?_,?_⟩
  · have hh : U \ V ⊆ (B \ D).biUnion C := by
      intro n hn
      obtain ⟨hn1,hn2⟩ := mem_sdiff.mp hn
      obtain ⟨b,hb,hb'⟩ := hu n hn1
      exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun e => hn2
        (mem_biUnion.mpr ⟨b,e,hb'⟩)⟩,hb'⟩
    have hsm (b : ℤ) (hb : b ∈ B \ D) : (C b).card ≤ m := by
      obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
      exact (lt_of_not_ge (fun e => hb2 (mem_filter.mpr ⟨hb1,e⟩))).le
    have hcnt := (card_le_card hh).trans (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => m) hsm))
    rw [sum_const,smul_eq_mul] at hcnt
    have hcnt' := hcnt.trans (Nat.mul_le_mul_right m (card_le_card sdiff_subset))
    have he := card_sdiff_add_card_eq_card hv
    rw [mul_assoc] at hs
    omega
  · intro n hn
    obtain ⟨b,hb,hbn⟩ := mem_biUnion.mp hn
    exact ⟨b,(mem_filter.mp hb).1,hbn,(mem_filter.mp hb).2⟩

end Green411
