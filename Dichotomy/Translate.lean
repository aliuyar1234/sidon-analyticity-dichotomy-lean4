module

public import Dichotomy.Packet

/-! Any finite set of distinct integer multiples can serve as the translation pattern. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

lemma off_average (A : Finset ℤ) {f : T → ℝ} (hf : Continuous f) {B : ℝ} (hb : 0 ≤ B)
    (hu : (∫ x, f x ∂H) ≤ B) :
    ∃ x : T, offSum A (fun a b => f (a • x - b • x)) ≤ (A.card:ℝ)^2 * B := by
  let g (a b : ℤ) (x : T) := f (a • x - b • x)
  have hc (a b : ℤ) : Continuous (g a b) := by unfold g; fun_prop
  have hc' (a : ℤ) : Continuous (fun x => ∑ b ∈ A.erase a, g a b x) :=
    continuous_finsetSum _ (fun b _ => hc a b)
  have hh : Continuous (fun x => ∑ a ∈ A, ∑ b ∈ A.erase a, g a b x) :=
    continuous_finsetSum _ (fun a _ => hc' a)
  obtain ⟨x,hx⟩ := exists_le_avg (μ := H) hh
  refine ⟨x,hx.trans ?_⟩
  rw [integral_finsetSum _ (fun a _ => int_cont (hc' a))]
  have he (a : ℤ) (_ : a ∈ A) :
      (∫ x, ∑ b ∈ A.erase a, g a b x ∂H) ≤ A.card * B := by
    rw [integral_finsetSum _ (fun b _ => int_cont (hc a b))]
    have h (b : ℤ) (hb : b ∈ A.erase a) : (∫ x, g a b x ∂H) ≤ B := by
      have hne := (mem_erase.mp hb).1.symm
      unfold g
      simp only [← sub_smul]
      exact (int_mult (sub_ne_zero.mpr hne) hf).le.trans hu
    apply le_trans (sum_le_sum h)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hb
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem translate {E : Set ℤ} (hE : ¬Sid E) (hslow : Slow E) (A : Finset ℤ) :
    ∃ (m : ℕ) (D : Rows E m) (x : T), 0 < m ∧
      ∀ y, (∑ a ∈ A, ‖D.packet (y+a • x)‖) ≤ 2*D.centers.card := by
  let K := (A.card:ℝ) + 1
  let t := 1 / (200*K^2)
  have hK : 1 ≤ K := by simp [K]
  have h0 : 0 < K := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/16 := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (K^4)
  obtain ⟨m,hm,D,hD⟩ := rich_rows hE hslow (show 0 < t^2 by positivity) (max 2 N)
  have hm' : 2 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by omega
  have hn : K^2 ≤ √(m:ℝ) := le_sqrt_of_sq_le (by
    rw [← pow_mul]
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))
  have hh : 1/√(m:ℝ) + 150*t ≤ 2/K^2 := by
    have hu := one_div_le_one_div_of_le (by positivity) hn
    have he : 150*t ≤ 1/K^2 := by unfold t; field_simp; norm_num
    exact (add_le_add hu he).trans_eq (by ring)
  have hc := (D.mean_noise hm' ht ht' hD).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  obtain ⟨x,hx⟩ := off_average A (D.cont_noise t) (by positivity) hc
  have hx' : offSum A (fun a b => D.noise t (a • x - b • x)) ≤ 2*D.centers.card := by
    apply hx.trans
    have he : (A.card:ℝ) ≤ K := by unfold K; linarith
    calc
      _ ≤ K^2 * (D.centers.card * (2/K^2)) := by gcongr
      _ = _ := by field_simp
  refine ⟨m,D,x,hm0,?_⟩
  intro y
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  apply le_trans (D.packet_bound hm0 ht A (fun a => a • x) y)
  linarith only [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) D.centers.card),
    sq_nonneg (D.centers.card:ℝ)]

end Green411
