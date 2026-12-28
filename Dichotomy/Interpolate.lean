module

public import Dichotomy.Extension
public import Dichotomy.Local
public import Dichotomy.Germ

/-! Interpolating data with finite support at bounded L¹ cost. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

variable {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ}

theorem finite_data (hv : TestBound E v M) (hm : 0 ≤ M) (W : Finset ℤ)
    (hf : ∀ i ∈ E, i ∉ W → v i = 0) :
    ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ 2*M ∧
      ∀ n ∈ E, AddCircle.fourierCoeff f n = v n := by
  obtain ⟨b,hb,hb'⟩ := hv.extend hm
  obtain ⟨N,hN⟩ := subset_box W
  let Z := box N ×ˢ box (2*N)
  let d (z : ℤ × ℤ) := z.1-z.2
  let f (x : T) := ((box N).card : ℂ)⁻¹ * trig Z d (fun z => b (d z)) x
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨f,hc,?_,?_⟩
  · have he := hb'.integral Z d (fun _ => 1)
    simp only [one_mul] at he
    have hu := he.trans (mul_le_mul_of_nonneg_left (raw_pair_bound N) hm)
    simp only [f,norm_mul,norm_inv,Complex.norm_natCast,integral_const_mul]
    have hcard : (0:ℝ) < (box N).card := by rw [box_card]; positivity
    apply (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hcard.le)).trans
    exact le_of_eq (by field_simp)
  intro n hn
  have he (z : ℤ × ℤ) : (if d z = n then b (d z) else 0) =
      if d z = n then v n else 0 := by split <;> simp_all only [hb n hn]
  unfold f
  rw [AddCircle.fourierCoeff_const_mul,coeff_trig]
  simp_rw [he]
  by_cases hw : n ∈ W
  · have hh (i : ℤ) (hi : i ∈ box N) :
        (∑ j ∈ box (2*N), if d (i,j) = n then v n else 0) = v n := by
      have hh := hN hw
      have hk : i-n ∈ box (2*N) := by
        simp only [box,mem_Icc] at *
        omega
      have he (j : ℤ) : d (i,j) = n ↔ j = i-n := by unfold d; dsimp; omega
      simp [he,hk]
    rw [show Z = _ from rfl,sum_product]
    rw [sum_congr (s₂ := box N) (g := fun _ => v n) rfl hh,sum_const,nsmul_eq_mul,
      inv_mul_cancel_left₀]
    rw [box_card]
    positivity
  · simp [hf n hn hw]

lemma Sid.test_bounded (h : Sid E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ n ∈ E, ‖v n‖ ≤ B) →
    TestBound E v (C*B) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro v B hb hv s hs c b _ hh
  obtain ⟨x,hx⟩ := h s hs c
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, ‖c i‖ * B := sum_le_sum (fun i hi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv i (hs hi)) (norm_nonneg _))
    _ = (∑ i ∈ s, ‖c i‖) * B := (sum_mul _ _ _).symm
    _ ≤ C*b * B := mul_le_mul_of_nonneg_right
      (hx.trans (mul_le_mul_of_nonneg_left (hh x) hC.le)) hb
    _ = _ := by ring

lemma Sid.finite_interp (h : Sid E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ n ∈ E, ‖v n‖ ≤ B) →
    ∀ W : Finset ℤ, (∀ n ∈ E, n ∉ W → v n = 0) →
      ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ C*B ∧
        ∀ n ∈ E, AddCircle.fourierCoeff f n = v n := by
  obtain ⟨C,hC,h'⟩ := h.test_bounded
  refine ⟨2*C,by positivity,?_⟩
  intro v B hb hv W hW
  rw [mul_assoc]
  exact finite_data (h' _ _ hb hv) (by positivity) W hW

end Green411
