module

public import Dichotomy.Cutoff

/-! Block interpolation and the summable gliding construction. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

def RealTest (u : ℤ → ℝ) (M : ℝ) := TestBound Set.univ (fun n => (u n : ℂ)) M

def block (v : ℤ → ℝ) (N : ℕ) (x : T) : ℂ :=
  ((box N).card : ℂ)⁻¹ * trig (box N ×ˢ box (2*N)) (fun z => z.1-z.2)
    (fun z => (v (z.1-z.2) : ℂ)) x

@[fun_prop] lemma cont_block (v : ℤ → ℝ) (N : ℕ) : Continuous (block v N) :=
  continuous_const.mul (cont_trig _ _ _)

lemma coeff_block (v : ℤ → ℝ) (N : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (block v N) n =
      ((box N).card : ℂ)⁻¹ * (∑ i ∈ box N, if i-n ∈ box (2*N) then (v n : ℂ) else 0) := by
  unfold block
  rw [AddCircle.fourierCoeff_const_mul, coeff_trig, sum_product]
  congr 1
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j ∈ box (2*N), if j = i-n then (v n : ℂ) else 0 := by
      apply sum_congr rfl
      intro j _
      change (if i-j = n then (v (i-j) : ℂ) else 0) = _
      by_cases h : i-j = n
      · simp [show j = i-n by omega]
      · simp [h, show j ≠ i-n by omega]
    _ = _ := by simp

lemma coeff_inside (v : ℤ → ℝ) (N : ℕ) {n : ℤ} (hn : n ∈ box N) :
    AddCircle.fourierCoeff (block v N) n = (v n : ℂ) := by
  rw [coeff_block]
  have hi (i : ℤ) (h : i ∈ box N) : i-n ∈ box (2*N) := by
    simp only [box,mem_Icc] at *
    omega
  rw [sum_congr (s₂ := box N) (g := fun _ => (v n : ℂ)) rfl (fun i h => ite_eq_left (hi i h)),
    sum_const, nsmul_eq_mul, inv_mul_cancel_left₀]
  rw [box_card]
  positivity

lemma coeff_outside (v : ℤ → ℝ) (N : ℕ) {n : ℤ} (hn : n ∉ box (3*N)) :
    AddCircle.fourierCoeff (block v N) n = 0 := by
  rw [coeff_block, sum_eq_zero, mul_zero]
  intro i hi
  apply ite_eq_right
  simp only [box,mem_Icc] at *
  omega

lemma coeff_block_real (v : ℤ → ℝ) (N : ℕ) (n : ℤ) :
    (AddCircle.fourierCoeff (block v N) n).im = 0 := by
  rw [coeff_block]
  simp [Complex.mul_im, Complex.inv_im, apply_ite Complex.im]

lemma block_norm {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (hM : 0 ≤ M) (N : ℕ) :
    (∫ x, ‖block v N x‖ ∂H) ≤ 2*M := by
  have he := TestBound.integral hv (box N ×ˢ box (2*N)) (fun z => z.1-z.2) (fun _ => 1)
  simp only [one_mul] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (raw_pair_bound N) hM)
  simp only [block,norm_mul,norm_inv,Complex.norm_natCast,integral_const_mul]
  have hcard : (0:ℝ) < (box N).card := by rw [box_card]; positivity
  apply (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hcard.le)).trans
  exact le_of_eq (by field_simp)

lemma RealTest.bound {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (n : ℤ) : |v n| ≤ M := by
  simpa using TestBound.pointwise hv (Set.mem_univ n)

lemma interpolate_block {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (hM : 0 ≤ M)
    (s W : Finset ℤ) (hd : Disjoint s W) :
    ∃ (g : T → ℂ) (U : Finset ℤ), Continuous g ∧
      (∫ x, ‖g x‖ ∂H) ≤ (2+W.card)*M ∧ s ⊆ U ∧ Disjoint U W ∧
      (∀ n ∈ s, AddCircle.fourierCoeff g n = (v n : ℂ)) ∧
      (∀ n ∉ U, AddCircle.fourierCoeff g n = 0) ∧
      (∀ n, (AddCircle.fourierCoeff g n).im = 0) := by
  obtain ⟨N,hN⟩ := subset_box (s ∪ W)
  let c (n : ℤ) := (v n : ℂ)
  let g := block v N - poly W c
  have hc : Continuous g := (cont_block v N).sub (cont_poly W c)
  have he (n : ℤ) : AddCircle.fourierCoeff g n =
      AddCircle.fourierCoeff (block v N) n - (if n ∈ W then (v n : ℂ) else 0) := by
    have hh := AddCircle.fourierCoeff_add (int_cont (cont_block v N))
      (int_cont (cont_poly W c).neg)
    have hneg : AddCircle.fourierCoeff (-(poly W c)) n = -AddCircle.fourierCoeff (poly W c) n := by
      rw [int_fourier, int_fourier, ← integral_neg]
      simp
    rw [show g = block v N + -(poly W c) by simp [g,sub_eq_add_neg],
      hh, Pi.add_apply, hneg, coeff_poly]
    rfl
  refine ⟨g, box (3*N) \ W, hc, ?_, ?_, Finset.sdiff_disjoint, ?_, ?_, ?_⟩
  · have hb : (∫ x, ‖poly W c x‖ ∂H) ≤ W.card * M := by
      have hh (x : T) : ‖poly W c x‖ ≤ W.card * M := by
        apply (poly_bound W c x).trans
        simpa [c] using sum_le_sum (s := W) (fun i _ => hv.bound i)
      simpa using integral_mono (μ := H) (int_cont (cont_poly W c).norm) (integrable_const _) hh
    have hi := integral_mono (μ := H) (int_cont hc.norm)
      ((int_cont (cont_block v N).norm).add (int_cont (cont_poly W c).norm))
      (show (fun x => ‖g x‖) ≤ _ from fun x => norm_sub_le _ _)
    simp only [Pi.add_apply] at hi
    rw [integral_add (int_cont (cont_block v N).norm) (int_cont (cont_poly W c).norm)] at hi
    linarith only [block_norm hv hM N, hb, hi]
  · intro n hn
    have h := hN (mem_union_left W hn)
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,disjoint_left.mp hd hn⟩
    simp only [box,mem_Icc] at *
    omega
  · intro n hn
    rw [he, ite_eq_right (disjoint_left.mp hd hn), sub_zero, coeff_inside v N (hN (mem_union_left W hn))]
  · intro n hn
    rw [he]
    by_cases hw : n ∈ W
    · rw [ite_eq_left hw, coeff_inside v N (hN (mem_union_right s hw)), sub_self]
    · rw [ite_eq_right hw, sub_zero, coeff_outside v N (fun h => hn (Finset.mem_sdiff.mpr ⟨h,hw⟩))]
  · intro n
    rw [he, Complex.sub_im, coeff_block_real]
    split <;> simp

end Green411
