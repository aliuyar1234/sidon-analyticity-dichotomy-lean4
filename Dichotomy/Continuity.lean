module

public import Dichotomy.Local

/-! Uniform finite tests for two-valued inputs force continuity unless the set is Sidon. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma RealTest.constant (a : ℝ) : RealTest (fun _ => a) |a| := by
  simpa [RealTest] using (TestBound.one Set.univ).scaled (a : ℂ)

lemma RealTest.two_values (A : Finset ℤ) (x y : ℝ) :
    RealTest (fun n => if n ∈ A then y else x) (|x| + |y-x| * A.card) := by
  let c : ℤ → ℂ := fun _ => 1
  have hp : TestBound Set.univ (fun n => if n ∈ A then (1:ℂ) else 0) A.card := by
    have hu := bound_coeff (E := Set.univ) (int_cont (cont_poly A c))
      (v := fun n => if n ∈ A then (1:ℂ) else 0) (fun i _ => coeff_poly _ _ _)
    apply hu.mono
    have ht (z : T) : ‖poly A c z‖ ≤ (A.card : ℝ) := by simpa [c] using poly_bound A c z
    simpa using integral_mono (μ := H) (int_cont (cont_poly A c).norm) (integrable_const _) ht
  have h := TestBound.add (RealTest.constant x) (hp.scaled ((y-x : ℝ) : ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  apply h.congr
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

private lemma parts_real (s : Finset ℤ) (f : ℤ → ℝ) (D : ℝ)
    (h : ∀ A ⊆ s, |∑ n ∈ A, f n| ≤ D) : ∑ i ∈ s, |f i| ≤ 2*D := by
  let P (n : ℤ) := 0 ≤ f n
  let : DecidablePred P := fun i => inferInstanceAs (Decidable (0 ≤ f i))
  have hp := (abs_le.mp (h _ (filter_subset P s))).2
  have hn := (abs_le.mp (h _ (filter_subset (fun i => ¬P i) s))).1
  rw [← sum_filter_add_sum_filter_not s P]
  have h1 : (∑ i ∈ s with P i, |f i|) = ∑ i ∈ s with P i, f i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
  have h2 : (∑ i ∈ s with ¬P i, |f i|) = -(∑ i ∈ s with ¬P i, f i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    exact abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
  rw [h1,h2]
  linarith

lemma parts_complex (s : Finset ℤ) (c : ℤ → ℂ) (D : ℝ)
    (h : ∀ A ⊆ s, ‖∑ n ∈ A, c n‖ ≤ D) : ∑ i ∈ s, ‖c i‖ ≤ 4*D := by
  have hr := parts_real s (fun n => (c n).re) D (fun A hA => by
    rw [← Complex.re_sum]; exact (Complex.abs_re_le_norm _).trans (h A hA))
  have hi := parts_real s (fun n => (c n).im) D (fun A hA => by
    rw [← Complex.im_sum]; exact (Complex.abs_im_le_norm _).trans (h A hA))
  refine (sum_le_sum (fun i _ => Complex.norm_le_abs_re_add_abs_im (c i))).trans ?_
  rw [sum_add_distrib]
  linarith

theorem continuity_small {E : Set ℤ} {F : ℝ → ℂ} {M δ x : ℝ} (hE : ¬Sid E)
    (hm : 0 < M) (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M) (hx : |x| < δ) :
    ContinuousAt F x := by
  by_contra hn
  rw [Metric.continuousAt_iff] at hn
  push Not at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  apply hE
  refine ⟨4*(2*M/ε),by positivity,?_⟩
  intro s hs c
  obtain ⟨t,ht⟩ := max_poly s c
  let B := ‖poly s c t‖
  have hb : 0 ≤ B := norm_nonneg _
  have hx' := hop (fun _ => x) (TestBound.mono (RealTest.constant x) hx.le)
  refine ⟨t,?_⟩
  rw [mul_assoc]
  apply parts_complex
  intro A hA
  obtain ⟨y,hy,hFy⟩ := hbad ((δ-|x|)/(A.card+1)) (by
    exact div_pos (sub_pos.mpr hx) (by positivity))
  rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
  rw [dist_eq_norm] at hFy
  have hv := hop (fun n => if n ∈ A then y else x)
    (TestBound.mono (RealTest.two_values A x y) (by linarith [abs_nonneg (y-x)]))
  have h1 := hv s hs c B hb ht
  have h2 := hx' s hs c B hb ht
  have hh := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [← sum_sub_distrib] at hh
  have he : (∑ i ∈ s, (c i * (F ∘ (fun n => if n ∈ A then y else x)) i -
      c i * (F ∘ (fun _ => x)) i)) = (∑ i ∈ A, c i) * (F y - F x) := by
    rw [Finset.sum_mul, ← inter_eq_right.mpr hA, ← sum_ite_mem]
    apply sum_congr rfl
    intro n hn
    by_cases h : n ∈ A <;> simp [mul_sub,h,hn]
  rw [he, norm_mul] at hh
  have ht' := (mul_le_mul_of_nonneg_left hFy (norm_nonneg _)).trans hh
  change _ ≤ 2*M/ε*B
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

end Green411
