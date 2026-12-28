module

public import Dichotomy.Circle
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Finite tests for the measure interpolation norm. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

variable {E : Set ℤ} {v u : ℤ → ℂ} {M N : ℝ}

lemma poly_bound (s : Finset ℤ) (c : ℤ → ℂ) (x : T) :
    ‖poly s c x‖ ≤ ∑ n ∈ s, ‖c n‖ := by
  simpa only [poly, norm_mul, norm_χ, mul_one] using
    (norm_sum_le s (fun n => c n * χ n x))

lemma poly_translate (s : Finset ℤ) (c : ℤ → ℂ) (x y : T) :
    poly s (fun n => c n * χ n x) y = poly s c (x+y) := by
  simp only [poly, χ_plus, mul_assoc]

lemma TestBound.congr (h : TestBound E v M) (hu : ∀ i ∈ E, v i = u i) :
    TestBound E u M := by
  intro s hs c b hb hc
  rw [sum_congr (s₂ := s) (g := fun n => c n * v n) rfl
    (fun n hn => congrArg (c n * ·) (hu n (hs hn)).symm)]
  exact h s hs c b hb hc

lemma TestBound.mono (h : TestBound E v M) (hm : M ≤ N) : TestBound E v N := by
  intro s hs c b hb hc
  exact (h s hs c b hb hc).trans (mul_le_mul_of_nonneg_right hm hb)

lemma TestBound.restrict (h : TestBound E v M) {E' : Set ℤ} (he : E' ⊆ E) :
    TestBound E' v M := fun s hs => h s (hs.trans he)

lemma TestBound.pointwise (h : TestBound E v M) {n : ℤ} (hn : n ∈ E) : ‖v n‖ ≤ M := by
  have ht := h {n} (by simpa) (fun _ => 1) 1 zero_le_one (by intro x; simp [poly])
  simpa using ht

lemma TestBound.shift (h : TestBound E v M) (s : Finset ℤ) (hs : (s : Set ℤ) ⊆ E)
    (c : ℤ → ℂ) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ x, ‖poly s c x‖ ≤ b) (x : T) :
    ‖poly s (fun n => c n * v n) x‖ ≤ M * b := by
  have ht := h s hs (fun n => c n * χ n x) b hb fun y => by
    rw [poly_translate]; exact hc _
  unfold poly
  simpa only [mul_right_comm (c _) (χ _ _)] using ht

lemma TestBound.one (E : Set ℤ) : TestBound E (fun _ => 1) 1 := by
  intro s _ c b _ hc
  simpa [poly] using hc 0

lemma TestBound.character (x : T) : TestBound E (fun n => χ n x) 1 := by
  intro s _ c b _ hc
  simpa only [one_mul, poly] using hc x

lemma TestBound.zero (E : Set ℤ) : TestBound E (fun _ => 0) 0 := by
  intro s _ c b _ _
  simp

lemma TestBound.add (h : TestBound E v M) (h' : TestBound E u N) :
    TestBound E (fun i => v i + u i) (M+N) := by
  intro s hs c b hb hc
  simp only [mul_add, sum_add_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h s hs c b hb hc) (h' s hs c b hb hc))

lemma TestBound.scaled (h : TestBound E v M) (a : ℂ) :
    TestBound E (fun i => a * v i) (‖a‖ * M) := by
  intro s hs c b hb hc
  simp_rw [mul_left_comm (c _) a, ← Finset.mul_sum, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs c b hb hc) (norm_nonneg _)

lemma TestBound.mul (h : TestBound E v M) (h' : TestBound E u N) (hm : 0 ≤ M) :
    TestBound E (fun i => v i * u i) (M*N) := by
  intro s hs c b hb hc
  have ht := h' s hs (fun i => c i * v i) (M*b) (mul_nonneg hm hb) (h.shift s hs c b hb hc)
  simpa only [mul_assoc, mul_comm N M, mul_left_comm N M] using ht

lemma TestBound.pow (h : TestBound E v M) (hm : 0 ≤ M) (k : ℕ) :
    TestBound E (fun i => v i ^ k) (M^k) := by
  induction k with
  | zero => simpa only [pow_zero] using TestBound.one E
  | succ k ih => simpa only [pow_succ] using ih.mul h (pow_nonneg hm k)

lemma TestBound.fin_sum {α : Type*} (s : Finset α) {v : α → ℤ → ℂ} {b : α → ℝ}
    (hv : ∀ i ∈ s, TestBound E (v i) (b i)) :
    TestBound E (fun n => ∑ i ∈ s, v i n) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TestBound.zero E
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hv a (mem_insert_self _ _)).add (ih fun i hi => hv i (mem_insert_of_mem hi))

lemma TestBound.limit {α : Type*} {l : Filter α} [l.NeBot]
    {v' : α → ℤ → ℂ} {M' : α → ℝ} (hv : ∀ i, TestBound E (v' i) (M' i))
    (hv' : ∀ n : ℤ, Tendsto (fun i => v' i n) l (𝓝 (v n))) (hM : Tendsto M' l (𝓝 M)) :
    TestBound E v M := by
  intro s hs c b hb hc
  have ht := tendsto_finsetSum s (fun i _ => (hv' i).const_mul (c i))
  exact le_of_tendsto_of_tendsto' ht.norm (hM.mul_const b) (fun i => hv i s hs c b hb hc)

lemma TestBound.exponential (h : TestBound E v M) (hM : 0 ≤ M) :
    TestBound E (fun i => Complex.exp (v i)) (Real.exp M) := by
  let v' (k : ℕ) (i : ℤ) := v i ^ k / (k.factorial : ℂ)
  let d (k : ℕ) := M ^ k / (k.factorial : ℝ)
  have he (k : ℕ) : TestBound E (v' k) (d k) := by
    have hh := (h.pow hM k).scaled (k.factorial : ℂ)⁻¹
    simpa [v', d, div_eq_mul_inv, mul_comm] using hh
  apply TestBound.limit (l := atTop) (v' := fun k i => ∑ j ∈ range k, v' j i)
    (M' := fun k => ∑ j ∈ range k, d j)
  · exact fun k => TestBound.fin_sum _ fun j _ => he j
  · intro n
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (v n)).tendsto_sum_nat
  · rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp M).tendsto_sum_nat

lemma TestBound.real_char (x r : T) :
    TestBound E (fun n => (((χ n x * χ 1 r).re : ℝ) : ℂ)) 1 := by
  have h1 := (TestBound.character (E := E) x).scaled (χ 1 r / 2)
  have h2 := (TestBound.character (E := E) (-x)).scaled (conj (χ 1 r) / 2)
  have hnorm : ‖χ 1 r / 2‖*1 + ‖conj (χ 1 r) / 2‖*1 = (1:ℝ) := by
    norm_num [norm_div]
  have h := h1.add h2
  rw [hnorm] at h
  apply h.congr
  intro n _
  rw [Complex.re_eq_add_conj, χ_opp, map_mul]
  ring

lemma TestBound.sin_shift {w : ℤ → ℝ} (h : TestBound E (fun n => (w n : ℂ)) 1)
    (s : ℝ) : TestBound E (fun n => ((Real.sin (w n + s) : ℝ) : ℂ)) (Real.exp 1) := by
  have h1 := (h.scaled Complex.I)
  have h2 := (h.scaled (-Complex.I))
  simp only [norm_neg, Complex.norm_I, mul_one] at h1 h2
  have hp := (h1.exponential zero_le_one).scaled ((Complex.exp (s * Complex.I) / (2 * Complex.I)))
  have hn := (h2.exponential zero_le_one).scaled (-(Complex.exp ((-s : ℝ) * Complex.I) / (2 * Complex.I)))
  have hh := hp.add hn
  have hnorm : ‖Complex.exp (s * Complex.I) / (2 * Complex.I)‖ * Real.exp 1 +
      ‖-(Complex.exp ((-s : ℝ) * Complex.I) / (2 * Complex.I))‖ * Real.exp 1 = Real.exp 1 := by
    rw [norm_neg, norm_div, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
    ring
  rw [hnorm] at hh
  apply hh.congr
  intro n _
  rw [Complex.ofReal_sin, Complex.ofReal_add]
  unfold Complex.sin
  rw [Complex.ofReal_neg]
  simp only [add_mul, neg_mul, neg_add, Complex.exp_add, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring_nf

end Green411
