module

public import Dichotomy.Tests
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.NormNum

/-! Finite interpolation with a uniform L¹ bound. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open scoped ComplexConjugate BigOperators
namespace Green411

variable {α : Type*}

def trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) (x : T) : ℂ :=
  ∑ i ∈ s, c i * χ (m i) x

@[fun_prop] lemma cont_trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    Continuous (trig s m c) :=
  continuous_finsetSum s fun i _ => continuous_const.mul (cont_χ (m i))

lemma coeff_trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff (trig s m c) n = ∑ i ∈ s, if m i = n then c i else 0 := by
  rw [int_fourier]
  simp only [trig, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
  apply sum_congr rfl
  intro i _
  simp_rw [χ_neg, mul_comm (conj (χ n _)), mul_assoc, integral_const_mul, orthog]
  split <;> simp_all

lemma extend_poly {A B : Finset ℤ} (h : A ⊆ B) (c : ℤ → ℂ) :
    poly A c = poly B (fun n => if n ∈ A then c n else 0) := by
  funext x
  simp [poly,ite_mul,sum_ite_mem,inter_eq_right.mpr h]

lemma coeff_poly (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff (poly s c) n = if n ∈ s then c n else 0 := by
  change AddCircle.fourierCoeff (trig s id c) n = _
  simpa using coeff_trig s id c n

lemma TestBound.indexed {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ} (h : TestBound E v M)
    (s : Finset α) (m : α → ℤ) (hm : ∀ i ∈ s, m i ∈ E)
    (c : α → ℂ) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ x, ‖trig s m c x‖ ≤ b) :
    ‖∑ i ∈ s, c i * v (m i)‖ ≤ M * b := by
  let d (n : ℤ) := ∑ i ∈ s with m i = n, c i
  have he (f : ℤ → ℂ) : (∑ n ∈ s.image m, d n * f n) = ∑ i ∈ s, c i * f (m i) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := s) (g := m)
      (t := s.image m) (fun i hi => mem_image_of_mem m hi) (fun i => c i * f (m i)))
    apply sum_congr rfl
    intro n _
    rw [show d n = _ from rfl, Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← he v]
  refine h _ ?_ _ b hb ?_
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact hm i hi
  · intro x
    unfold poly
    rw [he (fun n => χ n x)]
    exact hc x

def sgn (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma sgn_mul (z : ℂ) : sgn z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sgn, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀]
  simpa using hz

lemma sgn_bound (z : ℂ) : ‖sgn z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [sgn,hz]
  simp [sgn, div_self (norm_ne_zero_iff.mpr hz)]

lemma sgn_measurable : Measurable sgn :=
  (continuous_star.measurable : Measurable (fun z : ℂ => conj z)).div
    (Complex.measurable_ofReal.comp measurable_norm)

/-- A finite test on the full integer group also acts on the L¹ norm of a polynomial. -/
lemma TestBound.integral {v : ℤ → ℂ} {M : ℝ} (h : TestBound Set.univ v M)
    (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    (∫ x, ‖trig s m (fun i => c i * v (m i)) x‖ ∂H) ≤ M * ∫ x, ‖trig s m c x‖ ∂H := by
  let P := trig s m (fun i => c i * v (m i))
  let z (x : T) := sgn (P x)
  let d (i : α) := (∫ x, z x * (c i * χ (m i) x) ∂H)
  have hz : AEStronglyMeasurable z H :=
    (sgn_measurable.comp (cont_trig s m _).measurable).aestronglyMeasurable
  have hi (i : α) : Integrable (fun x => z x * (c i * χ (m i) x)) H :=
    (int_cont (continuous_const.mul (cont_χ _))).bdd_mul hz
      (Eventually.of_forall fun x => sgn_bound (P x))
  have he (u : α → ℂ) : (∑ i ∈ s, d i * u i) =
      ∫ x, z x * trig s m (fun i => c i * u i) x ∂H := by
    simp only [d, ← integral_mul_const]
    rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const (u i))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [trig, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have ht (y : T) : ‖trig s m d y‖ ≤ ∫ x, ‖trig s m c x‖ ∂H := by
    unfold trig
    rw [he (fun i => χ (m i) y)]
    have heq : (∫ x, ‖trig s m c (y+x)‖ ∂H) = ∫ x, ‖trig s m c x‖ ∂H :=
      integral_add_left_eq_self (μ := H) (fun x => ‖trig s m c x‖) y
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ heq.le)
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (int_cont (((cont_trig s m c).comp (continuous_const.add continuous_id)).norm))
    filter_upwards with x
    have hh : trig s m (fun i => c i * χ (m i) y) x = trig s m c (y+x) := by
      simp only [trig, χ_plus, mul_assoc]
    rw [hh, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (sgn_bound _)
  have hu := h.indexed s m (fun _ _ => trivial) d _ (integral_nonneg (fun _ => norm_nonneg _)) ht
  rw [he (fun i => v (m i))] at hu
  change ‖∫ x, sgn (P x) * P x ∂H‖ ≤ _ at hu
  simp_rw [sgn_mul, integral_complex_ofReal, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ∫ x, ‖P x‖ ∂H from integral_nonneg (fun _ => norm_nonneg _))] at hu
  exact hu

def raw (s : Finset ℤ) (x : T) : ℂ := ∑ n ∈ s, χ n x

@[fun_prop] lemma cont_raw (s : Finset ℤ) : Continuous (raw s) :=
  continuous_finsetSum s fun i _ => cont_χ i

lemma raw_square (s : Finset ℤ) : (∫ x, ‖raw s x‖^2 ∂H) = (s.card : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', raw, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  refine Eq.trans (b := ∑ _ ∈ s, (1:ℂ)) ?_ (by simp)
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  simp [orthog, hi]

def box (N : ℕ) := Finset.Icc (-(N:ℤ)) N

lemma box_card (N : ℕ) : (box N).card = 2*N+1 := by
  rw [box, Int.card_Icc]
  omega

lemma subset_box (s : Finset ℤ) : ∃ N, s ⊆ box N := by
  obtain ⟨m,hm⟩ := (s.image Int.natAbs).exists_le
  use m
  intro n hn
  have := hm _ (mem_image_of_mem Int.natAbs hn)
  rw [box, mem_Icc]
  omega

lemma raw_pair (s t : Finset ℤ) (x : T) :
    trig (s ×ˢ t) (fun z => z.1-z.2) (fun _ => 1) x = raw s x * conj (raw t x) := by
  simp only [trig, raw, sum_product, χ_sub, one_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact sum_comm

lemma raw_pair_bound (N : ℕ) :
    (∫ x, ‖trig (box N ×ˢ box (2*N)) (fun z => z.1-z.2) (fun _ => 1) x‖ ∂H) ≤
      2 * (box N).card := by
  let A := box N
  let B := box (2*N)
  have he (x : T) : ‖raw A x * conj (raw B x)‖ ≤ (‖raw A x‖^2 + ‖raw B x‖^2) / 2 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖raw A x‖ - ‖raw B x‖)]
  have hi := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => ‖raw A x * conj (raw B x)‖) by fun_prop))
    (int_cont (show Continuous (fun x => (‖raw A x‖^2 + ‖raw B x‖^2) / 2) by fun_prop)) he
  rw [integral_div, integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    raw_square, raw_square] at hi
  simp_rw [raw_pair]
  refine hi.trans ?_
  simp only [A,B,box_card]
  push_cast
  linarith

end Green411
