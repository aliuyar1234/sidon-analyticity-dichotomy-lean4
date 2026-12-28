module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! Circle characters, normalized integration and tests on finite frequency sets. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Green411

abbrev T := AddCircle (1 : ℝ)
abbrev H : Measure T := AddCircle.haarAddCircle

def χ (n : ℤ) (x : T) : ℂ := AddCircle.fourier n x

@[fun_prop] lemma cont_χ (n : ℤ) : Continuous (χ n) := (AddCircle.fourier n).continuous

@[simp] lemma norm_χ (n : ℤ) (x : T) : ‖χ n x‖ = 1 := Circle.norm_coe _
@[simp] lemma χ_zero (x : T) : χ 0 x = 1 := AddCircle.fourier_zero
@[simp] lemma χ_at_zero (n : ℤ) : χ n 0 = 1 := AddCircle.fourier_eval_zero n
@[simp] lemma χ_neg (n : ℤ) (x : T) : χ (-n) x = conj (χ n x) := AddCircle.fourier_neg
lemma χ_add (n m : ℤ) (x : T) : χ (n+m) x = χ n x * χ m x := AddCircle.fourier_add
lemma χ_sub (n m : ℤ) (x : T) : χ (n-m) x = χ n x * conj (χ m x) := AddCircle.fourier_sub
lemma χ_mul (n m : ℤ) (x : T) : χ (n*m) x = χ n (m • x) := by
  simp only [χ, AddCircle.fourier_apply, mul_smul]
lemma χ_plus (n : ℤ) (x y : T) : χ n (x+y) = χ n x * χ n y := by
  simp only [χ, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
@[simp] lemma χ_opp (n : ℤ) (x : T) : χ n (-x) = conj (χ n x) := by
  rw [← χ_neg]
  simp only [χ, AddCircle.fourier_apply, smul_neg, neg_smul]
lemma χ_minus (n : ℤ) (x y : T) : χ n (x-y) = χ n x * conj (χ n y) := by
  rw [sub_eq_add_neg, χ_plus, χ_opp]
@[simp] lemma χ_conj (n : ℤ) (x : T) : χ n x * conj (χ n x) = 1 := by
  rw [← χ_sub, sub_self, χ_zero]
@[simp] lemma conj_χ (n : ℤ) (x : T) : conj (χ n x) * χ n x = 1 := by
  rw [mul_comm, χ_conj]
lemma χ_real (n : ℤ) (x : ℝ) :
    χ n (x : T) = Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  simpa only [χ, Complex.ofReal_one, div_one] using (AddCircle.fourier_coe_apply (T := 1) (n := n) (x := x))

lemma re_χ_le (n : ℤ) (x : T) : |(χ n x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_χ _ _)

lemma int_cont {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] {f : X → V} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma int_char (n : ℤ) : (∫ x, χ n x ∂H) = if n = 0 then 1 else 0 := by
  have he := congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
  simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, Pi.single_apply, eq_comm, χ, H] using he

lemma orthog (n m : ℤ) :
    (∫ x, χ n x * conj (χ m x) ∂H) = if n = m then 1 else 0 := by
  simp_rw [← χ_sub, int_char, sub_eq_zero]

lemma int_fourier {f : T → ℂ} (n : ℤ) :
    AddCircle.fourierCoeff f n = ∫ x, χ (-n) x * f x ∂H := by
  simp only [AddCircle.fourierCoeff, smul_eq_mul, χ, H]

lemma surj_mult {n : ℤ} (hne : n ≠ 0) : Function.Surjective (fun x : T => n • x) :=
  IsDivisibleBy.surjective_smul T ℤ hne

section Haar
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {μ : Measure G} {ν : Measure K} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma int_surjection (μ : Measure G) (ν : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    {b : G → K} (hb : Continuous b) (hadd : ∀ x y, b (x+y) = b x + b y)
    (hs : Function.Surjective b) {f : K → V} (hf : Continuous f) :
    (∫ x, f (b x) ∂μ) = ∫ y, f y ∂ν := by
  have h (z : K) : (∫ x, f (b x + z) ∂μ) = ∫ x, f (b x) ∂μ := by
    obtain ⟨w,rfl⟩ := hs z
    simp_rw [← hadd]
    exact integral_add_right_eq_self (μ := μ) (fun x => f (b x)) w
  have h' (x : G) : (∫ z, f (b x + z) ∂ν) = ∫ z, f z ∂ν := by
    simp_rw [add_comm (b x)]
    exact integral_add_right_eq_self (μ := ν) f (b x)
  have he : (∫ z, ∫ x, f (b x + z) ∂μ ∂ν) = ∫ x, ∫ z, f (b x + z) ∂ν ∂μ :=
    integral_integral_swap (int_cont (show Continuous
      (Function.uncurry (fun z x => f (b x + z))) from
        hf.comp ((hb.comp continuous_snd).add continuous_fst)))
  simpa only [h, h', integral_const, probReal_univ, one_smul] using he
end Haar

lemma int_mult {n : ℤ} (hne : n ≠ 0) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : T → V} (hf : Continuous f) : (∫ x, f (n • x) ∂H) = ∫ x, f x ∂H :=
  int_surjection H H (continuous_zsmul n) (fun x y => smul_add n x y) (surj_mult hne) hf

def poly (s : Finset ℤ) (c : ℤ → ℂ) (x : T) := ∑ n ∈ s, c n * χ n x

@[fun_prop] lemma cont_poly (s : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly s c) :=
  continuous_finsetSum s fun i _ => continuous_const.mul (cont_χ i)

lemma max_poly (s : Finset ℤ) (c : ℤ → ℂ) :
    ∃ x : T, ∀ y, ‖poly s c y‖ ≤ ‖poly s c x‖ := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (cont_poly s c).norm.continuousOn
  exact ⟨x, fun y => h (Set.mem_univ y)⟩

def Sid (E : Set ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E →
    ∀ c : ℤ → ℂ, ∃ x : T, ∑ n ∈ s, ‖c n‖ ≤ C * ‖poly s c x‖

def TestBound (E : Set ℤ) (v : ℤ → ℂ) (M : ℝ) : Prop :=
  ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E → ∀ (c : ℤ → ℂ) (b : ℝ), 0 ≤ b →
    (∀ x, ‖poly s c x‖ ≤ b) → ‖∑ n ∈ s, c n * v n‖ ≤ M * b

def Operates (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ u : ℤ → ℝ, (∃ f : T → ℂ, Integrable f H ∧ ∀ n ∈ E, AddCircle.fourierCoeff f n = u n) →
    ∃ g : T → ℂ, Integrable g H ∧ ∀ n ∈ E, AddCircle.fourierCoeff g n = F (u n)

lemma bound_coeff {E : Set ℤ} {g : T → ℂ} (hg : Integrable g H) {v : ℤ → ℂ}
    (hv : ∀ n ∈ E, AddCircle.fourierCoeff g n = v n) : TestBound E v (∫ x, ‖g x‖ ∂H) := by
  intro s hs c b hb h
  have he : (∑ n ∈ s, c n * v n) = ∫ x, g x * poly s c (-x) ∂H := by
    simp only [poly, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hi
      rw [← hv i (hs hi), int_fourier, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [χ_opp, χ_neg]
      ring
    · intro i _
      have hfi := (hg.fourier_smul (-i)).const_mul (c i)
      convert hfi using 1
      funext x
      change g x * (c i * χ i (-x)) = c i * (χ (-i) x * g x)
      rw [χ_opp, χ_neg]
      ring
  rw [he, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hg.norm.mul_const b)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end Green411
