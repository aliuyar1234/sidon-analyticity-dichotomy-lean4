module

public import Dichotomy.Equivalence

/-! The Fourier Sidon dichotomy on the integers.
All statements below use the circle with normalized Haar measure.
The values of the operating function outside the specified interval are irrelevant.
The existential bound B encodes a strict bound on the supremum norm, even on the empty set. -/

public section
open MeasureTheory

namespace Green96

/-- The local formulation for a function given near zero. -/
theorem sidon_analyticity (E : Set ℤ) :
    {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
        Integrable f AddCircle.haarAddCircle ∧
        ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)} =
      {g : E → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)} ∨
      ∀ δ : ℝ, 0 < δ → ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
          Integrable f AddCircle.haarAddCircle ∧
          ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)},
          (∀ n, (φ n).im = 0) →
          (∃ B : ℝ, 0 ≤ B ∧ B < δ ∧ ∀ n, ‖φ n‖ ≤ B) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
            Integrable f AddCircle.haarAddCircle ∧
            ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)}) →
        AnalyticAt ℝ F 0 :=
  Green411.exact_local E

/-- The formulation with globally defined operators from Green's Problem 96. -/
theorem green_96 : ∀ E : Set ℤ,
    {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
        Integrable f AddCircle.haarAddCircle ∧
        ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)} =
      {g : E → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)} ∨
      ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
          Integrable f AddCircle.haarAddCircle ∧
          ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)},
          (∀ n, (φ n).im = 0) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
            Integrable f AddCircle.haarAddCircle ∧
            ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)}) →
        AnalyticAt ℝ F 0 :=
  Green411.exact_global

/-- The alternatives are exclusive. -/
theorem sidon_analyticity_exclusive (E : Set ℤ) :
    {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
        Integrable f AddCircle.haarAddCircle ∧
        ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)} =
      {g : E → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)} ↔
      ¬ (∀ δ : ℝ, 0 < δ → ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
          Integrable f AddCircle.haarAddCircle ∧
          ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)},
          (∀ n, (φ n).im = 0) →
          (∃ B : ℝ, 0 ≤ B ∧ B < δ ∧ ∀ n, ‖φ n‖ ≤ B) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
            Integrable f AddCircle.haarAddCircle ∧
            ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)}) →
        AnalyticAt ℝ F 0) :=
  Green411.iff_not_analytic E

/-- The equivalent Fourier coefficient inequality. -/
theorem sidon_characterization (E : Set ℤ) :
    (∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E →
        ∀ c : ℤ → ℂ, ∃ x : AddCircle (1 : ℝ),
          ∑ n ∈ s, ‖c n‖ ≤ C * ‖∑ n ∈ s, c n * AddCircle.fourier n x‖) ↔
    {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
        Integrable f AddCircle.haarAddCircle ∧
        ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)} =
      {g : E → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)} :=
  Green411.sid_iff_czero E

/-- The measure formulation, using the dual of the continuous functions. -/
theorem stieltjes_dichotomy (E : Set ℤ) :
    {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
        ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))} =
      {g : E → ℂ | ∃ M : ℝ, ∀ n : E, ‖g n‖ ≤ M} ∨
      ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
          ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))},
          (∀ n, (φ n).im = 0) → (∀ n, |(φ n).re| ≤ 1) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
            ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))}) →
        AnalyticOn ℝ F (Set.Icc (-1) 1) :=
  Green411.B_dichotomy E

/-- Equivalence of the two interpolation criteria. -/
theorem interpolation_equivalence (E : Set ℤ) :
    {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
        Integrable f AddCircle.haarAddCircle ∧
        ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)} =
      {g : E → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)} ↔
    {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
        ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))} =
      {g : E → ℂ | ∃ M : ℝ, ∀ n : E, ‖g n‖ ≤ M} :=
  Green411.iff_B_sidon E

/-- Equivalence of the analyticity assertions, including the endpoints for the unital algebra. -/
theorem analyticity_equivalence (E : Set ℤ) :
    (∀ δ : ℝ, 0 < δ → ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
          Integrable f AddCircle.haarAddCircle ∧
          ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)},
          (∀ n, (φ n).im = 0) →
          (∃ B : ℝ, 0 ≤ B ∧ B < δ ∧ ∀ n, ‖φ n‖ ≤ B) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ,
            Integrable f AddCircle.haarAddCircle ∧
            ∀ n : E, g n = AddCircle.fourierCoeff f (n : ℤ)}) →
        AnalyticAt ℝ F 0) ↔
      ∀ F : ℝ → ℂ,
        (∀ φ ∈ {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
          ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))},
          (∀ n, (φ n).im = 0) → (∀ n, |(φ n).re| ≤ 1) →
          (fun n => F (φ n).re) ∈ {g : E → ℂ | ∃ μ : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ,
            ∀ n : E, g n = μ (AddCircle.fourier (-(n : ℤ)))}) →
        AnalyticOn ℝ F (Set.Icc (-1) 1) :=
  Green411.iff_B_analytic E

end Green96

#print axioms Green96.sidon_analyticity
#print axioms Green96.green_96
#print axioms Green96.sidon_analyticity_exclusive
#print axioms Green96.sidon_characterization
#print axioms Green96.stieltjes_dichotomy
#print axioms Green96.interpolation_equivalence
#print axioms Green96.analyticity_equivalence
