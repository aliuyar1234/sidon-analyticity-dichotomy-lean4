module

public import Dichotomy.Riemann

/-! A function defined on an interval is represented by any total extension.
Only its values on the interval enter the operating hypothesis. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def ActsNear (E : Set ℤ) (δ : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ transforms E, (∀ n, (φ n).im = 0) →
    (∃ B : ℝ, 0 ≤ B ∧ B < δ ∧ ∀ n, ‖φ n‖ ≤ B) →
    (fun n => F (φ n).re) ∈ transforms E

lemma correct_finite {E : Set ℤ} {u : ℤ → ℂ} {f : T → ℂ} (hf : Integrable f H)
    (W : Finset ℤ) (h : ∀ n ∈ E, n ∉ W → AddCircle.fourierCoeff f n = u n) :
    ∃ g : T → ℂ, Integrable g H ∧ ∀ n ∈ E, AddCircle.fourierCoeff g n = u n := by
  let c (n : ℤ) := u n - AddCircle.fourierCoeff f n
  have hp := int_cont (μ := H) (cont_poly W c)
  refine ⟨f+poly W c,hf.add hp,?_⟩
  intro n hn
  rw [AddCircle.fourierCoeff_add hf hp,Pi.add_apply,coeff_poly]
  by_cases hw : n ∈ W
  · rw [ite_eq_left hw]
    unfold c
    ring
  · rw [ite_eq_right hw,add_zero,h n hn hw]

theorem ActsNear.global {E : Set ℤ} {F : ℝ → ℂ} {δ : ℝ} (hop : ActsNear E δ F)
    (hd : 0 < δ) : Operates E F := by
  intro u hu
  obtain ⟨f,hf,h⟩ := hu
  have hs := (Metric.tendsto_nhds.mp (riemann_lebesgue hf)) (δ/2) (by positivity)
  let W := (eventually_cofinite.mp hs).toFinset
  let v (n : ℤ) := if n ∈ W then (0:ℂ) else (u n:ℂ)
  obtain ⟨g,hg,hg'⟩ := correct_finite (E := E) (u := v) hf W (fun n hn hw => by
    simp [v,hw,h n hn])
  let φ (n : E) := v n
  have hφ : φ ∈ transforms E := ⟨g,hg,fun n => (hg' n n.property).symm⟩
  have hre (n : E) : (φ n).im = 0 := by unfold φ v; split <;> simp
  have hnorm (n : E) : ‖φ n‖ ≤ δ/2 := by
    by_cases hw : n.val ∈ W
    · simp [φ,v,hw]; positivity
    · have hh : dist (AddCircle.fourierCoeff f n.val) 0 < δ/2 := by
        by_contra hb
        exact hw ((Set.Finite.mem_toFinset _).mpr hb)
      rw [dist_zero_right,h _ n.property] at hh
      simpa only [φ,v,ite_eq_right hw] using hh.le
  obtain ⟨k,hk,hk'⟩ := hop φ hφ hre ⟨δ/2,by positivity,by linarith,hnorm⟩
  apply correct_finite hk W
  intro n hn hw
  have he := hk' ⟨n,hn⟩
  simpa [φ,v,hw] using he.symm

end Green411
