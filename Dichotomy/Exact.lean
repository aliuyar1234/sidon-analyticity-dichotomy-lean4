module

public import Dichotomy.Dichotomy
public import Dichotomy.CZero
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Equivalence and exclusivity, including the case of finite sets. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def OnlyAnalytic (E : Set ℤ) := ∀ δ : ℝ, 0 < δ → ∀ F, ActsNear E δ F → AnalyticAt ℝ F 0

def Acts (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ transforms E, (∀ n, (φ n).im = 0) → (fun n => F (φ n).re) ∈ transforms E

lemma acts_abs {E : Set ℤ} (h : transforms E = CZero E) : Acts E (fun x => ((|x|:ℝ):ℂ)) := by
  intro φ hφ _
  rw [h] at hφ ⊢
  have ht : Tendsto φ cofinite (𝓝 0) := hφ
  have hc : Continuous (fun z : ℂ => ((|z.re|:ℝ):ℂ)) := by fun_prop
  simpa only [CZero,Set.mem_ofPred,Function.comp_def,Complex.zero_re,abs_zero,Complex.ofReal_zero]
    using (hc.tendsto 0).comp ht

lemma nonanalytic_abs : ¬AnalyticAt ℝ (fun x : ℝ => ((|x|:ℝ):ℂ)) 0 := by
  intro h
  exact not_differentiableAt_abs_zero (Complex.reCLM.differentiableAt.comp 0 h.differentiableAt)

lemma exclusive {E : Set ℤ} (h : transforms E = CZero E) : ¬OnlyAnalytic E := by
  intro he
  exact nonanalytic_abs (he 1 one_pos _ (fun φ hφ hr _ => acts_abs h φ hφ hr))

theorem exact_local (E : Set ℤ) : transforms E = CZero E ∨ OnlyAnalytic E := by
  rcases dichotomy E with h|h
  · exact Or.inl h.czero
  · exact Or.inr fun _ hd _ hop => h _ (hop.global hd)

theorem exact_global (E : Set ℤ) : transforms E = CZero E ∨
    ∀ F, Acts E F → AnalyticAt ℝ F 0 := by
  rcases exact_local E with h|h
  · exact Or.inl h
  · exact Or.inr fun F hop => h 1 one_pos F (fun φ hφ hr _ => hop φ hφ hr)

theorem sid_iff_czero (E : Set ℤ) : Sid E ↔ transforms E = CZero E := by
  refine ⟨Sid.czero,?_⟩
  intro h
  rcases dichotomy E with hs|ha
  · exact hs
  · exact (exclusive h (fun _ hd _ hop => ha _ (hop.global hd))).elim

theorem iff_not_analytic (E : Set ℤ) : transforms E = CZero E ↔ ¬OnlyAnalytic E := by
  exact ⟨exclusive,fun h => (exact_local E).resolve_right h⟩

end Green411
