module

public import Dichotomy.Endpoint

/-! Equivalence for the unital restriction algebra. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def BoundedData (E : Set ℤ) := {φ : E → ℂ | ∃ M : ℝ, ∀ n : E, ‖φ n‖ ≤ M}
def OnlyAnalyticB (E : Set ℤ) := ∀ F, ActsB E F → AnalyticOn ℝ F (Set.Icc (-1) 1)

variable {E : Set ℤ}

lemma stieltjes_sub (E : Set ℤ) : stieltjes E ⊆ BoundedData E := by
  rintro φ ⟨g,hg⟩
  let v (n : ℤ) := g (AddCircle.fourier (-n))
  have hv : (fun n : E => v n) ∈ stieltjes E := ⟨g,fun _ => rfl⟩
  obtain ⟨M,hM⟩ := mem_stieltjes.mp hv
  exact ⟨M,fun n => by rw [hg]; exact hM.pointwise n.property⟩

lemma Sid.bounded (hs : Sid E) : stieltjes E = BoundedData E := by
  classical
  refine Set.Subset.antisymm (stieltjes_sub E) ?_
  rintro φ ⟨M,hM⟩
  let v : ℤ → ℂ := Function.extend (Subtype.val : E → ℤ) φ 0
  have he (n : E) : v n = φ n := Subtype.val_injective.extend_apply _ _ _
  have hh (n : ℤ) (hn : n ∈ E) : ‖v n‖ ≤ max M 0 := by
    rw [show v n = φ ⟨n,hn⟩ from he ⟨n,hn⟩]
    exact (hM _).trans (le_max_left _ _)
  obtain ⟨C,_,hb⟩ := hs.test_bounded
  rw [← show (fun n : E => v n) = φ from funext he]
  exact mem_stieltjes.mpr ⟨_,hb v _ (le_max_right M 0) hh⟩

lemma B_exclusive (h : stieltjes E = BoundedData E) : ¬OnlyAnalyticB E := by
  have hop : ActsB E (fun x => ((|x|:ℝ):ℂ)) := by
    intro φ _ _ hr
    rw [h]
    exact ⟨1,fun n => by simpa using hr n⟩
  exact fun ha => nonanalytic_abs ((ha _ hop).analyticAt (Icc_mem_nhds (by norm_num) one_pos))

theorem B_dichotomy (E : Set ℤ) : stieltjes E = BoundedData E ∨ OnlyAnalyticB E := by
  by_cases hs : Sid E
  · exact Or.inl hs.bounded
  · exact Or.inr fun _ hop => hop.closed_interval hs

theorem iff_B_sidon (E : Set ℤ) : transforms E = CZero E ↔ stieltjes E = BoundedData E := by
  rw [← sid_iff_czero]
  refine ⟨Sid.bounded,?_⟩
  intro h
  by_contra hn
  exact B_exclusive h (fun _ hop => hop.closed_interval hn)

theorem iff_B_analytic (E : Set ℤ) : OnlyAnalytic E ↔ OnlyAnalyticB E := by
  constructor
  · intro ha
    exact (B_dichotomy E).resolve_left (fun hs => exclusive ((iff_B_sidon E).mpr hs) ha)
  · intro hb
    exact (exact_local E).resolve_left (fun hs => B_exclusive ((iff_B_sidon E).mp hs) hb)

end Green411
