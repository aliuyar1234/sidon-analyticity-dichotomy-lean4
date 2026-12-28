module

public import Dichotomy.Cutoff

/-! Riemann–Lebesgue on the normalized circle, by density in L¹. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ENNReal
namespace Green411

abbrev LOne := Lp ℂ 1 H

lemma int_LOne (f : LOne) : Integrable f H :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

def spectrum (f : LOne) := AddCircle.fourierCoeff (f : T → ℂ)

lemma spectrum_add (f g : LOne) : spectrum (f+g) = spectrum f + spectrum g := by
  rw [spectrum,AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add f g),
    AddCircle.fourierCoeff_add (int_LOne f) (int_LOne g)]
  rfl

lemma spectrum_scale (f : LOne) (c : ℂ) : spectrum (c • f) = c • spectrum f := by
  rw [spectrum,AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c f)]
  funext n
  exact AddCircle.fourierCoeff_const_smul _ _ _

lemma spectrum_sub (f g : LOne) : spectrum (f-g) = spectrum f - spectrum g := by
  rw [eq_sub_iff_add_eq,← spectrum_add,sub_add_cancel]

lemma spectrum_bound (f : LOne) (n : ℤ) : ‖spectrum f n‖ ≤ ‖f‖ := by
  rw [spectrum,int_fourier,L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

lemma eventual_zeros (g : LOne)
    (hg : g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourierLp 1 _ 1 _))) :
    ∀ᶠ n in cofinite, spectrum g n = 0 := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    filter_upwards [(Set.finite_singleton i).eventually_cofinite_notMem] with n hn
    rw [spectrum,AddCircle.fourierCoeff_congr_ae (AddCircle.coeFn_fourierLp 1 i),
      AddCircle.fourierCoeff_fourier]
    exact Pi.single_eq_of_ne hn _
  | zero =>
    filter_upwards with n
    rw [spectrum,AddCircle.fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 H)]
    simp [int_fourier]
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with n hn hn'
    rw [spectrum_add,Pi.add_apply,hn,hn',zero_add]
  | smul c f _ hf =>
    filter_upwards [hf] with n hn
    rw [spectrum_scale,Pi.smul_apply,hn,smul_zero]

lemma vanish_LOne (f : LOne) : Tendsto (spectrum f) cofinite (𝓝 0) := by
  have hh : f ∈ closure ((Submodule.span ℂ (Set.range (@AddCircle.fourierLp 1 _ 1 _))) :
      Set LOne) := by
    rw [← Submodule.topologicalClosure_coe,AddCircle.span_fourierLp_closure_eq_top (by simp)]
    exact Submodule.mem_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hh ε hε
  filter_upwards [eventual_zeros _ hg] with n hn
  rw [dist_zero_right]
  rw [dist_eq_norm] at h
  have h' := (spectrum_bound (f-g) n).trans_lt h
  rwa [spectrum_sub,Pi.sub_apply,hn,sub_zero] at h'

theorem riemann_lebesgue {f : T → ℂ} (hf : Integrable f H) :
    Tendsto (AddCircle.fourierCoeff f) cofinite (𝓝 0) := by
  rw [← AddCircle.fourierCoeff_congr_ae hf.coeFn_toL1]
  exact vanish_LOne _

def transforms (E : Set ℤ) : Set (E → ℂ) :=
  {v | ∃ f : T → ℂ, Integrable f H ∧ ∀ n : E, v n = AddCircle.fourierCoeff f n.val}

def CZero (E : Set ℤ) : Set (E → ℂ) := {v | Tendsto v cofinite (𝓝 0)}

theorem transforms_sub (E : Set ℤ) : transforms E ⊆ CZero E := by
  rintro v ⟨f,hf,h⟩
  have he : v = AddCircle.fourierCoeff f ∘ (Subtype.val : E → ℤ) := funext h
  rw [he]
  exact (riemann_lebesgue hf).comp Subtype.val_injective.tendsto_cofinite

end Green411
