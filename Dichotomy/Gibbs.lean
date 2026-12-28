module

public import Dichotomy.Reverse
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Derivatives and entropy of a tilted circle law. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def gibbs (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) : Law where
  f x := exp (t * field P w x) / part P w t
  cont := by fun_prop
  nn _ := div_nonneg (exp_pos _).le (part_pos _ _ _).le
  mass := by rw [integral_div]; exact div_self (part_pos P w t).ne'

lemma gibbs_pos (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) (x : T) : 0 < (gibbs P w t).f x :=
  div_pos (exp_pos _) (part_pos _ _ _)

def response (P : Finset ℤ) (w v : ℤ → ℝ) (t : ℝ) :=
  ∫ x, (gibbs P w t).f x * (t * field P v x) ∂H

lemma entropy_formula (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :
    (gibbs P w t).ent = response P w w t - log (part P w t) := by
  let μ := gibbs P w t
  have he (x : T) : log (μ.f x) = t * field P w x - log (part P w t) := by
    change log (exp (t * field P w x) / part P w t) = _
    rw [log_div (exp_pos _).ne' (part_pos _ _ _).ne',log_exp]
  change (∫ x, μ.f x * log (μ.f x) ∂H) = _
  simp_rw [he,mul_sub]
  rw [integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),integral_mul_const,
    μ.mass,one_mul]
  rfl

def ray (w v : ℤ → ℝ) (u : ℝ) (n : ℤ) := w n + u * v n
@[simp] lemma ray_zero (w v : ℤ → ℝ) : ray w v 0 = w := by ext; simp [ray]

lemma field_ray (P : Finset ℤ) (w v : ℤ → ℝ) (u : ℝ) (x : T) :
    field P (ray w v u) x = field P w x + u * field P v x := by
  simp only [field,ray,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

lemma der_log_part (P : Finset ℤ) (w v : ℤ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => log (part P (ray w v u) t)) (response P w v t) 0 := by
  let F (u : ℝ) (x : T) := exp (t * field P (ray w v u) x)
  let D (u : ℝ) (x : T) := F u x * (t * field P v x)
  have hc : Continuous (Function.uncurry D) := by
    simp only [D,F,field_ray]
    fun_prop
  have hd (x : T) (u : ℝ) : HasDerivAt (fun a => F a x) (D u x) u := by
    simp only [D,F,field_ray]
    simpa using ((((hasDerivAt_id' u).mul_const (field P v x)).const_add
      (field P w x)).const_mul t).exp
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  have hf (u : ℝ) : Continuous (F u) := by unfold F; fun_prop
  have hd0 : Continuous (D 0) := by unfold D; fun_prop
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := H)
    (F := F) (F' := D) (bound := fun _ => B) (x₀ := 0)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (int_cont (hf 0))
    hd0.aestronglyMeasurable
    (Eventually.of_forall fun x u hu => hB (u,x) ⟨hu,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x u _ => hd x u)).2
  change HasDerivAt (fun u => part P (ray w v u) t) _ _ at ht
  have hh := ht.log (part_pos _ _ _).ne'
  simp only [D,F,ray_zero] at hh
  unfold response
  simp only [gibbs,div_mul_eq_mul_div,integral_div]
  exact hh

def score (P : Finset ℤ) (m : ℕ) (w : ℤ → ℝ) := beta m * (∑ n ∈ P, w n) - potential P m w

lemma score_zero (P : Finset ℤ) (m : ℕ) : score P m 0 = 0 := by
  simp [score,potential,ladder,part,field]

lemma der_score (P : Finset ℤ) (m : ℕ) (w v : ℤ → ℝ) :
    HasDerivAt (fun u => score P m (ray w v u))
      (beta m * (∑ n ∈ P, v n) - ladder m (response P w v)) 0 := by
  have hh (n : ℤ) : HasDerivAt (fun u => ray w v u n) (v n) 0 := by
    simpa [ray] using (((hasDerivAt_id' (0:ℝ)).mul_const (v n)).const_add (w n))
  exact ((HasDerivAt.fun_sum (u := P) (A := fun n u => ray w v u n)
    (fun n _ => hh n)).const_mul (beta m)).fun_sub
    (HasDerivAt.fun_sum (u := range (m+1))
      (A := fun j u => level m j * log (part P (ray w v u) (scale m j)))
      (fun j _ => (der_log_part P w v (scale m j)).const_mul (level m j)))

lemma variational {P : Finset ℤ} {m : ℕ} {w v : ℤ → ℝ}
    (hm : ∀ u ∈ Set.Ioc (0:ℝ) 1, score P m (ray w v u) ≤ score P m w) :
    beta m * (∑ n ∈ P, v n) ≤ ladder m (response P w v) := by
  apply sub_nonpos.mp
  apply le_of_tendsto ((der_score P m w v).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  rw [slope_def_field,sub_zero,ray_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm u hu)) hu.1.le

end Green411
