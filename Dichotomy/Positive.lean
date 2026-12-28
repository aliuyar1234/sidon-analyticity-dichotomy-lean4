module

public import Dichotomy.Mixture
public import Dichotomy.Plane

/-! Positive integral kernels for comparing two different products. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

structure PosKernel (K : Plane → ℝ) : Prop where
  cont : Continuous K
  pos : ∀ f : T → ℝ, Continuous f → 0 ≤ ∫ z, K z * (f z.1 * f z.2) ∂H₂

variable {K L : Plane → ℝ}

lemma pos_one : PosKernel (fun _ => 1) := by
  refine ⟨continuous_const,?_⟩
  intro f _
  simp only [one_mul]
  rw [integral_prod_mul f f]
  exact mul_self_nonneg _

lemma PosKernel.add (h : PosKernel K) (h' : PosKernel L) :
    PosKernel (fun z => K z + L z) := by
  refine ⟨h.cont.add h'.cont,?_⟩
  intro f hf
  have hc := h.cont
  have hd := h'.cont
  simp_rw [add_mul]
  rw [integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop))]
  exact add_nonneg (h.pos _ hf) (h'.pos _ hf)

lemma PosKernel.const (h : PosKernel K) {a : ℝ} (ha : 0 ≤ a) :
    PosKernel (fun z => a * K z) := by
  refine ⟨continuous_const.mul h.cont,?_⟩
  intro f hf
  simp_rw [mul_assoc,integral_const_mul]
  exact mul_nonneg ha (h.pos _ hf)

lemma PosKernel.pair (h : PosKernel K) {g : T → ℝ} (hg : Continuous g) :
    PosKernel (fun z => K z * (g z.1 * g z.2)) := by
  have hc := h.cont
  refine ⟨by fun_prop,?_⟩
  intro f hf
  have he (z : Plane) : K z * (g z.1 * g z.2) * (f z.1 * f z.2) =
      K z * ((g z.1 * f z.1) * (g z.2 * f z.2)) := by ring
  simp_rw [he]
  exact h.pos (fun x => g x * f x) (hg.fun_mul hf)

def stepCos (n : ℤ) (x : T) := (1/4:ℝ) * cosi n x
def invCos (n : ℤ) (x : T) := (1 - stepCos n x)⁻¹

@[fun_prop] lemma cont_stepCos (n : ℤ) : Continuous (stepCos n) := by unfold stepCos; fun_prop

lemma step_abs (n : ℤ) (x : T) : |stepCos n x| ≤ 1/4 := by
  rw [stepCos,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  exact mul_le_of_le_one_right (by norm_num) (cosi_bound _ _)

lemma step_lt (n : ℤ) (x : T) : stepCos n x < 1 :=
  lt_of_le_of_lt ((le_abs_self _).trans (step_abs n x)) (by norm_num)

lemma invCos_pos (n : ℤ) (x : T) : 0 < invCos n x := inv_pos.mpr (sub_pos.mpr (step_lt _ _))
@[fun_prop] lemma cont_invCos (n : ℤ) : Continuous (invCos n) :=
  (continuous_const.sub (cont_stepCos n)).inv₀ (fun x => (sub_pos.mpr (step_lt n x)).ne')

lemma PosKernel.step (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * stepCos n (z.1-z.2)) := by
  have he : (fun z => K z * stepCos n (z.1-z.2)) = fun z =>
      (1/4:ℝ) * (K z * (cosi n z.1 * cosi n z.2) + K z * (sini n z.1 * sini n z.2)) := by
    funext z
    rw [stepCos,cosi_sub]
    ring
  rw [he]
  exact ((h.pair (cont_cosi n)).add (h.pair (cont_sini n))).const (by norm_num)

lemma PosKernel.stepPow (h : PosKernel K) (n : ℤ) (k : ℕ) :
    PosKernel (fun z => K z * stepCos n (z.1-z.2)^k) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ,mul_assoc] using ih.step n

lemma PosKernel.inv (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * invCos n (z.1-z.2)) := by
  have hc := h.cont
  refine ⟨by fun_prop,?_⟩
  intro f hf
  let G (z : Plane) := K z * (f z.1 * f z.2)
  let A (k : ℕ) (z : Plane) := stepCos n (z.1-z.2)^k * G z
  have hg : Continuous G := by unfold G; fun_prop
  have ha (k : ℕ) : Continuous (A k) := by unfold A; fun_prop
  have hab (k : ℕ) (z : Plane) : ‖A k z‖ ≤ (1/4:ℝ)^k * ‖G z‖ := by
    rw [show A k z = _ from rfl, norm_mul,norm_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (step_abs _ _) _) (norm_nonneg _)
  have hs : Summable (fun k => ∫ z, ‖A k z‖ ∂H₂) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right
        (∫ z, ‖G z‖ ∂H₂))
    intro k
    rw [← integral_const_mul]
    exact integral_mono (int_cont (ha k).norm) (int_cont (by fun_prop)) (hab k)
  have ht := hasSum_integral_of_summable_integral_norm (fun k => int_cont (ha k)) hs
  have he (z : Plane) : (∑' k, A k z) = K z * invCos n (z.1-z.2) * (f z.1 * f z.2) := by
    have hh : ‖stepCos n (z.1-z.2)‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (step_abs _ _) (by norm_num)
    rw [((hasSum_geometric_of_norm_lt_one hh).mul_right (G z)).tsum_eq]
    unfold invCos G
    ring
  simp_rw [he] at ht
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro k
  have he' (z : Plane) : A k z = K z * stepCos n (z.1-z.2)^k * (f z.1 * f z.2) := by
    unfold A G
    ring
  simp_rw [he']
  exact (h.stepPow n k).pos _ hf

lemma PosKernel.mixed (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * lin (1/4) n (z.1+z.2) * invCos n (z.1-z.2)) := by
  have he : (fun z => K z * lin (1/4) n (z.1+z.2) * invCos n (z.1-z.2)) =
      (fun z => K z + 1/2 * (K z * invCos n (z.1-z.2) * (cosi n z.1 * cosi n z.2))) := by
    funext z
    have hh : 1 - stepCos n (z.1-z.2) ≠ 0 := (sub_pos.mpr (step_lt _ _)).ne'
    rw [invCos]
    field_simp
    simp only [lin,stepCos,cosi_add,cosi_sub]
    ring
  rw [he]
  exact h.add (((h.inv n).pair (cont_cosi n)).const (by norm_num))

end Green411
