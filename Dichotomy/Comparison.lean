module

public import Dichotomy.Positive
public import Mathlib.Tactic.Abel

/-! A common dominating density for every successful subproduct. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def geo (a : ℕ → ℤ) (s : Finset ℕ) (x : T) := ∏ i ∈ s, invCos (a i) x
def heavy (a : ℕ → ℤ) (s : Finset ℕ) (x : T) := (geo a s x)^2
@[fun_prop] lemma cont_geo (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (geo a s) :=
  continuous_finsetProd s (fun _ _ => cont_invCos _)
@[fun_prop] lemma cont_heavy (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (heavy a s) := by
  unfold heavy
  fun_prop
lemma geo_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < geo a s x :=
  prod_pos fun _ _ => invCos_pos _ _
lemma heavy_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < heavy a s x :=
  pow_pos (geo_pos _ _ _) _
lemma geo_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    geo a (insert i s) x = invCos (a i) x * geo a s x := prod_insert hi

lemma mixed_positive (a : ℕ → ℤ) {s t : Finset ℕ} (h : t ⊆ s) :
    PosKernel (fun z => active a t (z.1+z.2) * heavy a s (z.1-z.2)) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = ∅ := subset_empty.mp h
    simpa [ht,active,riesz,heavy,geo] using pos_one
  | @insert i s hi ih =>
    by_cases hit : i ∈ t
    · have hsub : t.erase i ⊆ s := fun j hj =>
        (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have hh := ((ih hsub).mixed (a i)).inv (a i)
      have he (z : Plane) :
          active a t (z.1+z.2) * heavy a (insert i s) (z.1-z.2) =
            active a (t.erase i) (z.1+z.2) * heavy a s (z.1-z.2) *
            lin (1/4) (a i) (z.1+z.2) * invCos (a i) (z.1-z.2) * invCos (a i) (z.1-z.2) := by
        have ha := active_insert a (notMem_erase i t) (z.1+z.2)
        rw [insert_erase hit] at ha
        rw [ha,heavy,geo_insert a hi,heavy]
        ring
      simp_rw [he]
      exact hh
    · have hsub := (subset_insert_iff_of_notMem hit).mp h
      have hh := ((ih hsub).inv (a i)).inv (a i)
      have he (z : Plane) :
          active a t (z.1+z.2) * heavy a (insert i s) (z.1-z.2) =
          active a t (z.1+z.2) * heavy a s (z.1-z.2) * invCos (a i) (z.1-z.2) *
            invCos (a i) (z.1-z.2) := by
        rw [heavy,geo_insert a hi,heavy]
        ring
      simp_rw [he]
      exact hh

def splitPair (z : Plane) : Plane := (z.1 + z.2,z.1 - z.2)

lemma int_splitPair {f : Plane → ℝ} (hf : Continuous f) :
    (∫ z, f (splitPair z) ∂H₂) = ∫ z, f z ∂H₂ := by
  refine int_surjection H₂ H₂ (b := splitPair) (by unfold splitPair; fun_prop) ?_ ?_ hf
  · intro x y
    ext <;> simp only [splitPair,Prod.fst_add,Prod.snd_add] <;> abel
  · rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := surj_mult (by norm_num : (2:ℤ) ≠ 0) (x+y)
    change (2:ℤ) • u = x + y at hu
    rw [two_smul] at hu
    refine ⟨(u,x-u),?_⟩
    change (u+(x-u),u-(x-u)) = (x,y)
    rw [add_sub_cancel,show u-(x-u) = u+u-x by abel,hu,add_sub_cancel_left]

lemma compare_moment (a : ℕ → ℤ) {s t : Finset ℕ} (h : t ⊆ s) (n : ℤ) :
    moment (active a t) n * mass (heavy a s) ≤ mass (active a t) * moment (heavy a s) n := by
  let A := active a t
  let B := heavy a s
  let f (z : Plane) := A z.1 * (B z.2 * cosi n z.2) - (A z.1 * cosi n z.1) * B z.2
  have ha := cont_active a t
  have hb := cont_heavy a s
  have hf : Continuous f := by unfold f A B; fun_prop
  have he (z : Plane) : f (splitPair z) =
      2 * (A (z.1+z.2) * B (z.1-z.2) * (sini n z.1 * sini n z.2)) := by
    simp only [f,splitPair,cosi_sub,cosi_add]
    ring
  have hp : 0 ≤ ∫ z, f z ∂H₂ := by
    rw [← int_splitPair hf]
    simp_rw [he,integral_const_mul]
    exact mul_nonneg (by norm_num) ((mixed_positive a h).pos (sini n) (cont_sini n))
  unfold f A B at hp
  rw [integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_prod_mul (active a t) (fun y => heavy a s y * cosi n y),
    integral_prod_mul (fun x => active a t x * cosi n x) (heavy a s)] at hp
  exact sub_nonneg.mp hp

theorem hit_heavy {a : ℕ → ℤ} {s : Finset ℕ} {n : ℤ} {δ : ℝ} (h : hit a δ n s) :
    δ/4 * mass (heavy a s) ≤ moment (heavy a s) n := by
  obtain ⟨t,ht,ht'⟩ := h
  have hb : 0 < mass (heavy a s) := int_positive (cont_heavy _ _) (heavy_pos _ _)
  apply le_of_mul_le_mul_left _ (active_mass a t)
  rw [← mul_assoc,mul_comm (mass (active a t))]
  exact (mul_le_mul_of_nonneg_right ht' hb.le).trans (compare_moment a ht n)

end Green411
