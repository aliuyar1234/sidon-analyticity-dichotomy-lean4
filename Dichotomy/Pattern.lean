module

public import Dichotomy.Translate

/-! A finite pattern of shifts for each product length. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def digits := insert (0:ℤ) wings

lemma lift_norm (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    ‖liftPoly P c z‖ = ‖poly P c z.1‖ := by rw [lift_eq,norm_mul,norm_χ,mul_one]

lemma step_bound (P : Finset ℤ) (c : ℤ → ℂ) (x y : T) :
    ‖poly P (modulate c (x,0)) y‖ ≤ mainWt * ∑ k ∈ digits, ‖poly P c (y+k • x)‖ := by
  have he (k : ℤ) : ((y,0) + move k (x,0)).1 = y + k • x := by
    simp [move,offset]; split <;> simp
  rw [← lift_norm P (modulate c (x,0)) (y,0),modulate_translate]
  rw [digits,sum_insert (show 0 ∉ wings from fun h => wing_ne h rfl),zero_smul,add_zero,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos main_pos,lift_norm]
  · apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (flight_pos _),lift_norm,he]
    exact mul_le_mul_of_nonneg_right (flight_le k hk) (norm_nonneg _)

lemma separate (A : Finset ℤ) : ∃ d : ℤ, Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2*d)
    ((A ×ˢ digits : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  obtain ⟨N,hN⟩ := subset_box A
  let d : ℤ := 2*N+1
  refine ⟨d,?_⟩
  rintro ⟨a,b⟩ hp ⟨i,j⟩ hq h
  have ha : a ∈ box N := hN (mem_product.mp hp).1
  have hi : i ∈ box N := hN (mem_product.mp hq).1
  rw [box,mem_Icc] at ha hi
  change a+b*d = i+j*d at h
  have hh : b = j := by
    by_contra hn
    have hu : d ≤ |(b-j)*d| := by
      rw [abs_mul,abs_of_nonneg (by unfold d; omega : 0 ≤ d)]
      exact le_mul_of_one_le_left (by unfold d; omega) (Int.one_le_abs (sub_ne_zero.mpr hn))
    rw [sub_mul,show b*d - j*d = i-a by linarith] at hu
    have hlo : |i-a| ≤ 2*(N:ℤ) := abs_sub_le_iff.mpr ⟨by omega,by omega⟩
    unfold d at hu
    omega
  subst j
  have he : a = i := add_right_cancel h
  rw [he]

theorem pattern (k : ℕ) :
    ∃ A : Finset ℤ, ∀ x : T, ∃ v, Recover k v ∧
      ∀ (P : Finset ℤ) (c : ℤ → ℂ) (y : T),
      ‖poly P (fun n => c n * v n) y‖ ≤ mainWt^k * ∑ i ∈ A, ‖poly P c (y+i • x)‖ := by
  induction k with
  | zero =>
    exact ⟨{0},fun _ => ⟨_,recover_zero,by simp⟩⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨d,hd⟩ := separate A
    refine ⟨(A ×ˢ digits).image (fun p => p.1 + p.2*d),?_⟩
    intro x
    obtain ⟨v,hv,hv'⟩ := hA x
    let z : Plane := (d • x,0)
    refine ⟨_,hv.mul (recover_modulator z),?_⟩
    intro P c y
    have he : (fun n => c n * (v n * modulator z n)) = fun n => modulate c z n * v n := by
      funext n
      unfold modulate
      ring
    rw [he,sum_image hd,sum_product,pow_succ,mul_assoc]
    apply le_trans (hv' P (modulate c z) y)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg main_pos.le _)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    simpa only [add_smul,mul_smul,← add_assoc] using step_bound P c (d • x) (y+a • x)

end Green411
