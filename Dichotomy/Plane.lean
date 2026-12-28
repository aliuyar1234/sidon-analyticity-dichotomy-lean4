module

public import Dichotomy.Quadratic
public import Dichotomy.Kernel
public import Dichotomy.Moments

/-! Quadratic modulation as a convex combination of two translates. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

abbrev Plane := T × T
abbrev H₂ : Measure Plane := H.prod H
def wave (n : ℤ) (x : Plane) := χ n x.1 * χ 1 x.2
@[fun_prop] lemma cont_wave (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop
@[simp] lemma norm_wave (n : ℤ) (x : Plane) : ‖wave n x‖ = 1 := by simp [wave]
@[simp] lemma wave_zero (n : ℤ) : wave n 0 = 1 := by simp [wave]
@[simp] lemma wave_neg (n : ℤ) (x : Plane) : wave n (-x) = conj (wave n x) := by
  simp [wave]
lemma wave_add (n : ℤ) (x y : Plane) : wave n (x+y) = wave n x * wave n y := by
  simp only [wave,Prod.fst_add,Prod.snd_add,χ_plus]
  ring

def liftPoly (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) := ∑ n ∈ P, c n * wave n z
@[fun_prop] lemma cont_liftPoly (P : Finset ℤ) (c : ℤ → ℂ) : Continuous (liftPoly P c) :=
  continuous_finsetSum _ fun _ _ => by fun_prop
lemma lift_eq (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    liftPoly P c z = poly P c z.1 * χ 1 z.2 := by
  simp only [liftPoly,wave,poly,Finset.sum_mul,mul_assoc]

def modulator (x : Plane) (n : ℤ) := rot (wave n x).re
def modulate (c : ℤ → ℂ) (x : Plane) (n : ℤ) := c n * modulator x n

lemma recover_modulator (x : Plane) : Recover 1 (modulator x) :=
  recover_rot (TestBound.real_char x.1 x.2)

def wings : Finset ℤ := {1,-1,2,-2}
def flight (k : ℤ) : ℝ := if k = 1 ∨ k = -1 then η/2 else η^2/8
def offset (k : ℤ) : Plane :=
  if k = 1 ∨ k = -1 then (0,argPoint (π/2)) else (0,argPoint π)
def move (k : ℤ) (x : Plane) := k • x + offset k

lemma wing_ne {k : ℤ} (hk : k ∈ wings) : k ≠ 0 := by
  simp only [wings,mem_insert,mem_singleton] at hk
  omega
lemma flight_pos (k : ℤ) : 0 < flight k := by unfold flight; split <;> have := η_pos <;> positivity
lemma flight_sum : ∑ k ∈ wings, flight k = sideWt := by
  norm_num [wings,flight,sideWt,η]
lemma flight_le (k : ℤ) (hk : k ∈ wings) : flight k ≤ mainWt := by
  apply le_trans _ side_le_main
  rw [← flight_sum]
  exact single_le_sum (fun i _ => (flight_pos i).le) hk

lemma rot_formula (z : ℂ) (hz : ‖z‖ = 1) :
    rot z.re = (mainWt : ℂ) + ((η:ℂ)/2 * (z*Complex.I) + ((η:ℂ)/2 * (conj z*Complex.I) +
      ((η:ℂ)^2/8 * (z*z*(-1)) + (η:ℂ)^2/8 * (conj z * conj z * (-1))))) := by
  have he : z * conj z = 1 := by simp [Complex.mul_conj',hz]
  unfold rot quad mainWt
  rw [Complex.re_eq_add_conj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (norm := ring) (-((η:ℂ)^2)/4) * he

lemma wave_move (n : ℤ) (x : Plane) :
    modulator x n = (mainWt:ℂ) + ∑ k ∈ wings, (flight k:ℂ) * wave n (move k x) := by
  rw [modulator,rot_formula _ (norm_wave _ _)]
  have he : wave n (0,argPoint (π/2)) = Complex.I := by
    simp [wave,χ_argPoint,Complex.exp_pi_div_two_mul_I]
  have he' : wave n (0,argPoint π) = -1 := by simp [wave,χ_argPoint,Complex.exp_pi_mul_I]
  have hd : (2:ℤ) • x = x + x := two_smul ℤ x
  simp [wings,flight,move,offset,neg_smul,hd,wave_add,he,he']

theorem modulate_translate (P : Finset ℤ) (c : ℤ → ℂ) (x z : Plane) :
    liftPoly P (modulate c x) z = (mainWt:ℂ) * liftPoly P c z +
      ∑ k ∈ wings, (flight k:ℂ) * liftPoly P c (z + move k x) := by
  unfold liftPoly
  simp only [modulate,wave_move,wave_add,Finset.mul_sum]
  rw [sum_comm (s := wings) (t := P),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    ring

def prob (k : ℤ) := flight k / sideWt
lemma prob_pos (k : ℤ) : 0 < prob k := div_pos (flight_pos k) side_pos
lemma prob_sum : ∑ k ∈ wings, prob k = 1 := by
  unfold prob
  rw [← Finset.sum_div,flight_sum,div_self side_pos.ne']

lemma real_modulate (P : Finset ℤ) (c : ℤ → ℂ) (x z : Plane) (t : ℝ) :
    t * (liftPoly P (modulate c x) z).re = ∑ k ∈ wings, prob k *
      ((t*mainWt) * (liftPoly P c z).re + (t*sideWt) * (liftPoly P c (z+move k x)).re) := by
  rw [modulate_translate,Complex.add_re,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [mul_add, sum_add_distrib,← Finset.sum_mul,prob_sum,one_mul]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    unfold prob
    have := side_pos
    field_simp

end Green411
