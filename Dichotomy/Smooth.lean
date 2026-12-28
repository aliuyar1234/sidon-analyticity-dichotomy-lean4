module

public import Dichotomy.Gaussian

/-! The row kernels are bounded convolutions of functions of norm at most two. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def unitRow (A : Finset ℤ) (x : T) := raw A x / (A.card : ℂ)
@[fun_prop] lemma cont_unitRow (A : Finset ℤ) : Continuous (unitRow A) := by
  unfold unitRow
  fun_prop

lemma norm_unitRow (A : Finset ℤ) (x : T) : ‖unitRow A x‖ ≤ 1 := by
  have hh : ‖raw A x‖ ≤ (A.card:ℝ) := by
    simpa [raw] using norm_sum_le A (fun i => χ i x)
  rw [unitRow,norm_div,Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos A.card with he|he
  · simp [he]
  · exact (div_le_one (by exact_mod_cast he)).mpr hh

lemma mean_unitRow {A : Finset ℤ} (ha : 0 < A.card) :
    (∫ x, ‖unitRow A x‖ ∂H) ≤ 1 / √(A.card:ℝ) := by
  let c := ∫ x, ‖raw A x‖ ∂H
  have he (x : T) : 2*c*‖raw A x‖ - c^2 ≤ ‖raw A x‖^2 := by
    nlinarith only [sq_nonneg (‖raw A x‖-c)]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => 2*c*‖raw A x‖ - c^2) by fun_prop))
    (int_cont (show Continuous (fun x => ‖raw A x‖^2) by fun_prop)) he
  rw [integral_sub (int_cont (by fun_prop)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,raw_square] at hh
  have hsq : c^2 ≤ (A.card:ℝ) := by unfold c at *; linarith
  have hp : (0:ℝ) < A.card := by exact_mod_cast ha
  simp only [unitRow,norm_div,Complex.norm_natCast,integral_div]
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hsq) (sqrt_nonneg _)).trans_eq
    (by rw [← sq,sq_sqrt hp.le])

namespace Rows
variable {E : Set ℤ} {m : ℕ} (D : Rows E m)
def X (i : ℤ) := unitRow (D.row i)
def Y (i : ℤ) (x : T) := (∑ b ∈ D.row i, χ b x / D.ν.cf b) / m

@[fun_prop] lemma cont_X (i : ℤ) : Continuous (D.X i) := cont_unitRow _
@[fun_prop] lemma cont_Y (i : ℤ) : Continuous (D.Y i) := by unfold Y; fun_prop

lemma cf_low {i b : ℤ} (hi : i ∈ D.centers) (hb : b ∈ D.row i) :
    1/2 ≤ ‖D.ν.cf b‖ := (D.smooth i hi b hb).trans (Complex.re_le_norm _)

lemma Y_bound (hm : 0 < m) {i : ℤ} (hi : i ∈ D.centers) (x : T) :
    ‖D.Y i x‖ ≤ 2 := by
  rw [Y,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hm)]
  apply (norm_sum_le _ _).trans
  have he (b : ℤ) (hb : b ∈ D.row i) : ‖χ b x / D.ν.cf b‖ ≤ 2 := by
    have hh := D.cf_low hi hb
    rw [norm_div,norm_χ]
    exact (one_div_le (by linarith : 0 < ‖D.ν.cf b‖) (by norm_num)).mpr hh
  simpa [D.size i hi,mul_comm] using sum_le_sum he

lemma smooth_X {i : ℤ} (hi : i ∈ D.centers) (y : T) :
    (∫ x, (D.ν.f x:ℂ) * D.Y i (y+x) ∂H) = D.X i y := by
  unfold X Y unitRow raw
  simp only [mul_div_assoc',Finset.mul_sum,integral_div]
  rw [D.size i hi,integral_finsetSum _ (fun b _ => int_cont (by fun_prop))]
  congr 1
  apply sum_congr rfl
  intro b hb
  have hn : D.ν.cf b ≠ 0 := norm_ne_zero_iff.mp
    (by linarith [D.cf_low hi hb] : ‖D.ν.cf b‖ ≠ 0)
  have he (x : T) : (D.ν.f x:ℂ) * χ b (y+x) = χ b y * ((D.ν.f x:ℂ) * χ b x) := by
    rw [χ_plus]; ring
  simp_rw [integral_div,he,integral_const_mul]
  exact mul_div_cancel_right₀ _ hn

def cross (x : T) (z : Plane) := ∑ i ∈ D.centers, D.X i z.1 * conj (D.X i z.2) * χ i x
def major (x : T) (z : Plane) := ∑ i ∈ D.centers, D.Y i z.1 * conj (D.Y i z.2) * χ i x
def pairLaw (z : Plane) := D.ν.f z.1 * D.ν.f z.2

@[fun_prop] lemma cont_pairLaw : Continuous D.pairLaw := by unfold pairLaw; fun_prop
@[fun_prop] lemma cont_major (x : T) : Continuous (D.major x) := by unfold major; fun_prop
lemma cont_major_joint : Continuous (Function.uncurry D.major) := by
  change Continuous (fun z : T × Plane => D.major z.1 z.2)
  unfold major
  fun_prop

lemma pair_mass : (∫ z, D.pairLaw z ∂H₂) = 1 := by
  unfold pairLaw
  rw [integral_prod_mul D.ν.f D.ν.f,D.ν.mass,one_mul]

lemma major_average (x : T) (z : Plane) :
    (∫ u, (D.pairLaw u:ℂ) * D.major x (z+u) ∂H₂) = D.cross x z := by
  unfold major cross
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
  apply sum_congr rfl
  intro i hi
  let f (y v : T) := (D.ν.f v:ℂ) * D.Y i (y+v)
  have he (u : Plane) : (D.pairLaw u:ℂ) *
      (D.Y i (z+u).1 * conj (D.Y i (z+u).2) * χ i x) =
      (f z.1 u.1 * conj (f z.2 u.2)) * χ i x := by
    simp only [pairLaw,Complex.ofReal_mul,Prod.fst_add,Prod.snd_add,f,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_mul_const,integral_prod_mul (f z.1) (fun u => conj (f z.2 u)),integral_conj]
  unfold f
  rw [D.smooth_X hi,D.smooth_X hi]

end Rows
end Green411
