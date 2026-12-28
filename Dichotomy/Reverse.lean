module

public import Dichotomy.Potential

/-! Recovering the mass from a weak growth bound. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def sheet (P : Finset ℤ) (x : Plane) := (kernel P).f x.1 * rotor.f x.2

@[fun_prop] lemma cont_sheet (P : Finset ℤ) : Continuous (sheet P) := by
  unfold sheet
  fun_prop

lemma sheet_mass (P : Finset ℤ) : (∫ x, sheet P x ∂H₂) = 1 := by
  rw [sheet_def,integral_prod_mul (kernel P).f rotor.f,Law.mass,Law.mass,one_mul]
  where sheet_def : sheet P = fun x => (kernel P).f x.1 * rotor.f x.2 := rfl

lemma sheet_int (P : Finset ℤ) (n : ℤ) :
    (∫ x, (sheet P x : ℂ) * wave n x ∂H₂) = (kernel P).cf n * (1/2) := by
  rw [← rotor_cf]
  unfold Law.cf
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sheet,wave,Complex.ofReal_mul]
  ring

lemma sheet_average (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    (∫ x, (sheet P x:ℂ) * liftPoly P c (z+x) ∂H₂) =
      poly P (fun n => c n * (kernel P).cf n) z.1 * χ 1 z.2 / 2 := by
  simp only [liftPoly,Finset.mul_sum,poly,Finset.sum_mul,Finset.sum_div]
  rw [integral_finsetSum _ (fun n _ => int_cont (by fun_prop))]
  apply sum_congr rfl
  intro n _
  have he (x : Plane) :
      (sheet P x:ℂ) * (c n * wave n (z+x)) = (c n * wave n z)*((sheet P x:ℂ)*wave n x) := by
    rw [wave_add]
    ring
  simp_rw [he,integral_const_mul,sheet_int]
  rw [wave]
  ring

lemma align (z : ℂ) : z * χ 1 (argPoint (-z.arg)) = (‖z‖ : ℂ) := by
  rw [χ_argPoint,Int.cast_one,one_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mpr (Complex.norm_mul_exp_arg_mul_I z).symm

lemma energy_lower (P : Finset ℤ) (c : ℤ → ℂ) (y : T) :
    ‖poly P (fun n => c n * (kernel P).cf n) y‖ / 2 ≤ dim P + log 2 + energy P c 1 := by
  let a := poly P (fun n => c n * (kernel P).cf n) y
  let z : Plane := (y,argPoint (-a.arg))
  have hi : (∫ x, sheet P x * (liftPoly P c (z+x)).re ∂H₂) = ‖a‖/2 := by
    have hh := congrArg Complex.re (sheet_average P c z)
    have hcont : Continuous (fun x => (sheet P x : ℂ)*liftPoly P c (z+x)) := by fun_prop
    have hr : (∫ x, ((sheet P x:ℂ)*liftPoly P c (z+x)).re ∂H₂) =
        (∫ x, (sheet P x:ℂ)*liftPoly P c (z+x) ∂H₂).re := integral_re (int_cont hcont)
    rw [← hr] at hh
    change _ = (a * χ 1 (argPoint (-a.arg)) / 2).re at hh
    rw [align, Complex.div_ofNat_re,Complex.ofReal_re] at hh
    simpa using hh
  have hh := exp_avg_le (μ := H₂) (f := fun x => (liftPoly P c (z+x)).re) (by fun_prop)
    (cont_sheet P) (fun x => mul_nonneg ((kernel P).nn _) (rotor.nn _)) (sheet_mass P)
    (B := exp (dim P)*2)
    (fun x => mul_le_mul (kernel_bound P _) (rotor_bound _) (rotor.nn _) (exp_pos _).le)
  rw [hi,integral_add_left_eq_self (μ := H₂) (fun u => exp (liftPoly P c u).re) z] at hh
  apply exp_le_exp.mp
  rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2),energy,exp_log (avgExp_pos _ _ _)]
  simpa only [avgExp,boltz,one_mul] using hh

def beta (m : ℕ) := 1 / (8 * exp (loss * m))

lemma beta_pos (m : ℕ) : 0 < beta m := by unfold beta; positivity

theorem potential_lower {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n)
    {E : Set ℤ} (hP : (P : Set ℤ) ⊆ E) {m : ℕ} (hr : Rate E m γ₀) :
    2 * beta m * (∑ n ∈ P, w n) ≤ dim P + log 2 + potential P m w := by
  obtain ⟨v,hv,he⟩ := potential_upper m hw
  obtain ⟨d,hd,hvd⟩ := hv.test hr
  let c (n : ℤ) := (w n:ℂ) * v n
  let b (n : ℤ) := c n * (kernel P).cf n
  obtain ⟨y,hy⟩ := max_poly P b
  have hh : (∑ n ∈ P, w n) * (1/2) ≤ exp (loss*m) * ‖poly P b y‖ := by
    refine le_trans ?_ (hd P hP b _ (norm_nonneg _) hy)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum,Finset.sum_mul]
    apply sum_le_sum
    intro n hn
    rw [show b n * d n = (w n:ℂ) * (kernel P).cf n from by
      unfold b c
      calc
        _ = (w n:ℂ) * (kernel P).cf n * (v n * d n) := by ring
        _ = _ := by rw [hvd,mul_one]]
    simpa using mul_le_mul_of_nonneg_left (kernel_real hn) (hw n hn)
  have hlo : 2 * beta m * (∑ n ∈ P, w n) ≤ ‖poly P b y‖ / 2 := by
    unfold beta
    field_simp
    linarith
  exact hlo.trans ((energy_lower P c y).trans (add_le_add_right he _))

end Green411
