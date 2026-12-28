module

public import Dichotomy.Plane

/-! A logarithmic potential for repeated phase modulation. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def boltz (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (z : Plane) :=
  exp (t * (liftPoly P c z).re)
def avgExp (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :=
  ∫ z, boltz P c t z ∂H₂
def energy (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) := log (avgExp P c t)

@[fun_prop] lemma cont_boltz (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (boltz P c t) := by unfold boltz; fun_prop

@[fun_prop] lemma cont_modulator (n : ℤ) : Continuous (fun x => modulator x n) := by
  unfold modulator rot quad
  fun_prop

lemma cont_joint (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (Function.uncurry (fun x => boltz P (modulate c x) t)) := by
  change Continuous (fun p : Plane × Plane => exp (t * (liftPoly P (modulate c p.1) p.2).re))
  have hs : Continuous (fun p : Plane × Plane => liftPoly P (modulate c p.1) p.2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.mul ((cont_modulator i).comp continuous_fst)).mul
      ((cont_wave i).comp continuous_snd)
  exact (continuous_const.mul hs.re).rexp

lemma avgExp_pos (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : 0 < avgExp P c t :=
  int_positive (cont_boltz _ _ _) (fun _ => exp_pos _)

lemma cont_avgExp (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (fun x => avgExp P (modulate c x) t) :=
  cont_avg (cont_joint P c t)
lemma cont_energy (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (fun x => energy P (modulate c x) t) :=
  (cont_avgExp P c t).log (fun _ => (avgExp_pos _ _ _).ne')

lemma int_move {k : ℤ} (hk : k ∈ wings) (z : Plane) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, f (z + move k x) ∂H₂) = ∫ y, f y ∂H₂ := by
  have hs : Function.Surjective (fun x : Plane => k • x) := by
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := surj_mult (wing_ne hk) x
    obtain ⟨v,hv⟩ := surj_mult (wing_ne hk) y
    exact ⟨(u,v),Prod.ext hu hv⟩
  have hh := int_surjection H₂ H₂ (continuous_zsmul k) (fun x y => smul_add k x y) hs
    (f := fun u => f (z + (u + offset k))) (by fun_prop)
  rw [integral_add_right_eq_self (μ := H₂) (fun y => f (z+y)) (offset k),
    integral_add_left_eq_self] at hh
  exact hh

lemma boltz_step (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (x z : Plane) :
    boltz P (modulate c x) t z ≤ ∑ k ∈ wings, prob k *
      (boltz P c (t*mainWt) z * boltz P c (t*sideWt) (z+move k x)) := by
  unfold boltz
  rw [real_modulate]
  simp_rw [← exp_add]
  exact convexOn_exp.map_sum_le (w := prob) (p := fun k =>
    (t*mainWt)*(liftPoly P c z).re + (t*sideWt)*(liftPoly P c (z+move k x)).re)
    (fun k _ => (prob_pos k).le) prob_sum (fun _ _ => Set.mem_univ _)

lemma boltz_avg (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (z : Plane) :
    (∫ x, boltz P (modulate c x) t z ∂H₂) ≤ boltz P c (t*mainWt) z * avgExp P c (t*sideWt) := by
  have hu (k : ℤ) : Continuous (fun x => prob k *
      (boltz P c (t*mainWt) z * boltz P c (t*sideWt) (z+move k x))) := by
    unfold move
    fun_prop
  have hc : Continuous (fun x => boltz P (modulate c x) t z) :=
    (cont_joint P c t).comp (f := fun x => (x,z)) (continuous_id.prodMk continuous_const)
  refine (integral_mono (int_cont hc)
    (int_cont (continuous_finsetSum wings (fun k _ => hu k))) (fun x => boltz_step P c t x z)).trans_eq ?_
  rw [integral_finsetSum _ (fun k _ => int_cont (hu k))]
  conv_rhs => rw [← one_mul (boltz P c (t*mainWt) z * _),← prob_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [integral_const_mul,integral_const_mul,int_move hk z (cont_boltz _ _ _)]
  rfl

theorem energy_step (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    (∫ x, energy P (modulate c x) t ∂H₂) ≤ energy P c (t*mainWt) + energy P c (t*sideWt) := by
  unfold energy
  rw [← log_mul (avgExp_pos _ _ _).ne' (avgExp_pos _ _ _).ne']
  refine avg_log_le (cont_avgExp _ _ _) (fun _ => avgExp_pos _ _ _) ?_
  have hi : Integrable (Function.uncurry (fun x => boltz P (modulate c x) t)) (H₂.prod H₂) :=
    int_cont (cont_joint _ _ _)
  unfold avgExp
  rw [integral_integral_swap hi, ← integral_mul_const]
  exact integral_mono hi.integral_prod_right
    (int_cont (by fun_prop)) (boltz_avg P c t)

lemma initial_energy {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) {t : ℝ}
    (ht : 0 ≤ t) : energy P (fun n => w n) t ≤ log (part P w t) := by
  refine log_le_log (avgExp_pos _ _ _) ?_
  let f := boltz P (fun n => w n) t
  have hf : Continuous f := cont_boltz P (fun n => w n) t
  unfold avgExp H₂
  rw [integral_prod f (int_cont hf),integral_integral_swap (f := fun y r => f (y,r)) (int_cont hf)]
  apply avg_le_of_le
  · exact cont_avg (f := fun r y => f (y,r)) (hf.comp (f := Prod.swap) continuous_swap)
  intro r
  have he (y : T) : (liftPoly P (fun n => w n) (y,r)).re = angular P w r y := by
    simp [liftPoly,wave,Complex.re_sum,angular]
  simpa only [f,boltz,he] using angular_part hw r ht

end Green411
