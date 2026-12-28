module

public import Dichotomy.Decay

/-! A bad operating function would give a sequence of small exponential norms. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators Real
namespace Green411

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)
@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

def Rate (E : Set ℤ) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ u : ℤ → ℝ, RealTest u m → TestBound E (fun n => phase (u n)) (Real.exp (γ*m))

def Slow (E : Set ℤ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Rate E m γ

variable {E : Set ℤ} {F : ℝ → ℂ} {M δ a : ℝ}

lemma RealTest.scale {u : ℤ → ℝ} (h : RealTest u M) (b : ℝ) :
    RealTest (fun i => b*u i) (|b| * M) := by
  simpa [RealTest] using TestBound.scaled h (b : ℂ)

lemma RealTest.unit_div {u : ℤ → ℝ} {k : ℤ} (h : RealTest u k.natAbs) (hk : k ≠ 0) :
    RealTest (fun i => u i / (k:ℝ)) 1 := by
  have hn := Int.natAbs_ne_zero.mpr hk
  have hh := h.scale (k:ℝ)⁻¹
  rw [abs_inv, abs_cast_eq, inv_mul_cancel₀ (by exact_mod_cast hn)] at hh
  simpa only [div_eq_mul_inv, mul_comm (k:ℝ)⁻¹] using hh

lemma shifted_coeff (g : C(T,ℂ)) (k : ℤ) (x : T) :
    (∫ t, χ (-k) t * g (t + x) ∂H) = χ k x * AddCircle.fourierCoeff g k := by
  rw [int_fourier,
    ← integral_add_right_eq_self (μ := H) (fun t => χ (-k) t * g t) x,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [χ_plus, χ_neg, χ_neg]
  linear_combination (norm := ring) -(conj (χ k t) * g (t + x)) * χ_conj k x

lemma phase_coeff_bound (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M)
    (ha : 0 < a) (ha' : a * Real.exp 1 ≤ δ)
    (g : C(T,ℂ)) (hg : ∀ t, g t = F (a * (χ 1 t).im))
    (k : ℤ) (hk : k ≠ 0) (u : ℤ → ℝ) (hu : RealTest u k.natAbs) :
    TestBound E (fun i => phase (u i) * AddCircle.fourierCoeff g k) M := by
  intro s hs c b hb hc
  let ψ (i : ℤ) := argPoint (u i / (k:ℝ))
  have hi (i : ℤ) :
      phase (u i) * AddCircle.fourierCoeff g k = ∫ t, χ (-k) t * g (t + ψ i) ∂H := by
    rw [shifted_coeff, show ψ i = _ from rfl, χ_argPoint]
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [Complex.ofReal_div, Complex.ofReal_intCast, mul_div_cancel₀ _ hn]
    rfl
  simp_rw [hi, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
  suffices hh : ∀ t : T, ‖∑ i ∈ s, c i * (χ (-k) t * g (t + ψ i))‖ ≤ M*b by
    simpa using norm_integral_le_of_norm_le_const (μ := H) (Eventually.of_forall hh)
  intro t
  obtain ⟨x,hx⟩ := repr_argPoint t
  let v (i : ℤ) := a * Real.sin (u i/(k:ℝ) + x)
  have hv : RealTest v δ := by
    have hu' : RealTest (fun i => Real.sin (u i / (k:ℝ) + x)) (Real.exp 1) :=
      TestBound.sin_shift (hu.unit_div hk) x
    exact TestBound.mono (hu'.scale a) (by rwa [abs_of_pos ha])
  have he (i : ℤ) : g (t+ψ i) = (F ∘ v) i := by
    rw [hg, hx, χ_plus, χ_argPoint]
    unfold ψ
    rw [χ_argPoint, Int.cast_one, one_mul, one_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_im, add_comm x]
    rfl
  simp_rw [he, mul_left_comm (c _) (χ (-k) t), ← Finset.mul_sum, norm_mul, norm_χ, one_mul]
  exact hop v hv s hs c b hb hc

lemma rate_of_coeff (hm : 0 < M) (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M)
    (ha : 0 < a) (ha' : a * Real.exp 1 ≤ δ)
    (g : C(T,ℂ)) (hg : ∀ t, g t = F (a * (χ 1 t).im))
    (k : ℤ) (hk : k ≠ 0) (γ : ℝ)
    (hc : M*Real.exp (-γ*k.natAbs) < ‖AddCircle.fourierCoeff g k‖) :
    Rate E k.natAbs γ := by
  intro u hu s hs c b hb hb'
  have ht := phase_coeff_bound hop ha ha' g hg k hk u hu s hs c b hb hb'
  simp only [← mul_assoc, ← Finset.sum_mul, norm_mul] at ht
  by_contra! h
  have hh : M*b < ‖∑ i ∈ s, c i * phase (u i)‖ * ‖AddCircle.fourierCoeff g k‖ := by
    calc
      M*b = (Real.exp (γ*k.natAbs) * b) * (M*Real.exp (-γ*k.natAbs)) := by
        rw [neg_mul, Real.exp_neg]
        field_simp
      _ ≤ ‖∑ i ∈ s, c i * phase (u i)‖ * (M*Real.exp (-γ*k.natAbs)) := by
        exact mul_le_mul_of_nonneg_right h.le (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hc ((by positivity : 0 ≤ Real.exp (γ * k.natAbs) * b).trans_lt h)
  exact hh.not_ge ht

theorem slow_of_local (hE : ¬Sid E) (hF : ¬AnalyticAt ℝ F 0) (h : LocalBound E F) :
    Slow E := by
  obtain ⟨δ,M,hδ,hm,hop⟩ := h
  let a := δ / (2 * Real.exp 1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a * Real.exp 1 ≤ δ := by unfold a; field_simp; linarith
  have haδ : a < δ := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp 1]
  have hcont : Continuous fun t : T => F (a * (χ 1 t).im) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hx : |a * (χ 1 t).im| < δ := by
      rw [abs_mul, abs_of_pos ha]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le
        ((Complex.abs_im_le_norm _).trans_eq (norm_χ _ _))) haδ
    exact (continuity_small hE hm hop hx).comp (f := fun t : T => a * (χ 1 t).im)
      (show ContinuousAt (fun t : T => a * (χ 1 t).im) t by fun_prop)
  let g : C(T,ℂ) := ⟨_,hcont⟩
  have hg (t : T) : g t = F (a * (χ 1 t).im) := rfl
  intro γ hγ N
  by_contra! hbad
  have hi (k : ℤ) (hk : N < k.natAbs) :
      ‖AddCircle.fourierCoeff g k‖ ≤ M*Real.exp (-γ*k.natAbs) := by
    by_contra! hc
    exact hbad k.natAbs hk.le (rate_of_coeff hm hop ha ha' g hg k
      (Int.natAbs_pos.mp ((Nat.zero_le _).trans_lt hk)) γ hc)
  let f (k : ℤ) := ‖AddCircle.fourierCoeff g k‖ / Real.exp (-γ*k.natAbs)
  obtain ⟨D,hD⟩ := ((box N).image f).exists_le
  apply hF
  apply analytic_sine_chart ha hg (show 0 ≤ max M D by positivity) hγ
  intro k
  rcases le_or_gt k.natAbs N with hk|hk
  · have hb : k ∈ box N := by simp only [box,mem_Icc]; omega
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((hD _ (mem_image_of_mem f hb)).trans (le_max_right M D))
  · exact (hi k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem reduction {E : Set ℤ} (hE : ¬Sid E) (hop : Operates E F) (hF : ¬AnalyticAt ℝ F 0) :
    ∃ E' : Set ℤ, ¬Sid E' ∧ Slow E' := by
  obtain ⟨W,hW⟩ := operate_tail hop
  have hn : ¬Sid (E \ (W : Set ℤ)) := fun h => hE (finite_extension W h)
  exact ⟨_,hn,slow_of_local hn hF hW⟩

end Green411
