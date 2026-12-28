module

public import Dichotomy.Exact

/-! Fourier–Stieltjes data via the continuous dual of continuous functions.
The character at the negative index fixes the Fourier sign convention. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def stieltjes (E : Set ℤ) : Set (E → ℂ) :=
  {u | ∃ μ : C(T,ℂ) →L[ℂ] ℂ, ∀ n : E, u n = μ (AddCircle.fourier (-n.val))}

def ActsB (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ stieltjes E, (∀ n, (φ n).im = 0) → (∀ n, |(φ n).re| ≤ 1) →
    (fun n => F (φ n).re) ∈ stieltjes E

def reflectDual (g : C(T,ℂ) →L[ℂ] ℂ) : C(T,ℂ) →L[ℂ] ℂ :=
  g.comp (ContinuousMap.compCLM ℂ ℂ ⟨fun x => -x,continuous_neg⟩)

lemma reflectDual_char (g : C(T,ℂ) →L[ℂ] ℂ) (n : ℤ) :
    reflectDual g (AddCircle.fourier n) = g (AddCircle.fourier (-n)) := by
  rw [reflectDual,ContinuousLinearMap.comp_apply,ContinuousMap.compCLM_apply]
  apply congrArg g
  apply ContinuousMap.ext
  intro x
  change χ n (-x) = χ (-n) x
  rw [χ_opp,χ_neg]

variable {E : Set ℤ} {F : ℝ → ℂ} {v u : ℤ → ℂ} {M : ℝ}

theorem mem_stieltjes : (fun n : E => v n) ∈ stieltjes E ↔ ∃ M, TestBound E v M := by
  constructor
  · rintro ⟨g,hg⟩
    let L := reflectDual g
    refine ⟨‖L‖,((test_functional L (norm_nonneg _) L.le_opNorm).restrict
      (Set.subset_univ E)).congr ?_⟩
    intro n hn
    rw [show L = reflectDual g from rfl,reflectDual_char]
    exact (hg ⟨n,hn⟩).symm
  · rintro ⟨M,hM⟩
    obtain ⟨g,hg,_⟩ := (hM.mono (le_max_left M 0)).functional (le_max_right _ _)
    refine ⟨reflectDual g,?_⟩
    intro n
    rw [reflectDual_char,neg_neg,hg n n.property]

lemma test_repair (h : TestBound E v M) (W : Finset ℤ) (he : ∀ i ∈ E, i ∉ W → v i = u i) :
    ∃ B, TestBound E u B := by
  let c (i : ℤ) := u i - v i
  have hh : TestBound E (fun n => if n ∈ W then c n else 0)
      (∫ x, ‖poly W c x‖ ∂H) := bound_coeff (int_cont (cont_poly _ _)) (fun _ _ => coeff_poly _ _ _)
  refine ⟨_,(h.add hh).congr ?_⟩
  intro n hn
  by_cases hw : n ∈ W
  · rw [ite_eq_left hw]
    unfold c
    ring
  · rw [ite_eq_right hw,add_zero,he n hn hw]

theorem weak_analytic (hs : ¬Sid E) (hop : WeakActs E F) : AnalyticAt ℝ F 0 := by
  obtain ⟨W,hW⟩ := operate_tail_weak hop
  have hn : ¬ Sid (E \ (W:Set ℤ)) := fun h => hs (finite_extension W h)
  by_contra hb
  exact not_slow hn (slow_of_local hn hb hW)

lemma ActsB.chart (hop : ActsB E F) (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hψ : ∀ x : ℝ, |x| < r → |ψ x| ≤ 1)
    (hrep : ∀ u : ℤ → ℝ, (∃ M, 0 ≤ M ∧ TestBound E (fun n => (u n:ℂ)) M) →
      ∃ M, TestBound E (fun n => (ψ (u n):ℂ)) M) : WeakActs E (fun x => F (ψ x)) := by
  intro u hu
  obtain ⟨f,hf,h⟩ := hu
  have ht := (Metric.tendsto_nhds.mp (riemann_lebesgue hf)) r hr
  let W := (eventually_cofinite.mp ht).toFinset
  let w (n : ℤ) := if n ∈ W then (0:ℝ) else u n
  obtain ⟨g,hg,hg'⟩ := correct_finite (E := E) (u := fun n => (w n:ℂ)) hf W
    (fun n hn hw => by simp [w,hw,h n hn])
  let φ (n : E) := (ψ (w n):ℂ)
  have hφ : φ ∈ stieltjes E :=
    (mem_stieltjes (v := fun n => (ψ (w n):ℂ))).mpr
      (hrep w ⟨_,integral_nonneg (fun _ => norm_nonneg _),bound_coeff hg hg'⟩)
  have hnorm (n : E) : |(φ n).re| ≤ 1 := by
    change |ψ (w n)| ≤ 1
    apply hψ
    by_cases hw : n.val ∈ W
    · simpa [w,hw] using hr
    · have hsmall : dist (AddCircle.fourierCoeff f n.val) 0 < r := by
        by_contra hb
        exact hw ((Set.Finite.mem_toFinset _).mpr hb)
      rw [dist_zero_right,h _ n.property,Complex.norm_real,Real.norm_eq_abs] at hsmall
      simpa only [w,ite_eq_right hw] using hsmall
  have hh := hop φ hφ (fun n => Complex.ofReal_im _) hnorm
  obtain ⟨M,hM⟩ := (mem_stieltjes (E := E) (v := fun n => F (ψ (w n)))).mp hh
  refine test_repair hM W ?_
  intro n _ hn
  simp [w,hn]

lemma ActsB.interior (hop : ActsB E F) (hs : ¬Sid E) {a : ℝ} (ha : |a| < 1) :
    AnalyticAt ℝ F a := by
  have hh : AnalyticAt ℝ (fun x => F (a+x)) 0 := by
    apply weak_analytic hs
    refine hop.chart (fun x => a+x) (sub_pos.mpr ha) ?_ ?_
    · intro x hx
      exact (abs_add_le a x).trans (by linarith)
    · rintro u ⟨M,_,hM⟩
      have ht := (TestBound.one E).scaled (a:ℂ)
      refine ⟨_,(ht.add hM).congr ?_⟩
      intro i _
      simp
  have hg : AnalyticAt ℝ (fun x => x-a) a := analyticAt_id.sub analyticAt_const
  have hh' : AnalyticAt ℝ (fun x => F (a+x)) (a-a) := by simpa only [sub_self] using hh
  have ht := hh'.fun_comp (f := fun x => x-a) (x := a) hg
  simpa only [add_sub_cancel] using ht

lemma ActsB.endpoint (hop : ActsB E F) (hs : ¬Sid E) {a : ℝ} (ha : |a| ≤ 1) :
    AnalyticAt ℝ (fun x : ℝ => F (a * (1-x^2))) 0 := by
  apply weak_analytic hs
  refine hop.chart (fun x => a * (1-x^2)) one_pos ?_ ?_
  · intro x hx
    rw [abs_mul]
    have h : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [abs_of_nonneg h]
    exact (mul_le_of_le_one_left h ha).trans (sub_le_self _ (sq_nonneg _))
  · rintro u ⟨M,hm,hM⟩
    have hh := ((TestBound.one E).add ((hM.pow hm 2).scaled (-1))).scaled (a:ℂ)
    refine ⟨_,hh.congr ?_⟩
    intro i _
    push_cast
    ring

end Green411
