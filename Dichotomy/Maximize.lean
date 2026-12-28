module

public import Dichotomy.Gibbs

/-! A bounded optimization and simultaneous bounds for entropy and bias. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

lemma continuous_score {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (P : Finset ℤ) (m : ℕ) {g : X → ℤ → ℝ}
    (hc : ∀ i, Continuous fun w => g w i) : Continuous (fun w => score P m (g w)) := by
  have hc' (t : ℝ) : Continuous (fun w => part P (g w) t) := by
    refine cont_avg (f := fun w => fun x => exp (t * field P (g w) x)) ?_
    have hf : Continuous (fun p : X × T => field P (g p.1) p.2) :=
      continuous_finsetSum _ (fun n _ => ((hc n).comp continuous_fst).fun_mul
        ((cont_cosi n).comp continuous_snd))
    exact (continuous_const.fun_mul hf).rexp
  unfold score potential ladder
  refine (continuous_const.fun_mul (continuous_finsetSum P fun i _ => hc i)).fun_sub ?_
  exact continuous_finsetSum (range (m+1)) fun j _ =>
    (continuous_const (y := level m j)).fun_mul
      ((hc' (scale m j)).log (fun _ => (part_pos _ _ _).ne'))

lemma max_aux {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X] [Nonempty X] (P : Finset ℤ) (m : ℕ) {g : X → ℤ → ℝ}
    (hc : ∀ i, Continuous fun w => g w i) :
    ∃ x, ∀ y, score P m (g y) ≤ score P m (g x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_score P m hc).continuousOn
  exact ⟨x,fun y => hx (Set.mem_univ y)⟩

lemma score_max (P : Finset ℤ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ w : ℤ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ B) ∧
      ∀ v, (∀ n, 0 ≤ v n ∧ v n ≤ B) → score P m v ≤ score P m w := by
  let W := ℤ → Set.Icc (0:ℝ) B
  let g (w : W) (n : ℤ) := (w n).val
  have hc (i : ℤ) : Continuous (fun w : W => g w i) :=
    continuous_subtypeVal.comp (continuous_apply i)
  have : Nonempty W := ⟨fun _ => ⟨0,le_rfl,hB⟩⟩
  obtain ⟨w,hw⟩ := max_aux P m (g := g) hc
  exact ⟨g w,fun n => (w n).property,fun v hv => hw (fun n => ⟨v n,hv n⟩)⟩

lemma response_delta (P : Finset ℤ) (w : ℤ → ℝ) {n : ℤ} (hn : n ∈ P) (t : ℝ) :
    response P w (fun i => if i = n then 1 else 0) t = t * moment (gibbs P w t).f n := by
  have he (x : T) : field P (fun i => if i = n then 1 else 0) x = cosi n x := by
    simp [field,ite_mul,hn]
  simp only [response,he,moment,← integral_const_mul,mul_left_comm t]

lemma response_neg (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :
    response P w (-w) t = -response P w w t := by
  simp [response,field,Finset.sum_neg_distrib,integral_neg]

structure Efficient (P : Finset ℤ) (m : ℕ) (μ : ℝ → Law) : Prop where
  pos : ∀ t x, 0 < (μ t).f x
  entropy : ladder m (fun t => (μ t).ent) ≤ dim P + log 2
  bias : ∀ n ∈ P, beta m ≤ ladder m (fun t => t * moment (μ t).f n)

theorem exists_efficient {E : Set ℤ} {P : Finset ℤ} (hP : (P : Set ℤ) ⊆ E)
    {m : ℕ} (hr : Rate E m γ₀) : ∃ μ, Efficient P m μ := by
  let B := (dim P + log 2) / beta m + 1
  have hβ := beta_pos m
  have hB : 0 ≤ B := by
    have := dim_nonneg P
    have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold B
    positivity
  obtain ⟨w,hw,hmax⟩ := score_max P m hB
  have hs : 0 ≤ score P m w := (score_zero _ _).symm.le.trans (hmax 0 (fun _ => ⟨le_rfl,hB⟩))
  have hwn (i : ℤ) (_ : i ∈ P) := (hw i).1
  have hl := potential_lower hwn hP hr
  have hw' : ∀ i ∈ P, w i + 1 ≤ B := by
    intro i hi
    have hu := mul_le_mul_of_nonneg_left (single_le_sum hwn hi) hβ.le
    unfold B
    apply add_le_add_left
    rw [le_div_iff₀ hβ]
    unfold score at hs
    linarith only [hs,hl,hu]
  refine ⟨gibbs P w, gibbs_pos _ _,?_,?_⟩
  · have hn := variational (P := P) (m := m) (w := w) (v := -w) (by
      intro u hu
      apply hmax
      intro n
      simp only [ray,Pi.neg_apply,mul_neg,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (hw n).1 hu.2),
        (sub_le_self _ (mul_nonneg hu.1.le (hw n).1)).trans (hw n).2⟩)
    have h1 : ladder m (response P w w) ≤ beta m * ∑ n ∈ P, w n := by
      simpa only [ladder,response_neg,Pi.neg_apply,sum_neg_distrib,mul_neg,neg_le_neg_iff] using hn
    have he : ladder m (fun t => (gibbs P w t).ent) =
        ladder m (response P w w) - potential P m w := by
      simp only [ladder,entropy_formula,mul_sub,sum_sub_distrib,potential]
    rw [he]
    linarith only [h1,hl,mul_nonneg hβ.le (sum_nonneg hwn)]
  · intro n hn
    let v (i : ℤ) : ℝ := if i = n then 1 else 0
    have hv := variational (P := P) (m := m) (w := w) (v := v) (by
      intro u hu
      apply hmax
      intro i
      by_cases h : i = n
      · subst i
        simp only [ray,v,ite_true,mul_one]
        exact ⟨add_nonneg (hw n).1 hu.1.le,(add_le_add_right hu.2 _).trans (hw' n hn)⟩
      · simpa [ray,v,h] using hw i)
    simpa [v,hn,ladder,response_delta P w hn] using hv

end Green411
