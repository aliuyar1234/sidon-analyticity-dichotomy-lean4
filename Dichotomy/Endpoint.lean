module

public import Dichotomy.Stieltjes

/-! An even analytic germ in the square-root parameter gives an analytic
extension at the boundary of the interval. -/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Green411

lemma even_coeff_sum {t : ℝ} {a : ℕ → ℂ} {z : ℂ}
    (h : HasSum (fun n => t^n • a n) z) (h' : HasSum (fun n => (-t)^n • a n) z) :
    HasSum (fun n => (t^2)^n • a (2*n)) z := by
  let f (n : ℕ) := t^n • a n
  let g (n : ℕ) := (-t)^n • a n
  have he {v : ℕ → ℂ} (hv : Summable v) : Summable (fun n => v (2*n)) :=
    hv.comp_injective (i := fun n => 2*n) (by intro i j h; dsimp at h; omega)
  have ho {v : ℕ → ℂ} (hv : Summable v) : Summable (fun n => v (2*n+1)) :=
    hv.comp_injective (i := fun n => 2*n+1) (by intro i j h; dsimp at h; omega)
  have h1 := (tsum_even_add_odd (f := f) (he h.summable) (ho h.summable)).trans h.tsum_eq
  have h2 := (tsum_even_add_odd (f := g) (he h'.summable) (ho h'.summable)).trans h'.tsum_eq
  have heq (n : ℕ) : g (2*n) = f (2*n) := by simp [g,f,pow_mul]
  have heq' (n : ℕ) : g (2*n+1) = -f (2*n+1) := by simp [g,f,pow_succ,pow_mul]
  simp_rw [heq,heq',tsum_neg] at h2
  have hv : (∑' n : ℕ, f (2*n)) = z := by
    linear_combination (norm := ring) (1/2:ℂ) * h1 + (1/2:ℂ) * h2
  have hu : HasSum (fun n => f (2*n)) z := hv ▸ (he h.summable).hasSum
  simpa only [f,pow_mul] using hu

lemma analytic_square {F : ℝ → ℂ} (h : AnalyticAt ℝ (fun x : ℝ => F (x^2)) 0) :
    AnalyticWithinAt ℝ F (Set.Ici 0) 0 := by
  obtain ⟨p,hp⟩ := h
  let q : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (p.coeff (2*n))
  have hq (n : ℕ) : q.coeff n = p.coeff (2*n) := by
    rw [FormalMultilinearSeries.coeff]
    simp only [q,ContinuousMultilinearMap.mkPiRing_apply,Pi.one_apply,Finset.prod_const_one,one_smul]
  have he : ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun n => |x|^n • q.coeff n) (F |x|) := by
    have hh := hasFPowerSeriesAt_iff.mp hp
    have ht : Tendsto (fun x : ℝ => √|x|) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℝ => √|x|) by fun_prop).tendsto 0
    have ht' : Tendsto (fun x : ℝ => -√|x|) (𝓝 0) (𝓝 0) := by simpa using ht.neg
    filter_upwards [ht.eventually hh,ht'.eventually hh] with x hx hx'
    simp only [zero_add,neg_sq,sq_sqrt (abs_nonneg _)] at hx hx'
    simpa only [hq,sq_sqrt (abs_nonneg _)] using even_coeff_sum hx hx'
  let G (x : ℝ) := ∑' n, x^n • q.coeff n
  have hg : AnalyticAt ℝ G 0 := by
    refine ⟨q,hasFPowerSeriesAt_iff.mpr ?_⟩
    filter_upwards [he] with x hx
    rw [zero_add]
    have hs : Summable (fun n => x^n • q.coeff n) := by
      apply Summable.of_norm_bounded hx.summable.norm
      intro i
      simp only [norm_smul,norm_pow,Real.norm_eq_abs,abs_abs]
      exact le_rfl
    exact hs.hasSum
  apply analyticWithinAt_iff_exists_analyticAt.mpr
  refine ⟨G,?_,hg⟩
  rw [Set.insert_eq_of_mem (Set.mem_Ici.mpr (le_refl (0:ℝ)))]
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
  rw [abs_of_nonneg (Set.mem_Ici.mp hx')] at hx
  exact hx.tsum_eq.symm

theorem ActsB.closed_interval {E : Set ℤ} {F : ℝ → ℂ} (hop : ActsB E F) (hs : ¬Sid E) :
    AnalyticOn ℝ F (Set.Icc (-1) 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with he|hl
  · subst x
    have ht := analytic_square (F := fun u => F (-1 * (1-u))) (hop.endpoint (a := -1) hs (by norm_num))
    have hg : AnalyticAt ℝ (fun x : ℝ => x+1) (-1) := analyticAt_id.add analyticAt_const
    have hc := ht.comp_of_eq (f := fun x : ℝ => x+1) (s := Set.Icc (-1) 1)
      hg.analyticWithinAt (fun y hy => Set.mem_Ici.mpr (by linarith [hy.1])) (by norm_num)
    apply hc.congr
    · intro y _
      simp only [Function.comp_apply]
      congr 1
      ring
    · simp
  rcases hx.2.eq_or_lt with he|hu
  · subst x
    have ht := analytic_square (F := fun u => F (1 * (1-u))) (hop.endpoint (a := 1) hs (by norm_num))
    have hg : AnalyticAt ℝ (fun x : ℝ => 1-x) 1 := analyticAt_const.sub analyticAt_id
    have hc := ht.comp_of_eq (f := fun x : ℝ => 1-x) (s := Set.Icc (-1) 1)
      hg.analyticWithinAt (fun y hy => Set.mem_Ici.mpr (by linarith [hy.2])) (by norm_num)
    exact hc.congr (by intro y _; simp) (by simp)
  exact (hop.interior hs (abs_lt.mpr ⟨hl,hu⟩)).analyticWithinAt

end Green411
