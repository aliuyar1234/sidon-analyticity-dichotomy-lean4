module

public import Dichotomy.Maximize
public import Dichotomy.Contraction

/-! A large spectrum at one common scale. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

variable {P F : Finset ℤ} {m j : ℕ} {μ : ℝ → Law}

theorem Efficient.large (h : Efficient P m μ) {n : ℤ} (hn : n ∈ P) :
    ∃ j ∈ range (m+1), gap m j ≤ moment (μ (scale m j)).f n := by
  let c := beta m / ((m:ℝ)+1)
  have he : (∑ _ ∈ range (m+1), c) = beta m := by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (he.le.trans (h.bias n hn))
  refine ⟨j,hj,?_⟩
  have := level_pos hj
  have := scale_pos m j
  unfold gap
  rw [div_le_iff₀ (by positivity)]
  unfold c at hj'
  rw [div_le_iff₀ (by positivity)] at hj'
  linarith only [hj']

lemma Efficient.select (h : Efficient P m μ) :
    ∃ j ∈ range (m+1), ∃ F ⊆ P, P.card ≤ (m+1) * F.card ∧
      ∀ n ∈ F, gap m j ≤ moment (μ (scale m j)).f n := by
  let U (j : ℕ) := P.filter (fun n => gap m j ≤ moment (μ (scale m j)).f n)
  have hs : P ⊆ (range (m+1)).biUnion U := by
    intro n hn
    obtain ⟨j,hj,hj'⟩ := h.large hn
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,hj'⟩⟩
  obtain ⟨j,hj,hmax⟩ := (range (m+1)).exists_max_image (fun k => (U k).card)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  refine ⟨j,hj,U j,filter_subset _ _,?_,fun n hn => (mem_filter.mp hn).2⟩
  have hh := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (g := fun _ => (U j).card) hmax))
  simpa using hh

lemma Efficient.ent_le (h : Efficient P m μ) (hp : P.Nonempty) (hz : 0 ∉ P)
    (hj : j ∈ range (m+1)) : level m j * (μ (scale m j)).ent ≤ 3 * dim P := by
  apply le_trans _ (h.entropy.trans (by linarith [dim_lb hp hz,log_two_lt_d9]))
  exact single_le_sum (f := fun i => level m i * (μ (scale m i)).ent)
    (fun i _ => mul_nonneg (level_nn _ _) (Law.ent_nonneg _ (h.pos _))) hj

structure Bias (P F : Finset ℤ) (m : ℕ) (q : ℝ) (ν : Law) : Prop where
  sub : F ⊆ P
  large : P.card ≤ (m+1) * F.card
  ne : F.Nonempty
  pos : 0 < q
  tiny : q ≤ 1/100
  lower : exp (-window m) ≤ q^4
  positive : ∀ x, 0 < ν.f x
  entropy : ν.ent ≤ dim P * cost m * q^7
  bias : ∀ n ∈ F, q^4 ≤ moment ν.f n

theorem bias_from_rate {E : Set ℤ} (hs : (P : Set ℤ) ⊆ E) (hp : P.Nonempty) (hz : 0 ∉ P)
    (hr : Rate E m γ₀) : ∃ F q ν, Bias P F m q ν := by
  obtain ⟨μ,hμ⟩ := exists_efficient hs hr
  obtain ⟨j,hj,F,hF,hsize,hbias⟩ := hμ.select
  have hf : F.Nonempty := by
    by_contra! h
    simp [h] at hsize
    exact hp.ne_empty hsize
  let q := √(√(small m j))
  have hs0 := small_pos hj
  have hq : 0 < q := by unfold q; positivity
  have he : q^4 = small m j := by
    unfold q
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hs0.le]
  have hg : 0 < gap m j := by unfold small at hs0; linarith only [hs0]
  have hu : q ≤ 1/100 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by norm_num)
    rw [he,small]
    obtain ⟨n,hn⟩ := hf
    linarith only [(hbias n hn).trans ((μ (scale m j)).moment_le n)]
  refine ⟨F,q,μ (scale m j),hF,hsize,hf,hq,hu,by rw [he]; exact small_lb hj,
    hμ.pos _,cost_bound hj (dim_nonneg P) (hμ.ent_le hp hz hj)
      (Law.ent_nonneg _ (hμ.pos _)) hq.le he,?_⟩
  intro n hn
  rw [he,small]
  exact (div_le_self hg.le (by norm_num)).trans (hbias n hn)

end Green411
