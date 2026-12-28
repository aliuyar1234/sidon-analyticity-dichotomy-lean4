module

public import Dichotomy.Interpolate

/-! The coefficient inequality implies interpolation on all of c₀. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def cut (i : ℕ) (z : ℂ) := if (1/2:ℝ)^i ≤ ‖z‖ then z else 0
def layer (i : ℕ) (z : ℂ) := cut (i+1) z - cut i z

lemma layer_small {i : ℕ} {z : ℂ} (h : ‖z‖ < (1/2:ℝ)^(i+1)) : layer i z = 0 := by
  have hh : ‖z‖ < (1/2:ℝ)^i :=
    h.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i))
  rw [layer,cut,cut,ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr hh),sub_zero]

lemma layer_bound (i : ℕ) (z : ℂ) : ‖layer i z‖ ≤ (1/2:ℝ)^i := by
  rcases le_or_gt ((1/2:ℝ)^i) ‖z‖ with h|h
  · have hh : (1/2:ℝ)^(i+1) ≤ ‖z‖ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)).trans h
    rw [layer,cut,cut,ite_eq_left hh,ite_eq_left h,sub_self,norm_zero]
    positivity
  · unfold layer cut
    rw [ite_eq_right (not_le.mpr h),sub_zero]
    split <;> first | exact h.le | rw [norm_zero]; positivity

lemma sum_layer (z : ℂ) : ∑' i, layer i z = z - cut 0 z := by
  by_cases hz : z = 0
  · simp [hz,layer,cut]
  have hp := norm_pos_iff.mpr hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hp))
  have hh (i : ℕ) (hi : N ≤ i) : cut i z = z := ite_eq_left (hN i hi).le
  rw [tsum_eq_sum (s := range N)]
  · unfold layer
    rw [sum_range_sub (fun i => cut i z),hh N le_rfl]
  · intro i hi
    have hu := not_lt.mp (mt mem_range.mpr hi)
    rw [layer,hh _ (hu.trans (Nat.le_succ _)),hh _ hu,sub_self]

theorem Sid.czero {E : Set ℤ} (hs : Sid E) : transforms E = CZero E := by
  classical
  refine Set.Subset.antisymm (transforms_sub E) ?_
  intro φ hφ
  let v : ℤ → ℂ := Function.extend (Subtype.val : E → ℤ) φ 0
  have he (n : E) : v n = φ n := Subtype.val_injective.extend_apply _ _ _
  have hcut (i : ℕ) : ∃ W : Finset ℤ, ∀ n ∈ E, n ∉ W → ‖v n‖ < (1/2:ℝ)^i := by
    have ht : Tendsto φ cofinite (𝓝 0) := hφ
    have hh := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht _ (by positivity :
      (0:ℝ) < (1/2:ℝ)^i))
    refine ⟨hh.toFinset.image Subtype.val,?_⟩
    intro n hn hw
    by_contra hb
    apply hw
    refine mem_image.mpr ⟨⟨n,hn⟩,hh.mem_toFinset.mpr ?_,rfl⟩
    change ¬ dist (φ ⟨n,hn⟩) 0 < _
    rw [dist_zero_right,← he]
    exact hb
  obtain ⟨C,hC,h⟩ := hs.finite_interp
  have hh (i : ℕ) : ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ C * (1/2:ℝ)^i ∧
      ∀ n ∈ E, AddCircle.fourierCoeff f n = layer i (v n) := by
    obtain ⟨W,hW⟩ := hcut (i+1)
    exact h (fun n => layer i (v n)) _ (by positivity) (fun _ _ => layer_bound i _)
      W (fun n hn hw => layer_small (hW n hn hw))
  choose f hf hnorm hcoeff using hh
  have summ : Summable (fun i => ∫ x, ‖f i x‖ ∂H) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hnorm (summable_geometric_two.mul_left C)
  obtain ⟨g,hg,hg'⟩ := sum_represent f hf summ
  obtain ⟨W,hW⟩ := hcut 0
  have hc (n : ℤ) (hn : n ∈ E) (hw : n ∉ W) : AddCircle.fourierCoeff g n = v n := by
    rw [hg']
    have hv (i : ℕ) := hcoeff i n hn
    simp_rw [hv,sum_layer]
    rw [cut,ite_eq_right (not_le.mpr (hW n hn hw)),sub_zero]
  obtain ⟨G,hG,hG'⟩ := correct_finite hg W hc
  exact ⟨G,hG,fun n => (he n).symm.trans (hG' n n.property).symm⟩

end Green411
