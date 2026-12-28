module

public import Dichotomy.Blocks
public import Dichotomy.SidonBridge

/-!
A function operating on real integrable transforms is uniformly bounded in
the finite tests on a small ball. No measurability of the function is assumed.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma sum_represent (g : ℕ → T → ℂ) (hg : ∀ i, Continuous (g i))
    (hs : Summable (fun i => ∫ x, ‖g i x‖ ∂H)) :
    ∃ G : T → ℂ, Integrable G H ∧ ∀ n,
      AddCircle.fourierCoeff G n = ∑' i, AddCircle.fourierCoeff (g i) n := by
  let G (x : T) := ∑' i, g i x
  have he (n : ℤ) : AddCircle.fourierCoeff G n = ∑' i, AddCircle.fourierCoeff (g i) n := by
    have hu : Summable fun i => ∫ x, ‖χ (-n) x * g i x‖ ∂H := by
      simpa only [norm_mul, norm_χ, one_mul] using hs
    have hh := integral_tsum_of_summable_integral_norm
      (μ := H) (F := fun i x => χ (-n) x * g i x)
      (fun i => int_cont ((cont_χ _).mul (hg i))) hu
    simp_rw [int_fourier, G, ← tsum_mul_left]
    exact hh.symm
  by_cases h : ∀ n, AddCircle.fourierCoeff G n = 0
  · exact ⟨0, integrable_zero _ _ _, fun n => by rw [← he, h]; simp [int_fourier]⟩
  push Not at h
  obtain ⟨n,hn⟩ := h
  rw [int_fourier] at hn
  have hi := Integrable.of_integral_ne_zero hn
  have hnorm := hi.norm
  simp only [norm_mul, norm_χ, one_mul] at hnorm
  exact ⟨G, hnorm.mono' (Measurable.tsum (fun i => (hg i).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_rfl), he⟩

def LocalBound (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∃ (δ M : ℝ), 0 < δ ∧ 0 < M ∧ ∀ v : ℤ → ℝ, RealTest v δ → TestBound E (F ∘ v) M

private def Violates (E : Set ℤ) (F : ℝ → ℂ) (i : ℕ) (g : T → ℂ) (U : Finset ℤ) : Prop :=
  Continuous g ∧ (∫ x, ‖g x‖ ∂H) ≤ (1/2:ℝ)^i ∧
  (∀ n ∉ U, AddCircle.fourierCoeff g n = 0) ∧ (∀ n, (AddCircle.fourierCoeff g n).im = 0) ∧
  ¬TestBound (E ∩ (U : Set ℤ)) (fun n => F (AddCircle.fourierCoeff g n).re) (i+1)

private lemma bad_block {E : Set ℤ} {F : ℝ → ℂ}
    (hbad : ∀ W : Finset ℤ, ¬ LocalBound (E \ (W : Set ℤ)) F) (i : ℕ) (W : Finset ℤ) :
    ∃ (g : T → ℂ) (U : Finset ℤ), Disjoint U W ∧ Violates E F i g U := by
  let δ : ℝ := (1/2:ℝ)^i / (2 + W.card)
  have hδ : 0 < δ := by unfold δ; positivity
  have hf := hbad W
  unfold LocalBound TestBound at hf
  push Not at hf
  obtain ⟨v,hv,s,hs,c,b,hb,hc,hm⟩ := hf δ (i+1) hδ (by positivity)
  have hd : Disjoint s W := disjoint_left.mpr fun n hn => (hs hn).2
  obtain ⟨g,U,hg,hgu,hu,hd',hin,hout,hr⟩ := interpolate_block hv hδ.le s W hd
  refine ⟨g,U,hd',hg,hgu.trans_eq ?_,hout,hr,?_⟩
  · unfold δ
    field_simp
  · intro h
    have h' := h s (fun n hn => ⟨(hs hn).1,hu hn⟩) c b hb hc
    exact hm.not_ge ((sum_congr (s₂ := s)
      (g := fun n => c n * F (AddCircle.fourierCoeff g n).re)
      (f := fun n => c n * F (v n)) rfl (fun n hn => by rw [hin n hn]; simp)) ▸ h')

def WeakActs (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ u : ℤ → ℝ, (∃ f : T → ℂ, Integrable f H ∧ ∀ n ∈ E, AddCircle.fourierCoeff f n = u n) →
    ∃ M, TestBound E (F ∘ u) M

lemma Operates.weak {E : Set ℤ} {F : ℝ → ℂ} (hop : Operates E F) : WeakActs E F := by
  intro u hu
  obtain ⟨g,hg,hg'⟩ := hop u hu
  exact ⟨_,bound_coeff hg hg'⟩

theorem operate_tail_weak {E : Set ℤ} {F : ℝ → ℂ} (hop : WeakActs E F) :
    ∃ W : Finset ℤ, LocalBound (E \ (W : Set ℤ)) F := by
  by_contra! hbad
  choose g U hdis hproperties using bad_block hbad
  let W : ℕ → Finset ℤ := Nat.rec ∅ (fun i w => w ∪ U i w)
  have hW (i : ℕ) : W (i+1) = W i ∪ U i (W i) := rfl
  have hmono : Monotone W := monotone_nat_of_le_succ (fun i => by
    rw [hW]; exact subset_union_left)
  let A (i : ℕ) := U i (W i)
  let f (i : ℕ) := g i (W i)
  have hp (i : ℕ) : Violates E F i (f i) (A i) := hproperties i _
  have dis (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    have hsubset : A i ⊆ W (i+1) := by rw [hW]; exact subset_union_right
    exact (hdis j (W j)).symm.mono_left (hsubset.trans (hmono hij))
  have hs : Summable (fun i => ∫ x, ‖f i x‖ ∂H) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => (hp i).2.1) summable_geometric_two
  obtain ⟨G,hG,he⟩ := sum_represent f (fun i => (hp i).1) hs
  let v (n : ℤ) := ∑' i, (AddCircle.fourierCoeff (f i) n).re
  have hv (n : ℤ) : AddCircle.fourierCoeff G n = (v n : ℂ) := by
    rw [he, show (v n : ℂ) = _ from Complex.ofReal_tsum _]
    apply tsum_congr
    intro i
    exact (Complex.re_add_im _).symm.trans (by simp [(hp i).2.2.2.1 n])
  obtain ⟨M,hb⟩ := hop v ⟨G,hG, fun n _ => hv n⟩
  obtain ⟨i,hi⟩ := exists_nat_gt M
  apply (hp i).2.2.2.2
  apply ((hb.restrict (Set.inter_subset_left (t := (A i : Set ℤ)))).mono
    (show M ≤ i+1 by linarith)).congr
  intro n hn
  change F (∑' j, (AddCircle.fourierCoeff (f j) n).re) = _
  rw [tsum_eq_single i]
  intro j hj
  have hd : Disjoint (A i) (A j) :=
    (lt_or_gt_of_ne hj).elim (fun h => (dis j i h).symm) (dis i j)
  rw [(hp j).2.2.1 n (disjoint_left.mp hd hn.2), Complex.zero_re]

theorem operate_tail {E : Set ℤ} {F : ℝ → ℂ} (hop : Operates E F) :
    ∃ W : Finset ℤ, LocalBound (E \ (W : Set ℤ)) F := operate_tail_weak hop.weak

lemma finite_sid {E : Set ℤ} (he : E.Finite) : Sid E := by
  refine ⟨he.toFinset.card+1, by positivity, ?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  have hh : (s.card : ℝ) ≤ he.toFinset.card := by
    exact_mod_cast card_le_card (show s ⊆ he.toFinset from fun i hi =>
      he.mem_toFinset.mpr (hs hi))
  refine ⟨x,(sum_le_sum (fun i hi => coeff_bound hx hi)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma finite_extension {E : Set ℤ} (W : Finset ℤ) (h : Sid (E \ (W : Set ℤ))) : Sid E := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(C+1)*(W.card+1),by positivity,?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  have hb (y : T) : poly (s ∩ W) c y + poly (s \ W) c y = poly s c y :=
    sum_inter_add_sum_sdiff s W _
  have hbound : ∑ i ∈ s ∩ W, ‖c i‖ ≤ W.card * ‖poly s c x‖ := by
    apply (sum_le_sum (s := s ∩ W) (fun i hi => coeff_bound hx (mem_inter.mp hi).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right)
      (norm_nonneg _)
  have hsub : ((s \ W : Finset ℤ) : Set ℤ) ⊆ E \ (W : Set ℤ) :=
    fun i hi => ⟨hs (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  obtain ⟨y,hy⟩ := h _ hsub c
  have hpoly : ‖poly (s \ W) c y‖ ≤ (W.card+1)*‖poly s c x‖ := by
    rw [eq_sub_of_add_eq' (hb y)]
    linarith only [norm_sub_le (poly s c y) (poly (s ∩ W) c y), hx y,
      (poly_bound (s ∩ W) c y).trans hbound]
  refine ⟨x,?_⟩
  rw [← sum_inter_add_sum_sdiff s W]
  linarith only [hbound,hy,mul_le_mul_of_nonneg_left hpoly hC.le,norm_nonneg (poly s c x)]

end Green411
