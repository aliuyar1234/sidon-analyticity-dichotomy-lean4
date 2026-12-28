module

public import Dichotomy.Clusters

/-! Dissociated centers and rows of distinct frequencies. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped Classical
namespace Green411

structure Rows (E : Set ℤ) (m : ℕ) where
  centers : Finset ℤ
  ne : centers.Nonempty
  diss : AddDissociated (centers : Set ℤ)
  row : ℤ → Finset ℤ
  size : ∀ i ∈ centers, (row i).card = m
  sub : ∀ i ∈ centers, ∀ b ∈ row i, i+b ∈ E
  ν : Law
  height : ℝ
  bounded : ∀ x, ν.f x ≤ exp height
  smooth : ∀ i ∈ centers, ∀ b ∈ row i, 1/2 ≤ (ν.cf b).re

variable {E : Set ℤ} {m : ℕ}

lemma Rows.card_pos (D : Rows E m) : (0:ℝ) < D.centers.card := by
  exact_mod_cast D.ne.card_pos

lemma Rows.height_low (D : Rows E m) (hm : 2 ≤ m) : 1/4 ≤ D.height := by
  obtain ⟨i,hi⟩ := D.ne
  obtain ⟨b,hb,hb0⟩ := exists_mem_ne (s := D.row i) (by rwa [D.size i hi]) 0
  have hh := D.smooth i hi b hb
  rw [Law.cf_re] at hh
  have he (x : T) : D.ν.f x + D.ν.f x * cosi b x ≤ exp D.height * (1 + cosi b x) := by
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_right (D.bounded x) (by linarith [neg_le_cosi b x])
  have ht := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => D.ν.f x + D.ν.f x * cosi b x) by fun_prop))
    (int_cont (show Continuous (fun x => exp D.height * (1 + cosi b x)) by fun_prop)) he
  rw [integral_add (int_cont D.ν.cont) (int_cont (by fun_prop)),D.ν.mass,integral_const_mul,
    integral_add (integrable_const _) (int_cont (cont_cosi _)),int_cosi hb0] at ht
  simp only [add_zero,integral_const,probReal_univ,one_smul,mul_one] at ht
  by_contra! h
  have hu := (exp_le_exp.mpr h.le).trans (exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  unfold moment at hh
  linarith only [ht,hh,hu]

def ratio (m : ℕ) := 10^48 * ((m:ℝ)+1)^5 * exp (-γ₀*m)

lemma ratio_tendsto : Tendsto ratio atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 5 (exp_pos (-γ₀)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos γ₀_pos))
  have ht := (h.comp (tendsto_add_atTop_nat 1)).const_mul ((10:ℝ)^48 * exp γ₀)
  have he (m : ℕ) : (10:ℝ)^48 * exp γ₀ * (((m+1:ℕ):ℝ)^5 * exp (-γ₀)^(m+1)) = ratio m := by
    rw [pow_succ (exp (-γ₀)),← exp_natCast_mul,mul_comm (m:ℝ),Nat.cast_add,Nat.cast_one]
    unfold ratio
    rw [exp_neg]
    field_simp
  simpa only [Function.comp_apply,he,mul_zero] using ht

lemma row_cost {r j : ℕ} {d : ℝ}
    (ht : (r:ℝ) ≤ 640*d*cost m) (hj : d ≤ 4*(40*((m:ℝ)+1))*slope (2*radius m)*j) :
    16*r*window m ≤ ratio m * j := by
  have hw : 0 ≤ window m := by linarith only [window_big m]
  have hc := cost_pos m
  calc
    _ ≤ 16 * (640 * (4*(40*((m:ℝ)+1))*(30*window m)*j) * cost m) * window m := by
      have hh := hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (slope_upper m) (by positivity)) (by positivity))
      gcongr
      exact ht.trans (by gcongr)
    _ = 49152000 * 10^40 * ((m:ℝ)+1)^5 * exp (-γ₀*m) * j := by
      unfold cost window
      ring
    _ ≤ _ := by unfold ratio; gcongr; norm_num

lemma make_rows {P V B : Finset ℤ} (hP : Dense E (radius m) P) (hV : V ⊆ P)
    (hsize : P.card ≤ 40 * (m+1) * V.card)
    (C : ℤ → Finset ℤ) (hC : ∀ b, C b ⊆ P)
    (hb : ∀ n ∈ V, ∃ b ∈ B, n ∈ C b ∧ m ≤ (C b).card)
    (ν : Law) {r : ℕ} (ht : (r:ℝ) ≤ 640 * dim P * cost m)
    (hv : ∀ x, ν.f x ≤ exp (16*r*window m))
    (hs : ∀ b, ∀ i ∈ C b, ∀ j ∈ C b, 1/2 ≤ (ν.cf (j-i)).re) :
    ∃ D : Rows E m, D.height ≤ ratio m * D.centers.card := by
  have hpc : (P.card:ℝ) ≤ 40*((m:ℝ)+1) * V.card := by exact_mod_cast hsize
  obtain ⟨J,hJ,hdis,hj⟩ := hP.extract (radius_large m) hV
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1:ℝ) ≤ 40*((m:ℝ)+1)) hpc
  have hne : J.Nonempty := by
    by_contra! h
    simp [h] at hj
    linarith only [hj,dim_lb hP.ne hP.nz]
  have he (i : ℤ) : ∃ S : Finset ℤ, i ∈ J → S.card = m ∧
      (∀ j ∈ S, i+j ∈ E) ∧ (∀ j ∈ S, 1/2 ≤ (ν.cf j).re) := by
    by_cases hi : i ∈ J
    · obtain ⟨b,_,hbi,hl⟩ := hb i (hJ hi)
      obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hl
      refine ⟨Z.image (· - i),fun _ => ⟨?_,?_,?_⟩⟩
      · rw [card_image_of_injective _ (f := fun j => j-i) (by intro j k h; exact sub_left_inj.mp h),hz]
      · intro j hj
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
        rw [add_sub_cancel]
        exact hP.sub (hC b (hZ hz'))
      · intro j hj
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
        exact hs b i hbi z (hZ hz')
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose row hrow using he
  exact ⟨⟨J,hne,hdis,row,fun i hi => (hrow i hi).1,fun i hi => (hrow i hi).2.1,
    ν,16*r*window m,hv,fun i hi => (hrow i hi).2.2⟩,row_cost ht hj⟩

theorem rows_of_rate (hE : ¬Sid E) (hr : Rate E m γ₀) :
    ∃ D : Rows E m, D.height ≤ ratio m * D.centers.card := by
  obtain ⟨P,hP⟩ := exists_dense hE (show 1 ≤ radius m by linarith [radius_large m])
  obtain ⟨F,q,μ,hμ⟩ := bias_from_rate hP.sub hP.ne hP.nz hr
  have hq := hμ.pos
  have hq' := hμ.tiny
  have hd := pow_le_one₀ hq.le (by linarith : q ≤ 1) (n := 4)
  obtain ⟨s,a,ha,hs⟩ := train μ hμ.positive (by positivity) hd hμ.bias
  have hsz : q * s.card ≤ 32 * dim P * cost m := by
    apply le_of_mul_le_mul_right _ (pow_pos hq 7)
    linarith only [hs,hμ.entropy]
  obtain ⟨t,_,ht,U,hU,hsize,hcov⟩ := sample_residual ha hμ.ne
    (fun e => hP.nz (hμ.sub e)) hq hq'
  have ht' : (t.card:ℝ) ≤ 640 * dim P * cost m := by linarith only [ht,hsz]
  obtain ⟨ν,hν,hν'⟩ := amplify a t (window_big m) hμ.lower hd
  let C (b : ℤ) := U.filter (fun n => hit a (q^4/2) (n-b) t)
  have hc : ∀ b, C b ⊆ U := fun _ => filter_subset _ _
  have hh (n : ℤ) (hn : n ∈ U) : ∃ b ∈ pivots a s, n ∈ C b := by
    obtain ⟨b,hb,hb'⟩ := hcov n hn
    exact ⟨b,hb,mem_filter.mpr ⟨hn,hb'⟩⟩
  have hsize' : P.card ≤ (m+1) * (20 * U.card) :=
    hμ.large.trans (Nat.mul_le_mul_left _ hsize)
  have hb : 2 * (pivots a s).card * m ≤ U.card := by
    have hex := expense (dim_lb hP.ne hP.nz) hq (by linarith) hμ.lower hsz a
    have hcc : 40 * ((m:ℝ)+1) * ((pivots a s).card:ℝ) * m ≤ (m+1:ℝ) * (20*U.card) :=
      hex.trans (hP.large.trans (by exact_mod_cast hsize'))
    have hnat : 40 * (m+1) * (pivots a s).card * m ≤ (m+1) * (20 * U.card) := by
      exact_mod_cast hcc
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (m+1)*20)
    linarith only [hnat]
  obtain ⟨V,hV,hv,hv'⟩ := prune C hc hh hb
  have hup := hU.trans hμ.sub
  have hvsize : P.card ≤ 40 * (m+1) * V.card := by
    refine hsize'.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)).trans_eq ?_)
    ring
  apply make_rows hP (hV.trans hup) hvsize C (fun b => (hc b).trans hup) hv' ν ht' hν
  intro b i hi j hj
  have hvv := hν' _ _ (mem_filter.mp hj).2 (mem_filter.mp hi).2
  rwa [show (j-b)-(i-b) = j-i by omega] at hvv

theorem rich_rows (hE : ¬Sid E) (hslow : Slow E) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m ≥ N, ∃ D : Rows E m, D.height ≤ ε * D.centers.card := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ratio_tendsto.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm,hr⟩ := hslow γ₀ γ₀_pos (max N K)
  obtain ⟨D,hD⟩ := rows_of_rate hE hr
  exact ⟨m,(le_max_left _ _).trans hm,D,hD.trans
    (mul_le_mul_of_nonneg_right (hK m ((le_max_right _ _).trans hm)).le (by positivity))⟩

end Green411
