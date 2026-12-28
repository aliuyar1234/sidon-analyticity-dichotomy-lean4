module

public import Dichotomy.SidonBridge
public import Sidon.Sumset
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite sets of adjustable density, measured by their subset sums. -/

@[expose] public section
noncomputable section
open Finset Sidon.Arithmetic Real
namespace Green411

def dim (s : Finset ℤ) := log (sums s).card

lemma zero_in_sums (s : Finset ℤ) : 0 ∈ sums s :=
  mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩

lemma mem_sums {s : Finset ℤ} {n : ℤ} (hn : n ∈ s) : n ∈ sums s :=
  mem_image.mpr ⟨{n},mem_powerset.mpr (singleton_subset_iff.mpr hn),sum_singleton _ _⟩

lemma sums_pos (s : Finset ℤ) : (0 : ℝ) < (sums s).card := by
  exact_mod_cast (Finset.card_pos.mpr ⟨_,zero_in_sums s⟩)

lemma exp_dim (s : Finset ℤ) : exp (dim s) = (sums s).card := exp_log (sums_pos _)

lemma dim_nonneg (s : Finset ℤ) : 0 ≤ dim s := by
  apply log_nonneg
  exact_mod_cast (Finset.card_pos.mpr ⟨_,zero_in_sums s⟩)

lemma dim_lb {s : Finset ℤ} (hs : s.Nonempty) (hz : 0 ∉ s) : 1/2 ≤ dim s := by
  obtain ⟨n,hn⟩ := hs
  have hn' : n ≠ 0 := by intro e; exact hz (e ▸ hn)
  have he : ({n,0} : Finset ℤ) ⊆ sums s := by
    exact insert_subset (mem_sums hn) (singleton_subset_iff.mpr (zero_in_sums s))
  have h2 : (2:ℝ) ≤ (sums s).card := by
    have hh := card_le_card he
    rw [card_insert_of_notMem (by simpa using hn'),card_singleton] at hh
    exact_mod_cast hh
  exact le_trans (by linarith [log_two_gt_d9]) (log_le_log (by norm_num) h2)

def slope (R : ℝ) := 2 * log (4*R)

lemma slope_pos {R : ℝ} (hR : 1 ≤ R) : 0 < slope R :=
  mul_pos (by norm_num) (log_pos (by linarith))

lemma large_diss {R : ℝ} (hR : 1 ≤ R) {s : Finset ℤ} (h : (s.card:ℝ) ≤ R * dim s) :
    ∃ Q ⊆ s, AddDissociated (Q : Set ℤ) ∧ (s.card:ℝ) ≤ 2*R * slope R * Q.card := by
  classical
  let D := s.powerset.filter fun Q : Finset ℤ => AddDissociated (Q : Set ℤ)
  obtain ⟨Q,hq,hmax⟩ := D.exists_max_image Finset.card (by exact ⟨∅,by simp [D]⟩)
  have hm (B : Finset ℤ) (hB : B ⊆ s) (hd : AddDissociated (B : Set ℤ)) : B.card ≤ Q.card :=
    hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB,hd⟩)
  have hR0 : 0 < R := by linarith
  have ht : exp (-(slope R)) ≤ ((4*R)⁻¹)^2 := by
    rw [exp_neg,slope,two_mul,exp_add,exp_log (by positivity),inv_pow,sq]
  have hb : dim s ≤ 2*(4*R)⁻¹*s.card + Q.card*slope R :=
    (log_le_iff_le_exp (sums_pos s)).mpr (sums_bound (by positivity) (slope_pos hR) ht hm)
  obtain ⟨hsub,hd⟩ := mem_filter.mp hq
  refine ⟨Q,mem_powerset.mp hsub,hd,?_⟩
  have he : R * (2*(4*R)⁻¹*s.card) = (s.card:ℝ)/2 := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left hb hR0.le,h,he]

structure Dense (E : Set ℤ) (R : ℝ) (P : Finset ℤ) : Prop where
  sub : (P : Set ℤ) ⊆ E
  nz : 0 ∉ P
  ne : P.Nonempty
  large : R * dim P ≤ P.card
  minimal : ∀ U ⊂ P, (U.card:ℝ) ≤ R * dim U

theorem exists_dense {E : Set ℤ} (hE : ¬Sid E) {R : ℝ} (hR : 1 ≤ R) :
    ∃ P, Dense E R P := by
  have hR0 : 0 < R := by linarith
  have hp := slope_pos hR
  have hex : ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E \ {0} ∧ R * dim s < s.card := by
    by_contra! h
    apply hE
    apply sid_of_density (δ := (2*R*slope R)⁻¹) (by positivity)
    intro s hs
    obtain ⟨Q,hq,hd,hb⟩ := large_diss hR (h s hs)
    exact ⟨Q,hq,hd,(inv_mul_le_iff₀ (by positivity)).mpr hb⟩
  obtain ⟨s,hs,h⟩ := hex
  let D := s.powerset.filter fun u => R * dim u < u.card
  obtain ⟨P,hP,hmin⟩ := D.exists_min_image Finset.card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h⟩⟩
  obtain ⟨hsub,hbig⟩ := mem_filter.mp hP
  have hs' : (P : Set ℤ) ⊆ E \ {0} := (show (P : Set ℤ) ⊆ s from mem_powerset.mp hsub).trans hs
  have hn : P.Nonempty := by
    have hh := lt_of_le_of_lt (mul_nonneg hR0.le (dim_nonneg P)) hbig
    exact card_pos.mp (by exact_mod_cast hh)
  refine ⟨P,fun x hx => (hs' hx).1,fun hz => (hs' hz).2 rfl,hn,hbig.le,?_⟩
  intro U hU
  by_contra! hf
  exact (card_lt_card hU).not_ge (hmin U (mem_filter.mpr
    ⟨mem_powerset.mpr (hU.1.trans (mem_powerset.mp hsub)),hf⟩))

lemma dim_mono {s t : Finset ℤ} (h : s ⊆ t) : dim s ≤ dim t :=
  log_le_log (sums_pos _) (Nat.cast_le.mpr (card_le_card (image_mono _ (powerset_mono.mpr h))))

lemma Dense.extract {E : Set ℤ} {R : ℝ} {P U : Finset ℤ} (hP : Dense E R P) (hR : 2 ≤ R)
    (hu : U ⊆ P) {b : ℝ} (hb : 1 ≤ b) (h : (P.card:ℝ) ≤ b * U.card) :
    ∃ Q ⊆ U, AddDissociated (Q : Set ℤ) ∧ dim P ≤ 4 * b * slope (2*R) * Q.card := by
  have hr : 0 < R := by linarith
  have hn : (U.card:ℝ) ≤ (2*R) * dim U := by
    rcases eq_or_ne U P with rfl|hne
    · obtain ⟨x,hx⟩ := hP.ne
      have hh := (hP.minimal _ (erase_ssubset hx)).trans
        (mul_le_mul_of_nonneg_left (dim_mono (erase_subset x U)) hr.le)
      have hd : 1 ≤ R * dim U := by nlinarith [dim_lb hP.ne hP.nz]
      have he : (U.card:ℝ) = (U.erase x).card + 1 := by
        exact_mod_cast (card_erase_add_one hx).symm
      linarith only [hh, hd, he]
    · have hsmall := hP.minimal U (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hne⟩)
      linarith only [hsmall,Nat.cast_nonneg (α := ℝ) U.card]
  obtain ⟨Q,hq,hq',hq''⟩ := large_diss (by linarith : 1 ≤ 2*R) hn
  refine ⟨Q,hq,hq',?_⟩
  apply le_of_mul_le_mul_left _ hr
  linarith only [hP.large,h,mul_le_mul_of_nonneg_left hq'' (by linarith : 0 ≤ b)]

end Green411
