module

public import Dichotomy.Dense
public import Dichotomy.Averages

/-! A density bounded by the size of the subset sum set. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Sidon.Arithmetic
open scoped ComplexConjugate BigOperators
namespace Green411

def overlaps (s : Finset ℤ) (n : ℤ) := s.filter (fun a => a+n ∈ s)

lemma raw_corr (s : Finset ℤ) (n : ℤ) :
    (∫ x, ((‖raw s x‖^2 : ℝ) : ℂ) * χ n x ∂H) = ((overlaps s n).card : ℂ) := by
  have he (x : T) : ((‖raw s x‖^2 : ℝ) : ℂ) * χ n x =
      ∑ a ∈ s, ∑ b ∈ s, χ (a+n) x * conj (χ b x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_right_comm]
    simp only [raw, map_sum, χ_add, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  have hh (a : ℤ) :
      (∫ x, ∑ b ∈ s, χ (a+n) x * conj (χ b x) ∂H) = if a+n ∈ s then 1 else 0 := by
    rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
    simp [orthog]
  simp [hh,overlaps]

lemma overlaps_sums {P : Finset ℤ} {n : ℤ} (hn : n ∈ P) :
    (sums P).card ≤ 2*(overlaps (sums P) n).card := by
  let S := overlaps (sums P) n
  have hs : sums P ⊆ S ∪ S.image (· + n) := by
    intro x hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    have h := mem_powerset.mp hA
    by_cases ha : n ∈ A
    · have h' : (∑ i ∈ A.erase n, i) ∈ S := by
        apply mem_filter.mpr
        exact ⟨mem_image.mpr ⟨A.erase n, mem_powerset.mpr ((erase_subset _ _).trans h), rfl⟩,
          mem_image.mpr ⟨A,hA,(sum_erase_add _ _ ha).symm⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨_,h',sum_erase_add _ _ ha⟩)
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨A,hA,rfl⟩,mem_image.mpr ⟨insert n A,mem_powerset.mpr
        (insert_subset hn h),?_⟩⟩
      rw [sum_insert ha,add_comm]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

def kernel (P : Finset ℤ) : Law where
  f x := ‖raw (sums P) x‖^2 / (sums P).card
  cont := by fun_prop
  nn := fun x => by positivity
  mass := by rw [integral_div, raw_square,div_self (sums_pos P).ne']

lemma kernel_bound (P : Finset ℤ) (x : T) : (kernel P).f x ≤ exp (dim P) := by
  rw [exp_dim]
  unfold kernel
  simp only
  rw [div_le_iff₀ (sums_pos P), ← sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [raw, norm_χ, sum_const, nsmul_eq_mul, mul_one] using
    (norm_sum_le (sums P) (fun n => χ n x))

lemma kernel_cf (P : Finset ℤ) (n : ℤ) :
    (kernel P).cf n = (((overlaps (sums P) n).card / ((sums P).card : ℝ) : ℝ) : ℂ) := by
  simp only [Law.cf,kernel,Complex.ofReal_div,div_mul_eq_mul_div,integral_div,raw_corr,
    Complex.ofReal_natCast]

lemma kernel_real {P : Finset ℤ} {n : ℤ} (hn : n ∈ P) : 1/2 ≤ ((kernel P).cf n).re := by
  rw [kernel_cf, Complex.ofReal_re, le_div_iff₀ (sums_pos P)]
  have he : ((sums P).card:ℝ) ≤ 2 * (overlaps (sums P) n).card := by
    exact_mod_cast overlaps_sums hn
  linarith

def rotor : Law where
  f x := 1 + cosi 1 x
  cont := by fun_prop
  nn x := by linarith [neg_le_cosi 1 x]
  mass := by rw [integral_add (integrable_const _) (int_cont (cont_cosi 1)),
    int_cosi (by decide : (1:ℤ) ≠ 0)]; simp

lemma rotor_bound (x : T) : rotor.f x ≤ 2 := by
  change 1 + cosi 1 x ≤ 2
  linarith [cosi_le 1 x]

lemma rotor_cf : rotor.cf 1 = 1/2 := by
  have he (x : T) : (rotor.f x : ℂ) * χ 1 x = χ 1 x + (χ 2 x + 1) / 2 := by
    change ((1 + (χ 1 x).re : ℝ) : ℂ) * χ 1 x = _
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj,
      show χ 2 x = χ 1 x * χ 1 x from χ_add 1 1 x]
    linear_combination (norm := ring) (1/2 : ℂ) * conj_χ 1 x
  unfold Law.cf
  simp_rw [he]
  rw [integral_add (int_cont (cont_χ _)) (int_cont (by fun_prop)),integral_div,
    integral_add (int_cont (cont_χ _)) (integrable_const _)]
  norm_num [int_char]

end Green411
