module

public import Dichotomy.Overlap
public import Dichotomy.Trunc

/-! Squaring a polynomial and comparing correlations with overlap. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma cauchy_count {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

def squarePoly (A : Finset ℤ) (c : ℤ → ℂ) (x : T) := ‖poly A c x‖^2
@[fun_prop] lemma cont_squarePoly (A : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (squarePoly A c) := by unfold squarePoly; fun_prop

variable {A : Finset ℤ} {c : ℤ → ℂ}

lemma corr_formula (hc : ∀ i, i ∉ A → c i = 0) (n : ℤ) :
    (∫ x, (squarePoly A c x:ℂ) * χ n x ∂H) = ∑ i ∈ A, c i * conj (c (i+n)) := by
  have he (x : T) : (squarePoly A c x:ℂ) * χ n x =
      ∑ i ∈ A, ∑ j ∈ A, c i * conj (c j) * (χ (i+n) x * conj (χ j x)) := by
    rw [squarePoly,Complex.ofReal_pow,← Complex.mul_conj',mul_right_comm]
    unfold poly
    rw [map_sum,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [χ_add,map_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => int_cont (by fun_prop))]
  simp only [integral_const_mul,orthog,mul_ite,mul_one,mul_zero,sum_ite_eq]
  split
  · rfl
  · rename_i h; simp [hc _ h]

lemma mass_square (hc : ∀ i, i ∉ A → c i = 0) :
    mass (squarePoly A c) = ∑ i ∈ A, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [χ_zero,mul_one,integral_complex_ofReal,add_zero,Complex.mul_conj',
    Complex.ofReal_sum,Complex.ofReal_pow,mass] using corr_formula hc 0

def spectralLaw (A : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ i, i ∉ A → c i = 0)
    (hm : 0 < mass (squarePoly A c)) : Discrete where
  S := A
  p i := ‖c i‖^2 / mass (squarePoly A c)
  nn _ := by positivity
  off := by intro i hi; simp [hc _ hi]
  total := by rw [← sum_div,← mass_square hc,div_self hm.ne']

lemma spectral_affinity (hc : ∀ i, i ∉ A → c i = 0) (hm : 0 < mass (squarePoly A c)) (n : ℤ) :
    moment (squarePoly A c) n ≤ (spectralLaw A c hc hm).affinity n * mass (squarePoly A c) := by
  have he : moment (squarePoly A c) n = (∑ i ∈ A, c i * conj (c (i+n))).re := by
    rw [← corr_formula hc n,← int_re (by fun_prop)]
    simp [moment,cosi]
  rw [he]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
  rw [Discrete.affinity,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  change _ = √(‖c i‖^2 / mass (squarePoly A c)) *
    √(‖c (i+n)‖^2 / mass (squarePoly A c)) * _
  rw [norm_mul,Complex.norm_conj,sqrt_div (sq_nonneg _),sqrt_div (sq_nonneg _),
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),div_mul_div_comm,← sq,sq_sqrt hm.le,
    div_mul_cancel₀ _ hm.ne']

namespace Discrete
variable (Q : Discrete)
def root (i : ℤ) : ℂ := √(Q.p i)

lemma root_off (i : ℤ) (hi : i ∉ Q.S) : Q.root i = 0 := by simp [root,Q.off i hi]

lemma root_mass : mass (squarePoly Q.S Q.root) = 1 := by
  rw [mass_square Q.root_off]
  refine Eq.trans (sum_congr rfl ?_) Q.total
  intro i _
  simp [root,sq_sqrt (Q.nn i)]

def density : Law where
  f := squarePoly Q.S Q.root
  cont := cont_squarePoly _ _
  nn _ := sq_nonneg _
  mass := Q.root_mass

lemma density_cf (n : ℤ) : Q.density.cf n = (Q.affinity n:ℂ) := by
  change (∫ x, (squarePoly Q.S Q.root x:ℂ) * χ n x ∂H) = _
  rw [corr_formula Q.root_off]
  simp [affinity,root]

lemma density_bound (x : T) : Q.density.f x ≤ Q.S.card := by
  have hh := cauchy_count Q.S (fun i => ‖Q.root i‖)
  rw [← mass_square Q.root_off,Q.root_mass,mul_one] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) (poly_bound Q.S Q.root x) 2).trans hh

end Discrete

theorem finite_spectrum (a : ℕ → ℤ) {s : Finset ℕ} (hs : s.Nonempty)
    {L δ : ℝ} (hL : 100 ≤ L) (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ Q : Discrete, (∀ n ∈ Q.S, Word a s (budget s.card L) n) ∧
      ∀ n, hit a (δ/2) n s → δ/32 ≤ Q.affinity n := by
  obtain ⟨A,b,hA,hp,hb⟩ := truncate a hs hL hl hd
  let c (n : ℤ) := if n ∈ A then b n else 0
  have hc : ∀ i, i ∉ A → c i = 0 := fun _ hi => by simp [c,hi]
  have he : poly A b = poly A c := extend_poly Subset.rfl b
  rw [he] at hp hb
  refine ⟨spectralLaw A c hc hp,hA,?_⟩
  intro n hn
  exact le_of_mul_le_mul_right ((hb n hn).trans (spectral_affinity hc hp n)) hp

end Green411
