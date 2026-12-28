module

public import Dichotomy.Diagonal

/-! Combining the two Gram estimates for an arbitrary finite family of shifts. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411.Rows

variable {E : Set ℤ} {m : ℕ} (D : Rows E m)
def packet (y : T) := ∑ i ∈ D.centers, χ i y * D.X i y
def noise (t : ℝ) (x : T) := (∑ i ∈ D.centers, ‖D.X i x‖) + D.error t x
def matrix (d : ℤ → T) (y : T) (a i : ℤ) := χ i (d a) * D.X i (y+d a)

lemma gram_cross (d : ℤ → T) (y : T) (a b : ℤ) :
    gram D.centers (D.matrix d y) a b = D.cross (d a - d b) (y+d a,y+d b) := by
  apply sum_congr rfl
  intro i _
  simp only [matrix,map_mul,χ_minus]
  ring

lemma packet_matrix (d : ℤ → T) (y : T) (a : ℤ) :
    (∑ i ∈ D.centers, χ i y * D.matrix d y a i) = D.packet (y+d a) := by
  simp only [packet,matrix,χ_plus,mul_assoc]

lemma diagonal_sum (hm : 0 < m) (A : Finset ℤ) (d : ℤ → T) (y : T) (z : ℤ → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    (∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ D.centers, ‖D.matrix d y a i‖^2) ≤
      D.centers.card + offSum A (fun a b => ∑ i ∈ D.centers, ‖D.X i (d a - d b)‖) := by
  have he (a : ℤ) (i : ℤ) : ‖D.matrix d y a i‖ = ‖D.X i (y+d a)‖ := by
    rw [matrix,norm_mul,norm_χ,one_mul]
  have h (a : ℤ) (_ : a ∈ A) :
      ‖z a‖^2 * (∑ i ∈ D.centers, ‖D.matrix d y a i‖^2) ≤
      ∑ i ∈ D.centers, ‖D.X i (y+d a)‖^2 := by
    simp_rw [he]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hz a))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hi (i : ℤ) (hi : i ∈ D.centers) :
      (∑ a ∈ A, ‖D.X i (y+d a)‖^2) ≤ 1 + offSum A (fun a b => ‖D.X i (d a-d b)‖) :=
    diagonal (J := D.row i) (by rwa [D.size i hi]) A d y
  refine (sum_le_sum hi).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,off_comm A D.centers
    (fun i a b => ‖D.X i (d a - d b)‖)]

lemma cross_sum {t : ℝ} (ht : 0 < t) (A : Finset ℤ) (d : ℤ → T) (y : T) (z : ℤ → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram D.centers (D.matrix d y) a b‖) ≤
      offSum A (fun a b => D.error t (d a-d b)) := by
  apply off_mono
  intro a _ b _
  rw [D.gram_cross]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (D.cross_bound ht _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hz _)

theorem packet_bound (hm : 0 < m) {t : ℝ} (ht : 0 < t) (A : Finset ℤ) (d : ℤ → T) (y : T) :
    (∑ a ∈ A, ‖D.packet (y+d a)‖)^2 ≤
      D.centers.card * (D.centers.card + offSum A (fun a b => D.noise t (d a-d b))) := by
  let z (a : ℤ) := sgn (D.packet (y+d a))
  have hz (a : ℤ) : ‖z a‖ ≤ 1 := sgn_bound _
  have hh := gram_bound D.centers A (D.matrix d y) z (fun i => χ i y) (fun _ _ => norm_χ _ _)
  have he (a : ℤ) : z a * (∑ i ∈ D.centers, χ i y * D.matrix d y a i) =
      (‖D.packet (y+d a)‖ : ℂ) := by rw [D.packet_matrix]; exact sgn_mul _
  simp_rw [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply le_trans (add_le_add (D.diagonal_sum hm A d y z hz) (D.cross_sum ht A d y z hz))
  rw [add_assoc, ← off_add]
  exact le_rfl

@[fun_prop] lemma cont_noise (t : ℝ) : Continuous (D.noise t) := by unfold noise; fun_prop

theorem mean_noise (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hb : D.height ≤ t^2 * D.centers.card) :
    (∫ x, D.noise t x ∂H) ≤ D.centers.card * (1/√(m:ℝ) + 150*t) := by
  unfold noise
  rw [integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
  have hh (i : ℤ) (hi : i ∈ D.centers) : (∫ x, ‖D.X i x‖ ∂H) ≤ 1/√(m:ℝ) := by
    have hu := mean_unitRow (A := D.row i) (by rw [D.size i hi]; omega)
    rw [D.size i hi] at hu
    exact hu
  refine (add_le_add (sum_le_sum hh) (D.mean_error hm ht ht' hb)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Green411.Rows
