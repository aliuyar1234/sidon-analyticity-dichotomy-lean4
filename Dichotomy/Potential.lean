module

public import Dichotomy.OneStep

/-! Iteration with a binomial potential. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def scale (m j : ℕ) := mainWt^(m-j) * sideWt^j
def level (m j : ℕ) : ℝ := m.choose j
def ladder (m : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range (m+1), level m j * f (scale m j)

lemma scale_pos (m j : ℕ) : 0 < scale m j :=
  mul_pos (pow_pos main_pos _) (pow_pos side_pos _)

lemma level_nn (m j : ℕ) : 0 ≤ level m j := Nat.cast_nonneg _
lemma level_pos {j m : ℕ} (hj : j ∈ range (m+1)) : 0 < level m j :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))

lemma pascal_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+2), level (m+1) j * f j) =
      ∑ j ∈ range (m+1), level m j * (f j + f (j+1)) := by
  rw [sum_range_succ']
  simp only [level,Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,one_mul,
    add_mul,mul_add,sum_add_distrib]
  have h : (∑ j ∈ range (m+1), (m.choose j : ℝ) * f j) =
      (∑ j ∈ range (m+1), (m.choose (j+1) : ℝ) * f (j+1)) + f 0 := by
    conv_rhs => rw [sum_range_succ]
    conv_lhs => rw [sum_range_succ']
    simp
  rw [h]
  ring

lemma ladder_succ (m : ℕ) (f : ℝ → ℝ) :
    ladder (m+1) f = ladder m (fun t => f (t*mainWt) + f (t*sideWt)) := by
  unfold ladder
  rw [pascal_sum m (fun j => f (scale (m+1) j))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [scale,scale,scale,show m+1-j = m-j+1 by omega,Nat.add_sub_add_right,pow_succ,pow_succ,
    mul_right_comm (mainWt^(m-j)) mainWt]
  simp only [mul_assoc]

lemma ladder_mono {m : ℕ} {f g : ℝ → ℝ} (h : ∀ t, 0 < t → f t ≤ g t) :
    ladder m f ≤ ladder m g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (scale_pos m j)) (level_nn _ _)

lemma ladder_step (m : ℕ) (P : Finset ℤ) (c : ℤ → ℂ) :
    ∃ x, ladder m (energy P (modulate c x)) ≤ ladder (m+1) (energy P c) := by
  have hi (j : ℕ) : Continuous (fun x => level m j * energy P (modulate c x) (scale m j)) :=
    continuous_const.mul (cont_energy _ _ _)
  have hc : Continuous (fun x => ladder m (energy P (modulate c x))) :=
    continuous_finsetSum _ (fun j _ => hi j)
  obtain ⟨x,hx⟩ := exists_le_avg (μ := H₂) hc
  refine ⟨x,hx.trans ?_⟩
  rw [ladder_succ]
  unfold ladder
  rw [integral_finsetSum _ fun j _ => int_cont (hi j)]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (energy_step _ _ _) (level_nn _ _)

theorem iter_energy (m : ℕ) (P : Finset ℤ) (c : ℤ → ℂ) :
    ∃ v, Recover m v ∧ energy P (fun n => c n * v n) 1 ≤ ladder m (energy P c) := by
  induction m generalizing c with
  | zero =>
    exact ⟨_,recover_zero,by simp [ladder,scale,level]⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := ladder_step m P c
    obtain ⟨v,hv,he⟩ := ih (modulate c x)
    refine ⟨_,hv.mul (recover_modulator x),?_⟩
    have hh : (fun n => c n * (v n * modulator x n)) = fun n => modulate c x n * v n := by
      funext n
      unfold modulate
      ring
    rw [hh]
    exact he.trans hx

def potential (P : Finset ℤ) (m : ℕ) (w : ℤ → ℝ) :=
  ladder m (fun t => log (part P w t))

theorem potential_upper (m : ℕ) {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) :
    ∃ v, Recover m v ∧ energy P (fun n => w n * v n) 1 ≤ potential P m w := by
  obtain ⟨v,hv,h⟩ := iter_energy m P (fun n => w n)
  exact ⟨v,hv,h.trans (ladder_mono fun _ ht => initial_energy hw ht.le)⟩

end Green411
