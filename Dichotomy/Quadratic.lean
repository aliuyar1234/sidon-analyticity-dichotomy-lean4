module

public import Dichotomy.Slow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quadratic phases with a uniform test bound for the inverse correction. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

def quad (z : ℂ) := 1 + z + z^2/2

lemma TestBound.tail3 {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ} (h : TestBound E v M)
    (hm : 0 ≤ M) (hm' : M ≤ 1) :
    TestBound E (fun n => Complex.exp (v n) - quad (v n)) (M^3) := by
  let c (n : ℕ) (z : ℂ) := z^n / n.factorial
  let d (n : ℕ) := M^n / (n.factorial:ℝ)
  have he (k : ℕ) : TestBound E (fun i => c k (v i)) (d k) := by
    simpa [c,d,div_eq_mul_inv,mul_comm] using (h.pow hm k).scaled (k.factorial:ℂ)⁻¹
  have hh (n : ℤ) : HasSum (fun j => c (j+3) (v n)) (Complex.exp (v n) - quad (v n)) := by
    have hh := (hasSum_nat_add_iff' 3).mpr (NormedSpace.expSeries_div_hasSum_exp (v n))
    rw [← Complex.exp_eq_exp_ℂ] at hh
    simpa [c,quad,sum_range_succ,Nat.factorial] using hh
  have hr : HasSum (fun j => d (j+3)) (exp M - ∑ j ∈ range 3, d j) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (hasSum_nat_add_iff' 3).mpr (NormedSpace.expSeries_div_hasSum_exp M)
  have hu : exp M - (∑ j ∈ range 3, d j) ≤ M^3 := by
    have hh := Real.exp_bound' hm hm' (by norm_num : 0 < 3)
    change exp M ≤ ∑ j ∈ range 3, d j + _ at hh
    norm_num [Nat.factorial] at hh
    linarith only [hh,pow_nonneg hm 3]
  refine TestBound.mono ?_ hu
  exact TestBound.limit (l := atTop) (v' := fun k i => ∑ j ∈ range k, c (j+3) (v i))
    (M' := fun k => ∑ j ∈ range k, d (j+3))
    (fun k => TestBound.fin_sum _ fun j _ => he (j+3))
    (fun n => (hh n).tendsto_sum_nat) hr.tendsto_sum_nat

lemma TestBound.invert {v : ℤ → ℂ} {M : ℝ} (h : TestBound Set.univ v M)
    (hm : 0 ≤ M) (hm' : M < 1) :
    TestBound Set.univ (fun n => (1 - v n)⁻¹) (1-M)⁻¹ := by
  apply TestBound.limit (l := atTop) (v' := fun k n => ∑ j ∈ range k, v n ^ j)
    (M' := fun k => ∑ j ∈ range k, M^j)
  · exact fun _ => TestBound.fin_sum _ fun j _ => h.pow hm j
  · intro n
    exact (hasSum_geometric_of_norm_lt_one
      (lt_of_le_of_lt (h.pointwise (Set.mem_univ n)) hm')).tendsto_sum_nat
  · exact (hasSum_geometric_of_lt_one hm hm').tendsto_sum_nat

def η : ℝ := 1 / 1000000000000
def γ₀ : ℝ := η^2 / 10000
def loss : ℝ := 2 * γ₀
def mainWt : ℝ := 1 - η^2/4
def sideWt : ℝ := η + η^2/4
def rot (x : ℝ) : ℂ := quad ((η:ℂ)*Complex.I*x)

lemma η_pos : 0 < η := by norm_num [η]
lemma η_le : η ≤ 1 := by norm_num [η]
lemma γ₀_pos : 0 < γ₀ := by norm_num [γ₀,η]
lemma loss_pos : 0 < loss := by norm_num [loss,γ₀,η]
lemma main_pos : 0 < mainWt := by norm_num [mainWt,η]
lemma side_pos : 0 < sideWt := by norm_num [sideWt,η]
lemma side_le_main : sideWt ≤ mainWt := by norm_num [sideWt,mainWt,η]
lemma main_lt : mainWt < 1 := by norm_num [mainWt,η]

def Recover (m : ℕ) (v : ℤ → ℂ) : Prop :=
  ∃ (u : ℤ → ℝ) (e : ℤ → ℂ), RealTest u m ∧ TestBound Set.univ e (exp (γ₀*m)) ∧
    ∀ n, v n * (phase (u n) * e n) = 1

lemma recover_zero : Recover 0 (fun _ => 1) := by
  refine ⟨fun _ => 0,fun _ => 1,?_,?_,?_⟩
  · simpa [RealTest] using TestBound.zero Set.univ
  · simpa using TestBound.one Set.univ
  · simp

lemma recover_rot {w : ℤ → ℝ} (hw : RealTest w 1) : Recover 1 (fun n => rot (w n)) := by
  let z (n : ℤ) := (η:ℂ)*Complex.I*w n
  let u (n : ℤ) := -η*w n
  have hz : TestBound Set.univ z η := by
    simpa only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos η_pos,
      mul_one] using TestBound.scaled hw ((η:ℂ) * Complex.I)
  have hn : TestBound Set.univ (fun n => - z n) η := by
    simpa using hz.scaled (-1)
  have hu : RealTest u 1 := TestBound.mono (hw.scale (-η)) (by
    rw [abs_neg,abs_of_pos η_pos,mul_one]; exact η_le)
  let r (n : ℤ) := (Complex.exp (z n) - quad (z n)) * Complex.exp (-z n)
  have hr : TestBound Set.univ r (3*η^3) := by
    have ht := hz.tail3 η_pos.le η_le
    refine (ht.mul (hn.exponential η_pos.le) (pow_nonneg η_pos.le _)).mono ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr η_le).trans (by linarith [exp_one_lt_d9])) (pow_nonneg η_pos.le _)
  have hm : 3*η^3 < 1 := by norm_num [η]
  have hi := hr.invert (by have := η_pos; positivity) hm
  refine ⟨u,fun n => (1-r n)⁻¹,?_,?_,?_⟩
  · simpa using hu
  · apply hi.mono
    refine le_trans ?_ (add_one_le_exp _)
    norm_num [γ₀,η]
  · intro n
    have hne : 1 - r n ≠ 0 := sub_ne_zero.mpr fun e => by
      have hh := (hr.pointwise (Set.mem_univ n)).trans_lt hm
      rw [←e,norm_one] at hh
      exact lt_irrefl _ hh
    have he : phase (u n) = Complex.exp (-z n) := by
      unfold phase u z
      push_cast
      congr 1
      ring
    rw [← mul_assoc,he,mul_inv_eq_one₀ hne]
    change quad (z n) * Complex.exp (-z n) = 1 - (Complex.exp (z n) - quad (z n))*_
    rw [sub_mul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    ring

lemma Recover.mul {m k : ℕ} {v d : ℤ → ℂ} (hv : Recover m v) (hd : Recover k d) :
    Recover (m+k) (fun n => v n * d n) := by
  obtain ⟨u,e,hu,he,h⟩ := hv
  obtain ⟨t,f,ht,hf,h'⟩ := hd
  refine ⟨fun n => u n + t n,fun n => e n * f n,?_,?_,?_⟩
  · simpa [RealTest] using TestBound.add hu ht
  · rw [Nat.cast_add,mul_add,exp_add]
    exact he.mul hf (exp_pos _).le
  · intro n
    rw [phase_add]
    calc
      _ = (v n * (phase (u n) * e n)) * (d n * (phase (t n) * f n)) := by ring
      _ = _ := by rw [h,h',mul_one]

theorem Recover.test {m : ℕ} {E : Set ℤ} {v : ℤ → ℂ} (hv : Recover m v) (hr : Rate E m γ₀) :
    ∃ d : ℤ → ℂ, TestBound E d (exp (loss*m)) ∧ ∀ n, v n * d n = 1 := by
  obtain ⟨u,e,hu,he,h⟩ := hv
  refine ⟨_,?_,h⟩
  rw [loss,two_mul,add_mul,exp_add]
  exact (hr u hu).mul (he.restrict (Set.subset_univ E)) (exp_pos _).le

end Green411
