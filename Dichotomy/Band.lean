module

public import Dichotomy.Word
public import Dichotomy.Comparison

/-! Spectral support and uniform approximation of a product of reciprocals. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def Band (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (f : T → ℂ) : Prop :=
  ∃ (A : Finset ℤ) (c : ℤ → ℂ), (∀ n ∈ A, Word a s N n) ∧ f = poly A c

variable {a : ℕ → ℤ} {s : Finset ℕ} {N : ℕ} {f g : T → ℂ}

lemma Band.const (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (c : ℂ) :
    Band a s N (fun _ => c) := by
  exact ⟨{0},fun _ => c,by simpa using Word.zero a s N,by ext; simp [poly]⟩

lemma Band.add (hf : Band a s N f) (hg : Band a s N g) :
    Band a s N (fun x => f x + g x) := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  obtain ⟨B,d,hB,rfl⟩ := hg
  refine ⟨A ∪ B,fun n => (if n ∈ A then c n else 0) + (if n ∈ B then d n else 0),?_,?_⟩
  · intro n hn
    exact (mem_union.mp hn).elim (hA n) (hB n)
  · rw [extend_poly (subset_union_left (s₂ := B)) c,extend_poly (subset_union_right (s₁ := A)) d]
    ext x
    simp [poly,add_mul,sum_add_distrib]

lemma Band.shift (hf : Band a s N f) {i : ℤ} (hi : Word a s 1 i) (w : ℂ) :
    Band a s (N+1) (fun x => w * (f x * χ i x)) := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  refine ⟨A.image (· + i),fun n => w * c (n-i),?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact (hA k hk).add hi
  · funext x
    unfold poly
    rw [sum_image (by intro j _ k _ e; exact add_right_cancel e),Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [add_sub_cancel_right,χ_add]
    ring

lemma Band.step (hf : Band a s N f) {i : ℕ} (hi : i ∈ s) :
    Band a s (N+1) (fun x => (stepCos (a i) x:ℂ) * f x) := by
  have hh := (hf.shift (Word.gen hi a) (1/8)).add (hf.shift (Word.gen hi a).neg (1/8))
  convert hh using 1
  funext x
  unfold stepCos cosi
  rw [Complex.ofReal_mul,Complex.re_eq_add_conj,χ_neg]
  push_cast
  ring

lemma Band.insert (hf : Band a s N f) {i : ℕ} (hi : i ∉ s) : Band a (insert i s) N f := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  exact ⟨A,c,fun n hn => (hA n hn).insert hi,rfl⟩

lemma invCos_le (n : ℤ) (x : T) : invCos n x ≤ 2 := by
  unfold invCos
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (step_lt _ _))]
  linarith only [(abs_le.mp (step_abs n x)).2]

lemma invCos_low (n : ℤ) (x : T) : 1/2 ≤ invCos n x := by
  unfold invCos
  rw [← one_div (1-stepCos n x),le_div_iff₀ (sub_pos.mpr (step_lt _ _))]
  linarith only [(abs_le.mp (step_abs n x)).1]

lemma geo_le (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : geo a s x ≤ 2^s.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => (invCos_pos _ _).le) (fun _ _ => invCos_le _ _)

lemma geo_low (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : (1/2:ℝ)^s.card ≤ geo a s x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by norm_num) (fun _ _ => invCos_low _ _)

lemma geo_rec (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    geo a (insert i s) x = geo a s x + stepCos (a i) x * geo a (insert i s) x := by
  rw [geo_insert a hi,invCos]
  have h := (sub_pos.mpr (step_lt (a i) x)).ne'
  field_simp
  ring

def Approx (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (f : T → ℝ) : Prop :=
  Continuous f ∧ Band a s N (fun x => (f x:ℂ)) ∧ ∀ x, |geo a s x - f x| ≤ 2^s.card / 2^N

theorem approx_geo (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) : ∃ f, Approx a s N f := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    refine ⟨fun _ => 1,continuous_const,Band.const _ _ _ _,?_⟩
    intro x
    simp [geo]
  | @insert i s hi ih =>
    induction N with
    | zero =>
      refine ⟨fun _ => 0,continuous_const,Band.const _ _ _ _,?_⟩
      intro x
      rw [sub_zero,abs_of_pos (geo_pos _ _ _),pow_zero,div_one]
      exact geo_le _ _ _
    | succ N hn =>
      obtain ⟨f,hf,hb,he⟩ := ih (N+1)
      obtain ⟨g,hg,hc,hd⟩ := hn
      refine ⟨fun x => f x + stepCos (a i) x * g x,by fun_prop,?_,?_⟩
      · simp only [Complex.ofReal_add,Complex.ofReal_mul]
        exact (hb.insert hi).add (hc.step (mem_insert_self _ _))
      intro x
      have hh : geo a (insert i s) x - (f x + stepCos (a i) x * g x) =
          (geo a s x - f x) + stepCos (a i) x * (geo a (insert i s) x - g x) := by
        linear_combination (norm := ring) geo_rec a hi x
      rw [hh]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (he x) (mul_le_mul (step_abs _ _) (hd x) (abs_nonneg _) (by norm_num))).trans ?_
      rw [card_insert_of_notMem hi,pow_succ,pow_succ]
      exact le_of_eq (by ring)

end Green411
