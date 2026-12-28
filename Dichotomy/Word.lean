module

public import Dichotomy.Averages
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Counting signed sums with a bound on total multiplicity. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Green411

def Word (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (z : ℤ) : Prop :=
  ∃ c : ℕ → ℤ, (∑ i ∈ s, (c i).natAbs) ≤ N ∧ (∑ i ∈ s, c i * a i) = z

variable {a : ℕ → ℤ} {s : Finset ℕ} {N M : ℕ} {x y : ℤ}

lemma Word.zero (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) : Word a s N 0 :=
  ⟨0,by simp⟩

lemma Word.add (hx : Word a s N x) (hy : Word a s M y) : Word a s (N+M) (x+y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  refine ⟨fun i => c i+d i,?_,by simp only [add_mul,sum_add_distrib]⟩
  apply le_trans (sum_le_sum (s := s) fun i _ => Int.natAbs_add_le (c i) (d i))
  rw [sum_add_distrib]
  exact Nat.add_le_add hc hd

lemma Word.neg (hx : Word a s N x) : Word a s N (-x) := by
  obtain ⟨c,hc,rfl⟩ := hx
  exact ⟨fun i => -c i, by simpa using hc,by simp⟩

lemma Word.gen {i : ℕ} (hi : i ∈ s) (a : ℕ → ℤ) : Word a s 1 (a i) := by
  refine ⟨fun j => if j = i then 1 else 0,?_,?_⟩
  · simp [apply_ite Int.natAbs,hi]
  · simp [ite_mul,hi]

lemma Word.insert {i : ℕ} (hi : i ∉ s) (hx : Word a s N x) : Word a (insert i s) N x := by
  obtain ⟨c,hc,rfl⟩ := hx
  let d := Function.update c i 0
  have he (j : ℕ) (hj : j ∈ s) : d j = c j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨d,?_,?_⟩
  · rw [sum_insert hi,show d i = 0 from Function.update_self _ _ _,Int.natAbs_zero,zero_add]
    exact (sum_congr rfl fun j hj => congrArg Int.natAbs (he j hj)).le.trans hc
  · rw [sum_insert hi,show d i = 0 from Function.update_self _ _ _,zero_mul,zero_add]
    exact sum_congr rfl fun j hj => by rw [he j hj]

lemma Word.sum {α : Type*} (u : Finset α) {v : α → ℤ} (h : ∀ i ∈ u, Word a s N (v i)) :
    Word a s (u.card*N) (∑ i ∈ u, v i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Word.zero a s 0
  | @insert i t hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (t.card*N)]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma weight_nat {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (N : ℕ) :
    (∑ k ∈ range (N+1), exp (-u*k)) ≤ 2/u := by
  let f (k : ℕ) := exp (-u*k)
  have he (k : ℕ) : u * f (k+1) ≤ f k - f (k+1) := by
    have hh : exp u * f (k+1) = f k := by
      unfold f
      rw [← exp_add]
      push_cast
      congr 1
      ring
    linarith only [hh,mul_le_mul_of_nonneg_right (add_one_le_exp u)
      (by unfold f; positivity : 0 ≤ f (k+1))]
  have hh : u * (∑ k ∈ range N, f (k+1)) ≤ 1 := by
    rw [Finset.mul_sum]
    apply le_trans (sum_le_sum fun k _ => he k)
    rw [sum_range_sub']
    simpa [f] using (sub_le_self (f 0) (by unfold f; positivity : 0 ≤ f N))
  change (∑ k ∈ range (N+1), f k) ≤ _
  rw [sum_range_succ',le_div_iff₀ hu,show f 0 = 1 by simp [f]]
  linarith only [hu',hh]

lemma weight_box {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    (∑ z ∈ box N, exp (-(exp (-b))*z.natAbs)) ≤ exp (b+2) := by
  let u := exp (-b)
  let f (z : ℤ) := exp (-u*z.natAbs)
  let L := (range (N+1)).image (fun i : ℕ => (i : ℤ))
  let R := (range (N+1)).image (fun i : ℕ => -(i : ℤ))
  have hs : box N ⊆ L ∪ R := by
    intro z hz
    rw [box,mem_Icc] at hz
    by_cases h : 0 ≤ z
    · exact mem_union_left _ (mem_image.mpr ⟨z.natAbs,mem_range.mpr (by omega),by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z.natAbs,mem_range.mpr (by omega),by omega⟩)
  have hu : 0 < u := exp_pos _
  have hu' : u ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hL : (∑ z ∈ L, f z) ≤ 2/u := by
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => (exp_pos _).le)) ?_
    simpa [f] using weight_nat hu hu' N
  have hR : (∑ z ∈ R, f z) ≤ 2/u := by
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => (exp_pos _).le)) ?_
    simpa [f] using weight_nat hu hu' N
  change (∑ z ∈ box N, f z) ≤ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (exp_pos _).le)) ?_
  have hi : 0 ≤ ∑ z ∈ L ∩ R, f z := sum_nonneg fun _ _ => (exp_pos _).le
  have he : 2/u + 2/u ≤ exp (b+2) := by
    unfold u
    rw [exp_neg,div_inv_eq_mul,exp_add]
    have h2 : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [add_one_le_exp 1]
    linarith only [mul_le_mul_of_nonneg_left h2 (exp_pos b).le]
  linarith only [sum_union_inter (f := f) (s₁ := L) (s₂ := R),hi,hL,hR,he]

theorem word_count {b : ℝ} (hb : 0 ≤ b) {A : Finset ℤ} (ha : ∀ z ∈ A, Word a s N z) :
    (A.card:ℝ) ≤ exp (s.card * (b+2) + exp (-b)*N) := by
  let u := exp (-b)
  let weight (z : ℤ) := exp (-u*z.natAbs)
  have hc (z : ℤ) : ∃ c : ℕ → ℤ, z ∈ A →
      (∑ i ∈ s, (c i).natAbs) ≤ N ∧ (∑ i ∈ s, c i * a i) = z := by
    by_cases hz : z ∈ A
    · obtain ⟨c,hc⟩ := ha z hz
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose c hc using hc
  let e (z : ℤ) (i : ↥s) := c z i.val
  let D : Finset (↥s → ℤ) := Fintype.piFinset (fun _ => box N)
  let w (v : ↥s → ℤ) := ∏ i, weight (v i)
  have hi : Set.InjOn e (A : Set ℤ) := by
    intro x hx y hy he
    rw [← (hc x hx).2,← (hc y hy).2]
    exact sum_congr rfl fun i h => by rw [show c x i = c y i from congrFun he ⟨i,h⟩]
  have hs : A.image e ⊆ D := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := (single_le_sum (f := fun j => (c z j).natAbs)
      (fun _ _ => Nat.zero_le _) i.property).trans (hc z hz).1
    change c z i.val ∈ box N
    rw [box,mem_Icc]
    omega
  have hw (z : ℤ) (hz : z ∈ A) : exp (-u*N) ≤ w (e z) := by
    change _ ≤ ∏ i ∈ s.attach, weight (c z i.val)
    rw [prod_attach s (fun i => weight (c z i))]
    unfold weight
    rw [← exp_sum,← Finset.mul_sum,← Nat.cast_sum,exp_le_exp]
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hc z hz).1) (neg_nonpos.mpr (exp_pos _).le)
  have hcnt := sum_le_sum_of_injOn (s := A) (t := D) (f := fun _ => exp (-u*N)) (g := w)
    e hi hs hw (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul] at hcnt
  have hub : (∑ v ∈ D, w v) ≤ exp (s.card*(b+2)) := by
    unfold D w
    rw [sum_prod_piFinset _ (fun _ : ↥s => weight),prod_const,card_univ,Fintype.card_coe,
      exp_natCast_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (weight_box hb N) _
  apply le_of_mul_le_mul_right _ (exp_pos (-u*N))
  refine (hcnt.trans hub).trans_eq ?_
  rw [← exp_add]
  unfold u
  congr 1
  ring

end Green411
