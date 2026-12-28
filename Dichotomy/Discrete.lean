module

public import Dichotomy.Word

/-! Finite laws on the integer group. The declared support may include zero weights. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Green411

structure Discrete where
  S : Finset ℤ
  p : ℤ → ℝ
  nn : ∀ i, 0 ≤ p i
  off : ∀ i, i ∉ S → p i = 0
  total : ∑ i ∈ S, p i = 1

namespace Discrete
variable (Q R : Discrete)
def av (f : ℤ → ℝ) := ∑ i ∈ Q.S, Q.p i * f i

@[simp] lemma av_const (c : ℝ) : Q.av (fun _ => c) = c := by rw [av,← sum_mul,Q.total,one_mul]

lemma av_add (f g : ℤ → ℝ) : Q.av (fun i => f i + g i) = Q.av f + Q.av g := by
  simp only [av,mul_add,sum_add_distrib]

lemma av_sub (f g : ℤ → ℝ) : Q.av (fun i => f i - g i) = Q.av f - Q.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

lemma av_lmul (c : ℝ) (f : ℤ → ℝ) : Q.av (fun i => c * f i) = c * Q.av f := by
  simp only [av,Finset.mul_sum,mul_left_comm c]

lemma av_rmul (f : ℤ → ℝ) (c : ℝ) : Q.av (fun i => f i * c) = Q.av f * c := by
  simp only [av,Finset.sum_mul,mul_assoc]

lemma av_mono {f g : ℤ → ℝ} (h : ∀ i, f i ≤ g i) : Q.av f ≤ Q.av g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (Q.nn i))

lemma av_le {f : ℤ → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : Q.av f ≤ c :=
  (Q.av_mono h).trans_eq (Q.av_const _)

lemma av_sq (f : ℤ → ℝ) : Q.av f ^ 2 ≤ Q.av (fun i => f i ^ 2) := by
  have hh := Q.av_mono (f := fun i => 2 * Q.av f * f i - Q.av f ^ 2) (g := fun i => f i^2)
    (fun i => by nlinarith only [sq_nonneg (f i-Q.av f)])
  rw [av_sub,av_lmul,av_const] at hh
  linarith

lemma commute (f : ℤ → ℤ → ℝ) :
    Q.av (fun i => R.av (fun j => f i j)) = R.av (fun j => Q.av (fun i => f i j)) := by
  simp only [av,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def origin : Discrete where
  S := {0}
  p i := if i = 0 then 1 else 0
  nn := fun _ => by split <;> simp
  off := by intro i hi; simp_all
  total := by simp

@[simp] lemma av_origin (f : ℤ → ℝ) : origin.av f = f 0 := by simp [av,origin]

def pool := Q.S ×ˢ R.S
def combine (x : ℤ × ℤ) := x.1+x.2
def convolution := (Q.pool R).image combine
def amt (n : ℤ) := ∑ z ∈ Q.pool R with combine z = n, Q.p z.1 * R.p z.2

lemma amt_sum (f : ℤ → ℝ) :
    (∑ n ∈ Q.convolution R, Q.amt R n * f n) =
    Q.av (fun i => R.av (fun j => f (i+j))) := by
  have hh : ∀ z ∈ Q.pool R, combine z ∈ Q.convolution R := fun z hz => mem_image_of_mem _ hz
  have he := sum_fiberwise_of_maps_to hh (fun z => Q.p z.1 * R.p z.2 * f (combine z))
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro n _
    rw [amt,Finset.sum_mul]
    exact sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2])
  · simp only [pool,combine,sum_product,av,Finset.mul_sum,mul_assoc]

def conv : Discrete where
  S := Q.convolution R
  p := Q.amt R
  nn n := sum_nonneg fun _ _ => mul_nonneg (Q.nn _) (R.nn _)
  off := by
    intro i hi
    apply sum_eq_zero
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact (hi (mem_image.mpr ⟨_,hz,he⟩)).elim
  total := by simpa using Q.amt_sum R (fun _ => 1)

lemma av_conv (f : ℤ → ℝ) :
    (Q.conv R).av f = Q.av (fun i => R.av (fun j => f (i+j))) := Q.amt_sum R f

def walk : ℕ → Discrete
  | 0 => origin
  | k+1 => Q.conv (walk k)

lemma av_walk (k : ℕ) (f : ℤ → ℝ) :
    (Q.walk (k+1)).av f = Q.av (fun i => (Q.walk k).av (fun j => f (i+j))) := by
  rw [walk,av_conv]

lemma word_walk {a : ℕ → ℤ} {s : Finset ℕ} {N : ℕ} (h : ∀ i ∈ Q.S, Word a s N i)
    (k : ℕ) : ∀ i ∈ (Q.walk k).S, Word a s (k*N) i := by
  induction k with
  | zero =>
    intro i hi
    have hi' : i = 0 := by simpa [walk,origin] using hi
    rw [hi']
    exact Word.zero _ _ _
  | succ k ih =>
    intro i hi
    rw [walk] at hi
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rw [add_mul,one_mul,add_comm]
    exact (h x hx).add (ih y hy)

lemma shifted_sum (t : ℤ) : (∑ i ∈ Q.S, Q.p (i+t)) ≤ 1 := by
  have hinj : Set.InjOn (· + t) (Q.S:Set ℤ) := by intro i _ j _ e; exact add_right_cancel e
  rw [← sum_image hinj (f := Q.p)]
  let A := Q.S.image (· + t)
  have he : (∑ i ∈ Q.S, Q.p i) = ∑ i ∈ A ∪ Q.S, Q.p i :=
    sum_subset subset_union_right (fun i _ hi => Q.off _ hi)
  exact (sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => Q.nn i)).trans_eq
    (he.symm.trans Q.total)

end Discrete
end Green411
