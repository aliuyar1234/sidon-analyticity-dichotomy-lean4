module

public import Dichotomy.Circle
public import Sidon.Union

/-! Specialization of the finite partition theorem and the union estimate to ℤ. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Green411

lemma diss_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Nonempty A] {s : Set A} (f : A →+ B) (hf : Function.Injective f)
    (hs : AddDissociated s) : AddDissociated (f '' s) := by
  classical
  let g := Function.invFun f
  have hgf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  have hfg : ∀ x ∈ f '' s, f (g x) = x := by
    rintro _ ⟨x, _, rfl⟩
    rw [hgf x]
  have lift (t : Finset B) (ht : (t : Set B) ⊆ f '' s) :
      ((t.image g : Finset A) : Set A) ⊆ s ∧ (t.image g).image f = t := by
    constructor
    · intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,he⟩ := ht hb
      rwa [← he, hgf a]
    · rw [image_image]
      exact (image_congr (g := id) (fun b hb => hfg b (ht hb))).trans image_id
  intro t ht u hu he
  obtain ⟨ht',htf⟩ := lift t ht
  obtain ⟨hu',huf⟩ := lift u hu
  have hh : t.image g = u.image g := by
    apply hs ht' hu'
    apply hf
    rw [map_sum, map_sum]
    change (∑ x ∈ t.image g, f x) = ∑ x ∈ u.image g, f x
    have h1 := sum_image (f := fun x : B => x) (s := t.image g) hf.injOn
    have h2 := sum_image (f := fun x : B => x) (s := u.image g) hf.injOn
    rw [htf] at h1
    rw [huf] at h2
    exact h1.symm.trans (he.trans h2)
  exact htf.symm.trans ((congrArg (Finset.image f) hh).trans huf)

abbrev GroupT := Multiplicative T
abbrev DualT := Sidon.Riesz.Dual GroupT

def embed : ℤ →+ DualT where
  toFun n := Additive.ofMul (show PontryaginDual GroupT from
    (show GroupT →ₜ* Circle from {
      toFun := fun x => AddCircle.toCircle (n • x.toAdd)
      map_one' := by change AddCircle.toCircle (n • (0:T)) = 1; simp
      map_mul' := by
        intro a b
        change AddCircle.toCircle (n • (a.toAdd + b.toAdd)) = _
        rw [smul_add, AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp
        ((continuous_zsmul n).comp continuous_toAdd)
    }))
  map_zero' := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    change AddCircle.toCircle ((0:ℤ) • x.toAdd) = 1
    simp
  map_add' := by
    intro n m
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    change AddCircle.toCircle ((n+m) • x.toAdd) =
      AddCircle.toCircle (n • x.toAdd) * AddCircle.toCircle (m • x.toAdd)
    rw [add_smul, AddCircle.toCircle_add]

@[simp] lemma embed_apply (n : ℤ) (x : GroupT) :
    Sidon.Riesz.char (embed n) x = χ n x.toAdd := rfl

lemma embed_inj : Function.Injective embed := by
  intro n m h
  by_contra hn
  have hp (x : T) : χ n x = χ m x :=
    congrArg (fun a : DualT => Sidon.Riesz.char a (Multiplicative.ofAdd x)) h
  have he := orthog n m
  simp [hp, hn] at he

lemma coeff_bound {s : Finset ℤ} {c : ℤ → ℂ} {B : ℝ} (hb : ∀ x, ‖poly s c x‖ ≤ B)
    {n : ℤ} (hn : n ∈ s) : ‖c n‖ ≤ B := by
  have he : (∫ x, poly s c x * conj (χ n x) ∂H) = c n := by
    unfold poly
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => int_cont (by fun_prop))]
    simp_rw [integral_const_mul, orthog]
    simp [hn]
  rw [← he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : (∫ _ : T, B ∂H) = B := by simp
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const B) (Filter.Eventually.of_forall fun x => by simpa using hb x)).trans_eq hi

lemma sid_adjoin_zero {E : Set ℤ} (h : Sid (E \ {0})) : Sid E := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C+1, by positivity, ?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  refine ⟨x,?_⟩
  by_cases hz : (0 : ℤ) ∈ s
  · have hb := coeff_bound hx hz
    obtain ⟨y,hy⟩ := h (s.erase 0) (by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_erase.mp hi
      exact ⟨hs hi'',hi'⟩) c
    have hp : poly (s.erase 0) c y = poly s c y - c 0 := by
      unfold poly
      rw [← sum_erase_add _ _ hz]
      simp
    have hn := (norm_sub_le (poly s c y) (c 0)).trans (add_le_add (hx y) hb)
    rw [hp] at hy
    rw [← sum_erase_add _ _ hz]
    linarith only [hy,hb,mul_le_mul_of_nonneg_left hn hC.le]
  · obtain ⟨y,hy⟩ := h s (by
      intro i hi
      refine ⟨hs hi,?_⟩
      change i ≠ 0
      rintro rfl
      contradiction) c
    exact hy.trans (mul_le_mul (by linarith) (hx _) (norm_nonneg _) (by positivity))

theorem sid_of_density {E : Set ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E \ {0} → ∃ Q ⊆ s,
      AddDissociated (Q : Set ℤ) ∧ δ * s.card ≤ (Q.card : ℝ)) : Sid E := by
  classical
  obtain ⟨K,hK,hs⟩ := Sidon.real_bound.{0} δ hδ
  obtain ⟨f,hf⟩ := hs ℤ (E \ {0}) hd
  apply sid_adjoin_zero
  refine ⟨16*((K:ℝ)+1)^2, by positivity, ?_⟩
  intro s hsub c
  let g := Function.extend embed f (fun _ => ⟨0,hK⟩)
  let d := Function.extend embed c (fun _ => 0)
  have hz : (0:DualT) ∉ s.image embed := by
    intro hh
    obtain ⟨n,hn,he⟩ := mem_image.mp hh
    exact (hsub hn).2 (embed_inj (he.trans (map_zero embed).symm))
  have hg (j : Fin K) : AddDissociated {x | x ∈ s.image embed ∧ g x = j} := by
    apply AddDissociated.subset _ (diss_image embed embed_inj (hf j))
    rintro x ⟨hx,he⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    refine ⟨n,⟨hsub hn,?_⟩,rfl⟩
    exact (embed_inj.extend_apply f _ n).symm.trans he
  obtain ⟨y,hy⟩ := Sidon.Riesz.union_estimate hz g hg d
  refine ⟨y.toAdd,?_⟩
  simp only [Sidon.Riesz.fourier, sum_image embed_inj.injOn, d,
    embed_inj.extend_apply, embed_apply] at hy
  exact hy

end Green411
