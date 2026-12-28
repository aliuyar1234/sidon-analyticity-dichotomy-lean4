module

public import Dichotomy.Cutoff
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Hahn–Banach extends a finite-test bound from the restricted characters. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def polynomials (E : Set ℤ) : Submodule ℂ C(T,ℂ) where
  carrier := {f | ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ c : ℤ → ℂ, ⇑f = poly s c}
  zero_mem' := ⟨∅,by simp,0,by funext x; simp [poly]⟩
  add_mem' := by
    rintro f g ⟨s,hs,c,hc⟩ ⟨t,ht,d,hd⟩
    refine ⟨s ∪ t,by rw [coe_union]; exact Set.union_subset hs ht,
      fun i => (if i ∈ s then c i else 0) + (if i ∈ t then d i else 0),?_⟩
    rw [FunLike.coe_add,hc,hd,extend_poly (subset_union_left (s₂ := t)) c,
      extend_poly (subset_union_right (s₁ := s)) d]
    funext x
    simp [poly,add_mul,sum_add_distrib]
  smul_mem' := by
    rintro a f ⟨s,hs,c,hc⟩
    refine ⟨s,hs,fun i => a * c i,?_⟩
    rw [FunLike.coe_smul,hc]
    funext x
    simp [poly,Finset.mul_sum,mul_assoc]

variable {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ}

lemma poly_sum_bound (v : ℤ → ℂ) (f : polynomials E) :
    Summable fun n => AddCircle.fourierCoeff (f.val : T → ℂ) n * v n := by
  obtain ⟨s,_,c,hc⟩ := f.property
  apply summable_of_ne_finset_zero (s := s)
  intro n hn
  rw [hc,coeff_poly,ite_eq_right hn,zero_mul]

def evaluate (E : Set ℤ) (v : ℤ → ℂ) : polynomials E →ₗ[ℂ] ℂ where
  toFun f := ∑' n, AddCircle.fourierCoeff (f.val : T → ℂ) n * v n
  map_add' f g := by
    change (∑' n, AddCircle.fourierCoeff (⇑(f.val+g.val)) n * v n) = _
    rw [FunLike.coe_add,AddCircle.fourierCoeff_add (int_cont f.val.continuous)
      (int_cont g.val.continuous)]
    simp only [Pi.add_apply,add_mul]
    exact (poly_sum_bound v f).tsum_add (poly_sum_bound v g)
  map_smul' c f := by
    change (∑' n, AddCircle.fourierCoeff (⇑(c • f.val)) n * v n) =
      c * ∑' n, AddCircle.fourierCoeff (f.val : T → ℂ) n * v n
    simp only [FunLike.coe_smul,AddCircle.fourierCoeff_const_smul,smul_eq_mul,mul_assoc,
      tsum_mul_left]

lemma eval_poly (v : ℤ → ℂ) {f : polynomials E} {s : Finset ℤ} {c : ℤ → ℂ}
    (hc : ⇑f.val = poly s c) : evaluate E v f = ∑ n ∈ s, c n * v n := by
  change (∑' n, AddCircle.fourierCoeff (f.val : T → ℂ) n * v n) = _
  rw [tsum_eq_sum (s := s)]
  · exact sum_congr rfl fun n hn => by rw [hc,coeff_poly,ite_eq_left hn]
  · intro n hn
    rw [hc,coeff_poly,ite_eq_right hn,zero_mul]

lemma eval_bound (h : TestBound E v M) (f : polynomials E) : ‖evaluate E v f‖ ≤ M * ‖f‖ := by
  obtain ⟨s,hs,c,hc⟩ := f.property
  rw [eval_poly v hc]
  refine h s hs c ‖f.val‖ (norm_nonneg f.val) ?_
  rw [← hc]
  exact f.val.norm_coe_le_norm

lemma extend_bounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : Submodule ℂ X) (L : p →ₗ[ℂ] ℂ) (hm : 0 ≤ M) (hL : ∀ x, ‖L x‖ ≤ M * ‖x‖) :
    ∃ g : X →ₗ[ℂ] ℂ, (∀ x : p, g x.val = L x) ∧ ∀ x, ‖g x‖ ≤ M * ‖x‖ := by
  obtain ⟨g,hg,hg'⟩ := exists_extension_norm_eq p (L.mkContinuous M hL)
  have hn : ‖g‖ ≤ M := hg'.le.trans (L.mkContinuous_norm_le hm hL)
  exact ⟨g.toLinearMap,hg,g.le_of_opNorm_le hn⟩

lemma TestBound.functional (h : TestBound E v M) (hm : 0 ≤ M) :
    ∃ g : C(T,ℂ) →L[ℂ] ℂ, (∀ n ∈ E, g (AddCircle.fourier n) = v n) ∧
      ∀ f, ‖g f‖ ≤ M * ‖f‖ := by
  obtain ⟨g,hg,hn⟩ := extend_bounded (polynomials E) (evaluate E v) hm (eval_bound h)
  refine ⟨g.mkContinuous M hn,?_,hn⟩
  intro n hn
  have hc : ⇑(AddCircle.fourier n : C(T,ℂ)) = poly {n} (fun _ => 1) := by
    funext x
    simp only [poly,sum_singleton,one_mul]
    rfl
  let f : polynomials E := ⟨AddCircle.fourier n,{n},by simpa,fun _ => 1,hc⟩
  exact (hg f).trans ((eval_poly (f := f) v hc).trans (by simp))

lemma test_functional (g : C(T,ℂ) →L[ℂ] ℂ) (hm : 0 ≤ M)
    (hn : ∀ f, ‖g f‖ ≤ M * ‖f‖) :
    TestBound Set.univ (fun n => g (AddCircle.fourier n)) M := by
  intro s _ c B hB hb
  let f : C(T,ℂ) := ∑ i ∈ s, c i • AddCircle.fourier i
  have he (x : T) : f x = poly s c x := by
    simp only [f,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    rfl
  have hbound : ‖f‖ ≤ B := (f.norm_le hB).mpr fun x => by rw [he]; exact hb x
  have hh := (hn f).trans (mul_le_mul_of_nonneg_left hbound hm)
  simpa only [f,map_sum,map_smul,smul_eq_mul] using hh

theorem TestBound.extend (h : TestBound E v M) (hm : 0 ≤ M) :
    ∃ b : ℤ → ℂ, (∀ n ∈ E, b n = v n) ∧ TestBound Set.univ b M := by
  obtain ⟨g,hg,hn⟩ := h.functional hm
  exact ⟨_,hg,test_functional g hm hn⟩

end Green411
