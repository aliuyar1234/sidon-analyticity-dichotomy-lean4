module

public import Dichotomy.Training

/-! Termination of the multiplicative updates. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

structure Trained (F : Finset ℤ) (δ : ℝ) (s : Finset ℕ) (a : ℕ → ℤ) : Prop where
  done : ∀ n ∈ F, δ/2 * mass (riesz a s (δ/8)) ≤ moment (riesz a s (δ/8)) n

lemma Trained.nonempty {F : Finset ℤ} {s : Finset ℕ} {a : ℕ → ℤ} {δ : ℝ}
    (h : Trained F δ s a) (hf : F.Nonempty) (hz : 0 ∉ F) (hp : 0 < δ) :
    s.Nonempty := by
  obtain ⟨n,hn⟩ := hf
  have hn' : n ≠ 0 := by intro e; exact hz (e ▸ hn)
  by_contra! hfail
  have hh := h.done n hn
  simp [hfail,riesz,mass,moment,int_cosi hn'] at hh
  linarith

lemma append_riesz (a : ℕ → ℤ) (k : ℕ) (n : ℤ) (p : ℝ) :
    riesz (Function.update a k n) (range (k+1)) p =
      fun x => lin p n x * riesz a (range k) p x := by
  funext x
  rw [range_add_one,riesz_insert _ (notMem_range_self),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem train {F : Finset ℤ} {δ : ℝ} (μ : Law) (hμ : ∀ x, 0 < μ.f x)
    (hp : 0 < δ) (hp' : δ ≤ 1) (hb : ∀ n ∈ F, δ ≤ moment μ.f n) :
    ∃ (s : Finset ℕ) (a : ℕ → ℤ), Trained F δ s a ∧ (s.card:ℝ) * δ^2 ≤ 32 * μ.ent := by
  have hw (s : Finset ℕ) (a : ℕ → ℤ) : ∀ x, 0 < riesz a s (δ/8) x :=
    riesz_pos (by positivity) (by linarith) a s
  have hbnd (s : Finset ℕ) (a : ℕ → ℤ) : gain μ (riesz a s (δ/8)) ≤ μ.ent :=
    μ.relative hμ (cont_riesz _ _ _) (hw s a)
  by_contra! hfail
  have grow (k : ℕ) : ∃ a : ℕ → ℤ, k * (δ^2/32) ≤ gain μ (riesz a (range k) (δ/8)) := by
    induction k with
    | zero =>
      exact ⟨0, by simp [riesz,gain,mass]⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      have hh := ha.trans (hbnd _ _)
      have hbad : ∃ n ∈ F, moment (riesz a (range k) (δ/8)) n <
          δ/2 * mass (riesz a (range k) (δ/8)) := by
        by_contra! h
        have h' := hfail (range k) a ⟨h⟩
        rw [card_range] at h'
        linarith
      obtain ⟨n,hn,hn'⟩ := hbad
      have hg := gain_step μ hp hp' (hb n hn) (cont_riesz _ _ _) (hw _ _) hn'
      use Function.update a k n
      rw [append_riesz,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left ha _).trans hg
  obtain ⟨k,hk⟩ := exists_nat_gt (μ.ent / (δ^2/32))
  obtain ⟨a,ha⟩ := grow k
  exact ((div_lt_iff₀ (by positivity)).mp hk).not_ge (ha.trans (hbnd _ _))

end Green411
