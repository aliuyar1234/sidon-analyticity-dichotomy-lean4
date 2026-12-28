module

public import Dichotomy.Pattern

/-! Contradiction to slow growth, hence the analytic dichotomy. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma trig_poly {α : Type*} (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    ∃ b, trig s m c = poly (s.image m) b := by
  use fun n => ∑ i ∈ s with m i = n, c i
  funext y
  refine Eq.trans (sum_fiberwise_of_maps_to (s := s) (g := m)
    (t := s.image m) (fun i hi => mem_image_of_mem m hi) (fun i => c i * χ (m i) y)).symm ?_
  unfold poly
  apply sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma Rows.as_poly {E : Set ℤ} {m : ℕ} (D : Rows E m) :
    ∃ P : Finset ℤ, (P : Set ℤ) ⊆ E ∧ ∃ c, D.packet = poly P c := by
  let s := D.centers.sigma D.row
  let f (z : (i : ℤ) × ℤ) := z.1 + z.2
  obtain ⟨b,hb⟩ := trig_poly s f (fun _ => (1:ℂ)/m)
  refine ⟨s.image f,?_,b,?_⟩
  · intro n hn
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hn
    exact D.sub i (mem_sigma.mp hz).1 j (mem_sigma.mp hz).2
  · rw [← hb]
    funext y
    unfold trig s
    rw [sum_sigma]
    apply sum_congr rfl
    intro i hi
    rw [Rows.X,unitRow,D.size i hi,raw,Finset.sum_div,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f,χ_add]
    ring

lemma Rows.at_zero {E : Set ℤ} {m : ℕ} (D : Rows E m) (hm : 0 < m) :
    ‖D.packet 0‖ = D.centers.card := by
  have he (i : ℤ) (hi : i ∈ D.centers) : χ i 0 * D.X i 0 = 1 := by
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [X,unitRow,raw,D.size i hi,div_self hn]
  rw [packet,sum_congr rfl he]
  simp

lemma main_decay : exp loss * mainWt < 1 := by
  have h : mainWt < exp (-loss) := by
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    norm_num [loss,γ₀,mainWt,η]
  exact (mul_lt_mul_of_pos_left h (exp_pos loss)).trans_eq (by
    rw [← exp_add,add_neg_cancel,exp_zero])

theorem not_slow {E : Set ℤ} (hE : ¬Sid E) : ¬Slow E := by
  intro hs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (exp_pos loss).le main_pos.le) main_decay
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨k,hk,hk'⟩ := hs γ₀ γ₀_pos N
  obtain ⟨A,hA⟩ := pattern k
  obtain ⟨m,D,x,hm,hx⟩ := translate hE hs A
  obtain ⟨v,hv,hv'⟩ := hA x
  obtain ⟨P,hP,c,hc⟩ := D.as_poly
  have ht : ∀ y, ‖poly P (fun n => c n * v n) y‖ ≤ mainWt^k * (2*D.centers.card) := by
    intro y
    apply (hv' P c y).trans
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (hx y) (pow_nonneg main_pos.le _)
  obtain ⟨d,hd,hvd⟩ := hv.test hk'
  have he := hd.shift P hP _ _ (mul_nonneg (pow_nonneg main_pos.le _) (by positivity)) ht 0
  have hval : (fun i => c i * v i * d i) = c := by
    funext i
    rw [mul_assoc,hvd,mul_one]
  rw [hval,← hc,D.at_zero hm] at he
  have hsmall : (exp loss * mainWt)^k < 1/2 := hN k hk
  rw [mul_pow,← exp_natCast_mul,mul_comm (k:ℝ)] at hsmall
  linarith only [he,mul_lt_mul_of_pos_right hsmall D.card_pos]

theorem dichotomy (E : Set ℤ) : Sid E ∨ ∀ F, Operates E F → AnalyticAt ℝ F 0 := by
  by_cases hs : Sid E
  · exact Or.inl hs
  right
  intro F hF
  by_contra hbad
  obtain ⟨E',hn,h⟩ := reduction hs hF hbad
  exact not_slow hn h

end Green411
