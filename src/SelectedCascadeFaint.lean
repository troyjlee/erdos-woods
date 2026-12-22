import SelectedCascadeHeard
/-! Exact and one-sided rescaled orders for the cold row operations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open ProbeCalculus Sensor Profile Filter
namespace Ledger
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.I → Type} {A : ∀ k : L.ι, Env (X k.1)}
  {I : Sector} {W : World L.series} {x : W.Val (fun k => X k.1)}
  {u : ℝ → ℝ} {a b : Raw L X} {q r : L.I → L.B} {d e : ℝ}


theorem Tiny.mono (h : Tiny L q d) (he : e ≤ d) : Tiny L q e :=
  fun i => (h i).trans (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right he (L.b_pos i).le)))

theorem Tiny.add (h : Tiny L q d) (g : Tiny L r d) : Tiny L (q+r) d :=
  fun i => ((L.lab i).toPriceAt.ultra _ _).trans (max_le (h i) (g i))

theorem Tiny.mul (h : Tiny L q d) (g : Tiny L r e) : Tiny L (q*r) (d+e) := by
  intro i
  rw [Pi.mul_apply,map_mul,add_div,neg_add,exp_add]
  exact mul_le_mul (h i) (g i) ((L.lab i).av.nonneg _) (exp_pos _).le

theorem Tiny.neg (h : Tiny L q d) : Tiny L (-q) d := by
  intro i
  rw [Pi.neg_apply,(L.lab i).av.map_neg]
  exact h i

theorem Tiny.zero : Tiny L 0 d := by
  intro i
  rw [Pi.zero_apply,map_zero]
  exact (exp_pos _).le

def Peg (L : ScaledModel v κ) (a : L.I → L.B) (d : ℝ) : Prop :=
  ∀ i, (L.lab i).av (a i) = exp (-(d / L.b i))

theorem peg (L : ScaledModel v κ) (d : ℝ) : ∃ a, Peg L a d := by
  choose a h using fun i => (L.lab i).toPriceAt.onto _ (exp_pos (-(d / L.b i)))
  exact ⟨a,h⟩

theorem Peg.tiny (h : Peg L q d) : Tiny L q d := fun i => (h i).le

theorem Peg.ne_zero (h : Peg L q d) (i) : q i ≠ 0 := fun e =>
  (exp_pos _).ne ((h i).symm.trans ((congrArg (L.lab i).av e).trans (map_zero _))).symm

theorem Peg.inv (h : Peg L q d) : Peg L q⁻¹ (-d) := by
  intro i
  rw [Pi.inv_apply,map_inv₀,h i,← exp_neg,neg_div]

theorem Peg.cancel (h : Peg L q d) (x : Raw L X) :
    amplify L q⁻¹ (amplify L q x) = x := by
  ext i k
  simp [amplify,h.ne_zero]

def Faint (L : ScaledModel v κ) (q : L.I → L.B) := ∃ d, 0 < d ∧ Tiny L q d

theorem Faint.zero : Faint L 0 := ⟨1,one_pos,Tiny.zero⟩

theorem Faint.add (a : Faint L q) (b : Faint L r) : Faint L (q+r) := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,g⟩ := b
  exact ⟨min d e,lt_min hd he,(h.mono (min_le_left ..)).add (g.mono (min_le_right ..))⟩

theorem Faint.mul (a : Faint L q) (b : Faint L r) : Faint L (q*r) := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,g⟩ := b
  exact ⟨d+e,add_pos hd he,h.mul g⟩

theorem Faint.safety (h : Faint L q) : Peg L (1-q) 0 := by
  obtain ⟨d,hd,h⟩ := h
  intro i
  have ht := (h i).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hd (L.b_pos i))))
  simp only [Pi.sub_apply,Pi.one_apply,zero_div,neg_zero,exp_zero]
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact ((L.lab i).toPriceAt.ultra _ _).trans
      (max_le (map_one _).le (by rw [(L.lab i).av.map_neg]; exact ht.le))
  by_contra! hc
  have h' := ((L.lab i).toPriceAt.ultra _ _).trans_lt (max_lt hc ht)
  simp at h'

theorem Faint.solve (h : Faint L q) : Faint L (q / (1-q)) := by
  have hg := h.safety.inv.tiny
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,by simpa [div_eq_mul_inv] using h.mul hg⟩
#print axioms Faint.solve
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
