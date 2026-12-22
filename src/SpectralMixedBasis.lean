import SpectralPairedFace

/-!
# Completing the mixed test with a reserve copy of every coordinate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Mixed
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 K)) (S : R → ℝ) (D : ℝ) (h : R → ℝ) (H : ℝ)

abbrev order (R : Type) [LinearOrder R] : LinearOrder (R ⊕ R) :=
  LinearOrder.lift' (fun a : R ⊕ R => toLex a) toLex.injective

def prior (i : R ⊕ R) : Finset (R ⊕ R) :=
  letI := order R
  earlier i

def extend : Matrix (R ⊕ R) (R ⊕ R) (𝓞 K) := fromBlocks M M 0 1

def scales : R ⊕ R → ℝ := Sum.elim S (fun _ => exp (-D))
def depth : R ⊕ R → ℝ := Sum.elim h (fun _ => 0)
def source (q : R → ℕ) : R ⊕ R → ℕ := Sum.elim q (fun _ => 0)
def target (q : R → ℕ) : R ⊕ R → ℕ := Sum.elim (fun _ => 0) q

theorem mem_prior (i j : R ⊕ R) : j ∈ prior i ↔ toLex j < toLex i := by
  let := order R
  exact mem_earlier

theorem priority : ∃ idx : R ⊕ R → ℕ, ∀ i j, j ∈ prior i → idx j < idx i := by
  refine ⟨fun i => (prior i).card,fun i j hij => card_lt_card ⟨?_,?_⟩⟩
  · intro k hk
    exact (mem_prior ..).mpr ((mem_prior ..).mp hk |>.trans ((mem_prior ..).mp hij))
  · intro he
    exact lt_irrefl _ ((mem_prior ..).mp (he hij))

omit [LinearOrder R] [Fintype R] in
theorem positive (hs : ∀ i, 1 ≤ S i) : ∀ i, 0 < scales S D i :=
  Sum.rec (fun i => zero_lt_one.trans_le (hs i)) (fun _ => exp_pos _)

theorem sorted (hs : Antitone h) (hr : ∀ i, 0 ≤ h i) :
    ∀ i j, j ∈ prior i → depth h i ≤ depth h j := by
  intro i j hij
  have he := (mem_prior ..).mp hij
  rcases j with j|j <;> rcases i with i|i
  · exact hs (Sum.Lex.inl_lt_inl_iff.mp he).le
  · exact hr j
  · exact False.elim (he.not_gt (Sum.Lex.inl_lt_inr i j))
  · exact le_rfl

omit [NumberField K] in
theorem determinant (hm : M.det = 1) : (extend M).det = 1 := by
  rw [extend,det_fromBlocks_zero₂₁,det_one,hm,mul_one]

omit [NumberField K] in
theorem det_for (hm : M.det = 1) (d : DecidableEq (R ⊕ R)) : @Matrix.det _ d _ _ _ (extend M) = 1 := by
  rw [Subsingleton.elim d (fun a b => instDecidableEqSum a b)]
  exact determinant M hm

omit [NumberField K] [Fintype R] in
theorem bounded {d : ℝ} (hd : 1 ≤ d) (hu : Short M d) : Short (extend M) d := by
  have hd' : 0 ≤ d := zero_le_one.trans hd
  intro σ i j
  rcases i with i|i <;> rcases j with j|j
  · exact hu σ i j
  · exact hu σ i j
  · simpa [extend] using hd'
  · by_cases e : i = j <;> simp [extend,one_apply,e,hd,hd']

#print axioms determinant
#print axioms sorted

end ErdosWoods.Comparison.Orders.Metric.Mixed
