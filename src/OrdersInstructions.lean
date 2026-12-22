import OrdersChronology

/-! # A full-alphabet configuration at one tensor stage -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

/-- A choice at every position. Entries at positions not yet reached
  are ignored, and can be changed when the construction advances. -/
structure Instructions (M : Mesh ι) (A : Pattern K s k ι) (P : Nat.Primes)
    (symbol : α → Fin (k+1)) (penalty : α → ℝ) (H B : ℝ) (n c : ℕ) where
  pick : Fin n → Fin c
  face : Fin n → Face M A P symbol penalty H B

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)

def push : Instructions M A P symbol penalty H B n c where
  pick := Function.update D.pick p b
  face := Function.update D.face p F

def train := timeline symbol D.pick h

def op (l : Fin n) := if l.val < h then (D.face l).op else 1
def pred (l : Fin n) := if l.val < h then (D.face l).pred else fun _ => ∅
def idx (l : Fin n) := (D.face l).prior.choose
def credit (l : Fin n) := (D.face l).credit

def wgt (l : Fin n) : α → ℝ :=
  if l.val < h then column M A symbol penalty else fun i => -penalty i

def logs (l : Fin n) : α → Sweep.Emb K → ℝ :=
  if l.val < h then (D.face l).logs else fun i _ => -penalty i
def step (l : Fin n) := if l.val < h then (D.face l).depth else fun _ => 0
def gain (l : Fin n) := if l.val < h then (D.face l).profit else
  fun i => -(finrank ℚ K * penalty i)

def matrix := Tensor.box (D.op h)
def depth (z : ℝ) := Tensor.profile z (D.step h)
def rate (w : ℝ) (ℓ : ℕ) :=
  Tensor.profile (finrank ℚ K * (w-log ℓ)) (D.gain h)

theorem earlier (l i j) (hij : j ∈ D.pred h l i) : D.idx l j < D.idx l i := by
  by_cases t : l.val < h
  · exact (D.face l).prior.choose_spec i j (by simpa [pred,t] using hij)
  simp [pred,t] at hij

theorem legal (hH : 0 ≤ H) (l i) : 0 ≤ D.step h l i ∧ D.step h l i ≤ H := by
  by_cases t : l.val < h
  · simpa only [step,t,ite_true] using (D.face l).valid i
  simp [step,t,hH]

theorem prior (l i j) (hij : j ∈ D.pred h l i) : D.step h l i ≤ D.step h l j := by
  by_cases t : l.val < h
  · simp only [step,t,ite_true]
    exact (D.face l).ordered _ _ (by simpa [pred,t] using hij)
  simp [step,t]

theorem inverse (l) : ∃ N, N * D.op h l = 1 := by
  unfold op
  split
  · exact (D.face l).reversible
  · exact ⟨1,one_mul _⟩

theorem predicts (l) : Predicted (D.op h l) (D.pred h l)
    (wgt (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) h l) (D.logs h l) := by
  by_cases t : l.val < h
  · simpa [op,pred,wgt,logs,t] using (D.face l).predicts
  · simpa [op,pred,wgt,logs,t] using predict_one (K:=K) (fun i => -penalty i)

theorem balance (l) : ∑ i, D.gain h l i = -∑ i, (finrank ℚ K:ℝ) * penalty i := by
  unfold gain
  split
  · exact (D.face l).balanced
  · rw [sum_neg_distrib]

theorem predicted : prediction M (active n h) D.credit (D.logs h) = D.gain h := by
  funext l i
  by_cases h' : l.val < h
  · simp only [prediction,mem_active,gain,h',logs,ite_true]
    rfl
  · simp [prediction,h',gain,logs,NumberField.Embeddings.card K ℂ,Sweep.Emb]

#print axioms predicted
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
