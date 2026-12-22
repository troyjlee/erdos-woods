import OrdersC5

/-! # The auxiliary sweep over the remaining factors -/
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

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
open Schedule OAI.NumberTheory.Transcendence.Arith
variable [Nonempty α] {q : ℕ} {δ : ℝ} {V : Palette q M A δ}
   {U g : ℝ} (Z : V.Display n c U g) (hmesh : V.Clear U)
   {Ω R : Type} [Fintype Ω] [Fintype R]
   (e : Ω ≃ Tensor.outside p (fun _ => α) × R)
   (f : R → α)

omit [Fintype α] [Nonempty α] [DecidableEq α] [Fintype Ω] [Fintype R] in
def routed (o : Ω) : Fin n → α :=
  Tensor.peel p (fun _ => α) (f (e o).2,(e o).1)

def auxDemand :=
  V.demand (active n p.val) D.pick
    (fun a z l o => D.credit a z l (routed p e f o a))

def auxLogs (o : Ω) (σ : Sweep.Emb K) :=
  ∑ a, D.logs p.val a (routed p e f o a) σ

omit [Nonempty α] [Fintype Ω] [Fintype R] in
theorem aux_rate (w : ℝ) (ℓ : ℕ) (o : Ω) (hf : ∀ i, penalty (f i) = 0) :
    D.rate p.val w ℓ (routed p e f o) =
    finrank ℚ K * (w-log ℓ) +
      Tensor.depth (fun a : {a // a ≠ p} => D.gain p.val a) (e o).1 := by
  rw [routed,rate,Tensor.profile,Tensor.depth_peel]
  simp [gain,hf]

theorem aux_mean (w : ℝ) (ℓ : ℕ) :
    𝔼 i : Tensor.outside p (fun _ => α), (finrank ℚ K * (w-log ℓ) +
      Tensor.depth (fun a : {a // a ≠ p} => D.gain p.val a) i) =
    residual K penalty n w ℓ := by
  have hsize : (Fintype.card {a // a ≠ p}:ℝ) = n-1 := by
    have h : Fintype.card {a // a ≠ p} = n - 1 :=
      (Fintype.card_subtype_compl (fun a => a = p)).trans (by simp)
    rw [h,Nat.cast_sub (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.isLt)),
      Nat.cast_one]
  rw [expect_add_distrib,expect_const univ_nonempty,Tensor.depth_mean]
  simp only [residual,D.average,sum_const,card_univ,nsmul_eq_mul,hsize]
  ring

omit [Nonempty α] [Fintype Ω] [Fintype R] in
theorem aux_fee (w r : ℝ) (ℓ : ℕ) (o : Ω) :
    (Z.folded hmesh).unitCost (D.auxDemand p (V:=V) e f) (D.auxLogs p e f) ℓ
      (offset V n p.val w r) o =
    D.rate p.val w ℓ (routed p e f o) + finrank ℚ K * (r+10) := by
  rw [←D.fee_exact _ V, Bands.unitCost,auxDemand,fixed_credit]
  rfl

theorem aux_unitCost (w r : ℝ) (ℓ : ℕ) (hf : ∀ i, penalty (f i) = 0) :
    ∑ o, (Z.folded hmesh).unitCost (D.auxDemand p (V:=V) e f) (D.auxLogs p e f) ℓ
      (offset V n p.val w r) o =
    Fintype.card (Tensor.outside p (fun _ => α)) *
      (Fintype.card R * residual K penalty n w ℓ + Fintype.card R * (finrank ℚ K * (r+10))) := by
  have ha := D.aux_mean p w ℓ
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff
      (by exact_mod_cast Fintype.card_ne_zero)] at ha
  simp only [D.aux_fee p Z hmesh e f,D.aux_rate p e f _ _ _ hf]
  rw [←Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [sum_add_distrib (f:=fun i : Tensor.outside p (fun _ => α) =>
    (finrank ℚ K:ℝ) * (w-log ℓ) +
      Tensor.depth (fun a : {a // a ≠ p} => D.gain p.val a) i),ha,sum_const,card_univ,
      nsmul_eq_mul]
  ring

#print axioms aux_unitCost
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
