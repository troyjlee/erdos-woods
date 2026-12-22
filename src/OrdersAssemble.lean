import OrdersReadLow

/-!
# Integral alphabets and exact recovery from all local digits
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))

abbrev Source (v : FinPlace K) (D b d n : ℕ) :=
  (Fin d → Res v) × (Fin b → ModO K (D^n))

def Shaper.raw (S : Shaper v D b d) (x : Source v D b d n) : Fin b → 𝓞 K :=
  (D : 𝓞 K)^n • S.signal x.1 + fun i => ModO.rep β (x.2 i)

theorem Shaper.red (S : Shaper v D b d) (x : Source v D b d n) (i : Fin b) :
    modO (D^n) (S.raw β x i) = x.2 i := by
  simp only [raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,ModO.modO_rep]
  rw [←Nat.cast_pow,map_mul,map_natCast,ModO.cast_self,zero_mul,zero_add]


namespace Rig
variable (R : Rig L v) (W : Widths) (m : ℕ) (j : s.Leaf)
variable (S : Shaper v D W.b (count W m j))

def index (z : Source v D W.b (count W m j) (period W m j)) : R.Word W m j :=
  R.read W m j (S.M *ᵥ S.raw β z)

theorem index_injective (hl : count W m j ≤ W.b) :
    Function.Injective (R.index β W m j S) := by
  intro x y h
  have hd := S.cancel (zero_lt_one.trans L.gt) (period W m j)
    (S.raw β x-S.raw β y) (by rw [Matrix.mulVec_sub]; exact R.low W m j h)
  have he : x.2 = y.2 := by
    funext i
    have hi := hd i
    rw [Pi.sub_apply,←Nat.cast_pow,←modO_eq_zero,map_sub,S.red β,S.red β] at hi
    exact sub_eq_zero.mp hi
  apply Prod.ext _ he
  funext i
  let k : Fin W.b := ⟨i.val,lt_of_lt_of_le i.isLt hl⟩
  have hi := R.high W m j h k i.isLt
  have hn := pow_ne_zero (period W m j) (mt (Res.red_eq_zero v).mp R.fresh)
  have hk : k.val < count W m j := i.isLt
  simp only [Shaper.raw,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,map_pow,he,S.target,dite_eq_left hk,add_left_inj] at hi
  exact mul_left_cancel₀ hn hi

theorem counts :
    Nat.card (R.Word W m j) =
      Nat.card (Source v D W.b (count W m j) (period W m j)) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,ModO.card,
    Nat.card_pi,Fintype.prod_option]
  simp only [Deck.digits,Nat.card_fun,Nat.card_fin,deck,site,Tree.Shape.keys_eq,
    Batch.size_eq,Widths.span,rate,count,period]
  congr 1
  simp_rw [Nat.card_eq_fintype_card]
  rw [←pow_mul,←pow_mul,mul_comm (2^_ * W.a),mul_assoc,pow_mul,←L.prod_card,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [←pow_mul]
  congr 1
  ring

def equiv (hl : count W m j ≤ W.b) :
    Source v D W.b (count W m j) (period W m j) ≃ R.Word W m j :=
  Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨R.index_injective β W m j S hl,(R.counts W m j).symm⟩)

#print axioms equiv
end Rig
end ErdosWoods.Comparison.Orders.Tree.Residue
