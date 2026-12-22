import OrdersConjugates

/-!
# Degree-one residue fields above free orbits
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]


variable [IsGalois ℚ K]

def Free (v : FinPlace K) :=
  Function.Injective (fun τ : Gal(K/ℚ) => τ • v)

namespace Free
variable {v : FinPlace K}

theorem short (h : Free v) : v.f = 1 := by
  let β := RingOfIntegers.basis K
  let S := Sites.simultaneous v h
  let f : (Gal(K/ℚ) → Res v) → ModO K v.resPrime.val :=
    fun x => modO v.resPrime.val (S.lift β x)
  have hi : Function.Injective f := by
    intro x y he
    funext g
    have he' : (v.resPrime.val:𝓞 K) ∣ S.lift β x - S.lift β y := by
      rw [←modO_eq_zero,map_sub,sub_eq_zero]; exact he
    have h' := (S.agree g _ _).mpr (Ideal.mem_of_dvd _ he' (S.cast_mem g))
    exact (S.reduce β x g).symm.trans (h'.trans (S.reduce β y g))
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  have hc := Nat.card_le_card_of_injective f hi
  rw [ModO.card,Nat.card_fun,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,
    Res.card,v.absNorm_eq,←pow_mul] at hc
  have hl := (pow_right_strictMono₀ v.resPrime.property.one_lt).le_iff_le.mp hc
  have he : 0 < finrank ℚ K := Module.finrank_pos
  have hf : v.f ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hl) he
  exact hf.antisymm v.f_pos

theorem full (h : Free v) :
    ∑ i, (Sites.simultaneous v h).length i = finrank ℚ K * log v.resPrime.val :=
  Sites.simultaneous_length v h h.short

#print axioms short
end Free
end ErdosWoods.Comparison.Orders.Tree
