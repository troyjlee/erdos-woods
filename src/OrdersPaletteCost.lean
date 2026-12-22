import OrdersPalette

/-!
# Rational multiplier and log price at a complete leaf
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)


def marked (M : Mesh ι) (A : Pattern K s k ι) (j : s.Leaf) (i : Fin (k+1)) :=
  ∑ τ, M.payment (A j τ i)

def scale (j : s.Leaf) (i : Fin (k+1)) :=
  (V.clock.site (some i)).resPrime.val * ∏ τ, (V.tape j τ).multiplier i

theorem extra_pos (j : s.Leaf) (τ : Gal(K/ℚ)) (i : Fin (k+1)) :
    0 < (V.tape j τ).multiplier i :=
  prod_pos fun a _ => lt_trans Nat.zero_lt_one ((V.tape j τ).nz a)

theorem scale_pos (j : s.Leaf) (i : Fin (k+1)) : 0 < V.scale j i :=
  Nat.mul_pos (V.clock.site _).resPrime.property.pos
    (prod_pos fun τ _ => V.extra_pos j τ i)

theorem identity [IsGalois ℚ K] (j : s.Leaf) (i : Fin (k+1)) :
    finrank ℚ K * log (V.scale j i) =
    ∑ τ, (V.clock.level i + finrank ℚ K * log ((V.tape j τ).multiplier i)) := by
  have hp := (V.clock.site (some i)).resPrime.property.pos
  have hn (τ) : 0 < (((V.tape j τ).multiplier i):ℝ) := by exact_mod_cast V.extra_pos j τ i
  rw [scale,Nat.cast_mul,Nat.cast_prod,log_mul (by positivity)
      (prod_pos fun τ _ => hn τ).ne',log_prod (fun τ _ => (hn τ).ne'),
    mul_add,mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  rfl

theorem accurate [IsGalois ℚ K] (j : s.Leaf) (i : Fin (k+1)) :
    let H := V.width j + marked M A j i
    H ≤ finrank ℚ K * log (V.scale j i) ∧
    finrank ℚ K * log (V.scale j i) ≤ H + finrank ℚ K * (i.val*δ) := by
  dsimp only
  rw [V.identity,width,marked,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro τ _
    exact le_trans (le_of_eq (by ring)) ((V.tape j τ).cost i).1
  · have h := sum_le_sum (s:=univ) (fun τ _ => ((V.tape j τ).cost i).2)
    refine h.trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem total_count [IsGalois ℚ K] :
    (Fintype.card V.Item:ℝ) ≤ Fintype.card s.Leaf *
      (finrank ℚ K * (Fintype.card ι + V.clock.level (Fin.last k) / log 2)) := by
  let f := (Fintype.card ι:ℝ) + V.clock.level (Fin.last k) / log 2
  simp only [Item,Fintype.card_sigma,Nat.cast_sum]
  have h := sum_le_sum (s:=univ) (fun j _ =>
    sum_le_sum (s:=univ) (fun τ _ => V.card j τ))
  refine h.trans_eq ?_
  rw [sum_congr rfl (g:=fun _ : s.Leaf => finrank ℚ K * f) (fun _ _ => ?_),
    sum_const,card_univ,nsmul_eq_mul]
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

#print axioms accurate
#print axioms total_count
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
