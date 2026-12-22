import OrdersLocalDigits

/-!
# A period of windows on representatives

The local labels lie in the field's ring of integers. The degree of
the residue field is accounted for by the period.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter Profile ScaledModel Width
namespace Digits
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X} [L.WindowLaws]

open Residue

theorem representatives {R : Set ℝ} {x : Signal W (Res v)}
    (hs : IsBand R) (hc : Covers (Fintype.card (Res v)) R)
    (h : W.Has (L.win I .id 0 (Profile.rise 0 t R))
      (fun j a => L.glob j (rep v (x j a)))) :
    W.At (up t) x := by
  let l (_ : L.I) (a : Res v) := L.emb (rep v a)
  refine L.at_of_win hs ⟨v.f,v.f_pos,(Res.card v).trans v.absNorm_eq⟩
    hc l (.of_forall (fun i => ⟨?_,?_,?_⟩)) (I:=I) ?_
  · intro a
    obtain ⟨k,_⟩ := (LocalModel.U L.B).toFilter.nonempty_of_mem univ_mem
    exact (L.lab i).S_le_O k (L.emb_mem _ i k)
  · intro a
    let b := rep v a ^ Fintype.card (Res v) - rep v a
    have hb : v.abv (b:K) < 1 := by
      rw [v.abv_lt_one_iff,←Res.red_eq_zero]
      simp [b,rep_red,FiniteField.pow_card]
    have he : l i a ^ Fintype.card (Res v) - l i a = L.emb b := by simp [l,b]
    rw [he,L.av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) hb (L.t_pos i)
  · intro a b hab
    have hl : v.abv ((rep v a - rep v b : 𝓞 K):K) = 1 := by
      rw [v.abv_eq_one_iff,←Res.red_eq_zero,map_sub,rep_red,rep_red]
      exact sub_ne_zero.mpr hab
    have he : l i a - l i b = L.emb (rep v a - rep v b : 𝓞 K) := by simp [l]
    rw [he,L.av_emb,hl,Real.one_rpow]
  · simpa only [l,ScaledModel.red_emb] using h

#print axioms representatives
end Digits
end ErdosWoods.Comparison.Orders.Tree
