import OrdersAddress

/-!
# The simultaneous last step at each level

The register length pays for all nominal markers in a completion,
including the common reserves. Their actual enlarged intervals cover
the whole split residue period for each leaf and each automorphism.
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

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

def finish : Operation K D s (V.Index n c) where
  place := V.clock.site (some i)
  reg _ := Register.finish β (V.clock.free (some i)) (V.clock.safe (some i))
  cells := V.close a b i

theorem finish_stable : Stable β [V.finish a b i β] := by
  intro x
  refine ⟨fun _ => trivial,fun z j => ?_⟩
  rw [factor,List.map_singleton,List.prod_singleton]
  exact Register.drift_finish β (V.clock.free _) (V.clock.safe _) (x j) (z j)

theorem amount_close : V.scheme.amount (V.close a b i) =
    ∑ j, ∑ τ, (V.tape j τ).price i := by
  rw [Cells.amount,close,sum_map,sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_sigma]
  refine sum_congr rfl fun τ _ => ?_
  rw [spaces,sum_disjSum,sum_disjSum,sum_map]
  change (∑ x ∈ A j τ i, (M.band x).len) + ((∑ x, (M.band x).len) +
    (∑ x ∈ (V.tape j τ).active i, ((V.tape j τ).base x).len)) = _
  rw [M.length,Ladder.simple,Mesh.payment,Ladder.length]
  ring

theorem finish_paid [IsGalois ℚ K] :
    V.scheme.Paid (V.finish a b i β) := by
  change V.scheme.amount (V.close a b i) ≤ ∑ j : s.Leaf, _
  rw [amount_close]
  refine sum_le_sum fun j _ => ?_
  have h := sum_le_sum (s:=univ) (fun τ _ => ((V.tape j τ).bounds i).1)
  refine h.trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  exact (Register.length_finish β (V.clock.free _) (V.clock.safe _)).symm

namespace Display
variable {V} (Z : V.Display n c H g)

def timeAt (x : V.Index n c) := Z.time (V.event x)

theorem finish_covers [IsGalois ℚ K] (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hw : 2*((k:ℝ)+1)*δ ≤ ε) :
    V.scheme.Covers Z.timeAt he (V.finish a b i β) := by
  intro j τ _ F hF
  change Profile.Covers (Fintype.card (Res (V.clock.site (some i)))) (Digits.bands F)
  rw [Res.card,FinPlace.absNorm_eq,(V.clock.free _).short,pow_one]
  refine Z.covered a b i j τ
    (show 0 < s.share j by unfold Shape.share; positivity) he hd hw ?_ ?_
  · intro x hx
    exact hF (V.core a b j τ x) ((V.core_mem ..).mpr ⟨rfl,hx⟩) rfl rfl
  · rintro ⟨j',τ',x⟩ hx rfl rfl
    exact hF (V.aux a ⟨j',τ',x⟩) ((V.aux_mem ..).mpr hx) rfl rfl

#print axioms finish_covers
#print axioms finish_paid
end Display
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
