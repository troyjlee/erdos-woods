import SpectralRegroup

/-!
# Preservation of all level volumes under common refinements
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}

namespace Move
variable {R : κ → κ → Prop} {S : μ → μ → Prop} {F : Move A B R}

def UnitVolume (F : Move A B R) : Prop := ∀ x, (F.T x).UnitVolume

omit [Fintype κ] [Fintype μ] in
theorem UnitVolume.pair {G : Move C D S}
    (hF : F.UnitVolume) (hG : G.UnitVolume) : (F.pair G).UnitVolume :=
  fun x => (hF x).pair (hG x)

omit [Fintype μ] in
theorem UnitVolume.trans {G : Move B D S} (hF : F.UnitVolume)
    (hG : G.UnitVolume) (h : Respects R G) : (F.trans G h).UnitVolume :=
  fun x => (hF x).trans (hG x)

omit [Fintype κ] [Fintype μ] in
theorem UnitVolume.rename (hF : F.UnitVolume) {i : ν ≃ ι} {k : μ ≃ κ}
    (hi : A.Names C i) (hk : B.Names D k) (hs : ∀ a b, R (k a) (k b) → S a b) :
    (F.rename hi hk hs).UnitVolume := by
  intro x j
  rw [volume_rename,hF x j]

omit [Fintype κ] in
theorem UnitVolume.weaken {R' : κ → κ → Prop} (hF : F.UnitVolume)
    (h : ∀ i j, R i j → R' i j) : (F.weaken h).UnitVolume := hF

theorem unit_identity (A : Scene E X ι) (R : ι → ι → Prop) :
    (identity A R).UnitVolume := by
  intro x j
  exact (congrArg (· ^ 2) (Adapted.volume_identity (E:=E) (q:=A.order x) j)).trans (one_pow _)

end Move
end ErdosWoods.Comparison.Orders.Filtration
