import OrdersC5
import OrdersTrainCost

/-! # Uniform control of all increasing schedules -/

set_option autoImplicit false
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Filter
variable {n c k : ℕ} {p : Track n c k}

theorem Track.size (h : p.legal) : p.length ≤ n := by
  have hp : (p.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((show List.Pairwise (fun a b => a.1 < b.1) p from h).imp
      (fun h => ne_of_lt h))
  simpa using hp.length_le_card

theorem Track.finite (n c k : ℕ) : Finite {v : Track n c k // v.legal} := by
  let f : {v : Track n c k // v.legal} → (i : Fin (n+1)) × List.Vector (Turn n c k) i.val :=
    fun v => ⟨⟨v.val.length,Nat.lt_succ_of_le (Track.size v.property)⟩,v.val,rfl⟩
  refine Finite.of_injective f fun x y h => Subtype.ext ?_
  exact congrArg (fun a => a.2.val) h

theorem Track.eventually {T : Type} {l : Filter T} {f : T → Track n c k → Prop}
    (h : ∀ v : Track n c k, v.legal → ∀ᶠ t in l, f t v) :
    ∀ᶠ t in l, ∀ v : Track n c k, v.legal → f t v := by
  have := Track.finite n c k
  have ha : ∀ᶠ t in l, ∀ v : {v : Track n c k // v.legal}, f t v :=
    Filter.eventually_all.mpr fun v => h v v.property
  exact ha.mono fun _ h' v hv => h' ⟨v,hv⟩

#print axioms Track.eventually
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
