import OrdersFragment

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

namespace Fragment
variable {G : Type} [Finite G] [AddCommGroup G] {J : Sector} {f : X → G} {H : ℝ}
variable {W : World L}

def attach (R : Reading L A) (I J : Sector) (H : ℝ) (f : X → G) :
    Reading L (extend A J G) :=
  R.left (fun _ => Env.atom J G) ⊔ residual L A I J H f

theorem base_cost (h : J ≤ I) (hf : A.Typed I f) (hH : 0 ≤ H) (R : Reading L A) :
    (attach R I J H f).cost = R.cost + Asymptotic.const u (J.mass*H*Real.log (Nat.card G)) := by
  let B := Env.atom J G
  let U : Reading L B := Read.tap (up H) (fun _ => id)
  have hU : U.cost = Asymptotic.const u (J.mass*H*Real.log (Nat.card G)) := by
    simp [U,B,Read.cost_tap_atom,Asymptotic.mk_const,max_eq_left hH]
  apply le_antisymm
  · have h₀ := ((residual_cost (L:=L) h hf hH).sup_left (R.left (fun _ => B))).cost
    rw [sup_bot_eq,Read.cost_left] at h₀
    exact h₀
  · rw [← hU]
    refine Read.cost_decouple' le_sup_left (take L A I J H f) ?_
    rw [Read.right,Read.comap_tap (Eventually.of_forall fun _ => Env.local_snd)]
    change high L A J G H ≤ _ ⊔ _
    unfold attach
    rw [sup_assoc,← reveals h hf le_rfl]
    exact le_sup_of_le_right le_sup_right

theorem increment (h : J ≤ I) (hf : A.Typed I f) (hH : 0 ≤ H) (ht : t ≤ H)
    (R : Reading L A) :
    (attach R I J H f ⊔ high L A J G t).cost - (attach R I J H f).cost =
    (R ⊔ take L A I J t f).cost - R.cost := by
  have eq : attach R I J H f ⊔ high L A J G t =
      attach (R ⊔ take L A I J t f) I J H f := by
    rw [attach, attach, sup_assoc, reveals h hf ht, Read.left, Read.left, Read.left,
      Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
    ac_rfl
  rw [eq,base_cost h hf hH,base_cost h hf hH,add_sub_add_right_eq_sub]

#print axioms increment
end Fragment
end ErdosWoods.Comparison.Orders.Tree
