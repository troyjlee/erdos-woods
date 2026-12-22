import OrdersBatch

/-!
# One-node recurrence for the capacity deficit

The assertion is uniform in the temperature up to the fixed ceiling H.
The coefficient of each child deficit is exactly 1.
-/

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

namespace Batch
variable {H : ℝ}

def deficit (P : Batch L I n F) (t : ℝ) : Asymptotic u :=
  Asymptotic.const u (t*I.mass*n*Real.log (Nat.card F)) - P.charge t

theorem deficit_nonneg (P : Batch L I n F) (ht : 0 ≤ t) : 0 ≤ P.deficit t := by
  unfold deficit charge
  rw [sub_nonneg,sub_le_iff_le_add']
  have h := ((rise (L:=L) P.typed ht).sup_left P.floor).cost
  rw [sup_bot_eq, Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow] at h
  convert h using 2
  <;> first | rfl | (congr 1; ring)

@[simp] theorem deficit_initial (ht : 0 ≤ t) : (initial L I n F).deficit t = 0 := by
  rw [deficit,initial_charge ht,sub_self]

variable (x : Batch L a.left n F) (y : Batch L a.right n F)

omit [Field F] [Finite F] in
theorem inputs_charge (t : ℝ) :
    ((bases x y) ⊔ (arms x y).read L t).cost - (bases x y).cost =
      x.charge t + y.charge t := by
  have e : (arms x y).read L t = (x.ask t).left (fun _ => y.env) ⊔
      (y.ask t).right (fun _ => x.env) := by
    rw [ask,ask,Read.left,Read.right,
      Read.comap_tap (Eventually.of_forall fun _ => Env.local_fst),
      Read.comap_tap (Eventually.of_forall fun _ => Env.local_snd)]
    rfl
  have h : bases x y ⊔ (arms x y).read L t =
      (x.floor ⊔ x.ask t).left (fun _ => y.env) ⊔
      (y.floor ⊔ y.ask t).right (fun _ => x.env) := by
    simp only [bases,e,Read.left,Read.right]
    rw [Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst),
      Read.comap_sup (Eventually.of_forall fun _ => Env.local_snd)]
    ac_rfl
  rw [h,bases,Read.cost_prod,Read.cost_prod,charge,charge]
  abel

def loss (η : ℝ) (n : ℕ) := 10*η*(n:ℝ) + Real.sqrt n

theorem deficit_pair (sat : Segre.Saturated L) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (pair x y H).deficit t ≤ x.deficit (3*t) + y.deficit (3*t) +
      Asymptotic.const u (t*a.ω * Real.log (Nat.card F) * loss a.η (2*n)) := by
  have C := (arms x y).conditional sat (bases x y) ht
  have D := pair_charge x y (ht.trans ht') ht'
  have E := inputs_charge x y (3*t)
  let p := 3*t*a.ω*n*Real.log (Nat.card F)
  let w := t*a.ω*(2*(n:ℝ))*Real.log (Nat.card F)
  let z := t*a.ω*Real.log (Nat.card F)*loss a.η (2*n)
  have hp : a.ω*(3*t)*(2*(n:ℝ))*Real.log (Nat.card F) = p+p := by unfold p; ring
  have hw : t*a.ω*Real.log (Nat.card F)*(2*(n:ℝ)*(1-10*a.η)-Real.sqrt (2*n)) =
      w - z := by
    unfold w z loss
    push_cast
    ring
  rw [hp,hw,map_add,map_sub] at C
  let c := Asymptotic.const u
  have Q := (sub_le_sub_left (show (c w - c z) +
      (((bases x y) ⊔ (arms x y).read L (3*t)).cost - (c p + c p)) ≤
      (pair x y H).charge t + (bases x y).cost by
        rw [add_comm]
        exact C.trans (sub_le_iff_le_add.mp D)) (c w + (bases x y).cost))
  unfold deficit
  rw [a.mass_mid,a.mass_left,a.mass_right,Nat.cast_mul,Nat.cast_ofNat,sub_add_sub_comm,← E]
  change c w - _ ≤ c p + c p - _ + c z
  convert Q using 1 <;> abel

#print axioms deficit_pair
end Batch
end ErdosWoods.Comparison.Orders.Tree
