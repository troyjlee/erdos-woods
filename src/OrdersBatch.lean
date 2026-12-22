import OrdersFragmentCost

/-!
# Finite-field batches with shadows at the internal nodes

A node takes two distinct contexts in product. Its field output is
another fresh alphabet, with a mask for the discrepancy on the parent
sector. The only cost of this projection above the new background is
the old (masked) convolution cost.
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

namespace Move.Arms

variable (P : Arms A a n F)

def polynomial (x : X) (k : Fin (2*n)) : F :=
  conv k (P.signal false x) (P.signal true x)

omit [Finite X] [Nonempty X] [Finite F] in
theorem typed_polynomial : A.Typed a.all P.polynomial :=
  fun _ _ h => funext fun k => P.output_typed k h

theorem mixed_le :
    P.mixed L t ≤ Fragment.take L A a.all a.mid t P.polynomial := by
  apply Read.le_iff.mpr
  intro W w hw
  rw [Fragment.take, World.sees_read (Eventually.of_forall fun _ => P.typed_polynomial)] at hw
  apply P.sees_mixed.mpr
  refine ⟨hw.1,fun k => ?_⟩
  exact (World.has_mask_pi (X:=fun _ _ => F) a.mid_le
    (fun i z => P.polynomial (w i z))).mp hw.2 ⟨k.val, by omega⟩

end Move.Arms

structure Batch (L : Series u) (I : Sector) (n : ℕ) (F : Type) where
  X : Type
  [finite : Finite X]
  [ne : Nonempty X]
  env : Env X
  floor : Reading L env
  signal : X → Fin n → F
  typed : env.Typed I signal

attribute [instance] Batch.finite Batch.ne

namespace Batch

variable {H : ℝ}

def ask (P : Batch L I n F) (t : ℝ) : Reading L P.env :=
  Read.tap (up t) (fun _ => P.signal)

def charge (P : Batch L I n F) (t : ℝ) : Asymptotic u :=
  (P.floor ⊔ P.ask t).cost - P.floor.cost

def initial (L : Series u) (I : Sector) (n : ℕ) (F : Type) [Field F] [Finite F] :
    Batch L I n F where
  X := Fin n → F
  env := Env.atom I _
  floor := ⊥
  signal := id
  typed _ _ e := e le_rfl

theorem initial_charge (ht : 0 ≤ t) :
    (initial L I n F).charge t =
      Asymptotic.const u (t*I.mass*n*Real.log (Nat.card F)) := by
  rw [charge,ask]
  let B := Env.atom I (Fin n → F)
  change (⊥ ⊔ (Read.tap (up t) (fun _ => id) : Reading L B)).cost -
    (⊥ : Reading L B).cost = _
  dsimp only [B]
  rw [bot_sup_eq,Read.cost_bot,sub_zero,Read.cost_tap_atom]
  simp [Asymptotic.mk_const,max_eq_left ht,Nat.card_fun,Real.log_pow,mul_comm,mul_left_comm,
    mul_assoc]

variable (x : Batch L a.left n F) (y : Batch L a.right n F)

def arms : Move.Arms (x.env.prod y.env) a n F where
  signal c z := if c then y.signal z.2 else x.signal z.1
  typed c _ _ h := by
    cases c
    · exact x.typed h.1
    · exact y.typed h.2

def bases : Reading L (x.env.prod y.env) :=
  x.floor.left (fun _ => y.env) ⊔ y.floor.right (fun _ => x.env)

def pair (H : ℝ) : Batch L a.mid (2*n) F where
  X := (x.X × y.X) × (Fin (2*n) → F)
  env := Fragment.extend (x.env.prod y.env) a.mid (Fin (2*n) → F)
  floor := Fragment.attach (bases x y) a.all a.mid H (arms x y).polynomial
  signal := Prod.snd
  typed _ _ e := e.2 le_rfl

theorem pair_charge (hH : 0 ≤ H) (ht : t ≤ H) :
    ((bases x y) ⊔ (arms x y).mixed L t).cost - (bases x y).cost ≤
    (pair x y H).charge t := by
  apply le_trans (sub_le_sub (Read.cost_mono (sup_le_sup le_rfl (arms x y).mixed_le)) le_rfl)
  exact (Fragment.increment a.mid_le (arms x y).typed_polynomial hH ht (bases x y)).symm.le

end Batch
end ErdosWoods.Comparison.Orders.Tree
