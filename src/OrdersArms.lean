import OrdersGateExchange

/-!
# Deficit bound at a node with arbitrary child alphabets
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

namespace Move

/-- A pair of finite-field inputs with their designated sector types. -/
structure Arms {Z : Type} (E : Env Z) (a : Angle) (n : ℕ) (F : Type) where
  signal : Bool → Z → Fin n → F
  typed : ∀ c, E.Typed (a.side c) (signal c)

namespace Arms

variable (P : Arms A a n F) (R : Arms B a n F)
variable {W : World L}

def fresh (a : Angle) (n : ℕ) (F : Type) : Arms (Segre.env a n F) a n F where
  signal c x j := x (c,j)
  typed c _ _ h := funext fun j => h (c,j) le_rfl

def diff : Arms (A.prod B) a n F where
  signal c x := P.signal c x.1 - R.signal c x.2
  typed c x y h := by dsimp only; rw [P.typed c h.1,R.typed c h.2]

abbrev value (x : W.Val (fun _ => X)) (c : Bool) : Vec W n F :=
  fun i z => P.signal c (x i z)

variable (L) in
def read (t : ℝ) : Reading L A :=
  Read.tap (up t) (fun _ => P.signal false) ⊔
    Read.tap (up t) (fun _ => P.signal true)

omit [Field F] [Finite F] in
theorem sees_read {x : W.Val (fun _ => X)} :
    W.Sees (P.read L t) x ↔ W.Assigns (fun _ => A) x ∧
      ∀ c, W.At (up t) (P.value x c) := by
  rw [read,World.sees_sup,World.sees_tap,World.sees_tap]
  simp only [Bool.forall_bool]
  tauto

omit [Finite X] [Nonempty X] [Field F] [Finite F] in
theorem floor {x : W.Val (fun _ => X)} (hx : W.Assigns (fun _ => A) x) (c : Bool) :
    Width.Side W a c 0 (P.value x c) :=
  ⟨le_rfl,hx.typed (f:=fun _ => P.signal c) (Eventually.of_forall fun _ => P.typed c),
    by rw [Width.widen_zero,up_zero]; exact hx.zero.map (fun _ => P.signal c)⟩

omit [Finite X] [Nonempty X] [Finite F] in
theorem output_typed (k : ℕ) :
    A.Typed a.all (fun x => conv k (P.signal false x) (P.signal true x)) := by
  intro x y xy
  dsimp only
  rw [(P.typed _).mono (a.side_le _) xy, (P.typed _).mono (a.side_le _) xy]

variable (L) in
def mixed (t : ℝ) : Reading L A :=
  Finset.univ.sup fun k : Fin (2*n-1) => (view L a F t).read (fun _ x =>
    conv k (P.signal false x) (P.signal true x))

theorem sees_mixed {x : W.Val (fun _ => X)} :
    W.Sees (P.mixed L t) x ↔ W.Assigns (fun _ => A) x ∧
      ∀ k : Fin (2*n-1), W.Has (view L a F t)
        (gate (P.value x false) (P.value x true) k) := by
  rw [mixed,World.sees_finset_sup]
  apply and_congr_right
  intro hx
  constructor
  · intro h k
    exact (World.sees_read (Eventually.of_forall fun _ => P.output_typed k)).mp
      (h k (Finset.mem_univ _)) |>.2
  · intro h k _
    exact (World.sees_read (Eventually.of_forall fun _ => P.output_typed k)).mpr ⟨hx,h k⟩

theorem cost_le (ht : 0 ≤ t) :
    (P.read L t).UB ⊥ (Asymptotic.const u (a.ω * t * (2*n) * Real.log (Nat.card F))) := by
  have h := (rise (L:=L) (P.typed false) ht).sup (rise (P.typed true) ht)
  rw [sup_idem,← map_add,a.side_false,a.side_true,a.mass_left,a.mass_right] at h
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow] at h
  convert h using 2
  congr 1
  ring

theorem taps_fresh (L : Series u) (a : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ) :
    (fresh a n F).mixed L h = Segre.taps L a n F h := rfl

end Arms
end Move
end ErdosWoods.Comparison.Orders.Tree
