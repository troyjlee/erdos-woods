import OrdersRunKeys

/-!
# Product of uniformizer rings and a compatible input assignment

The input at one local factor need not be a function of that
factor's digits alone. Only recovery from the tuple of all local
digits at a given leaf is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]


structure Deck (V : Type) (m : ℕ) where
  k : V → ℕ
  pos : ∀ v, 0 < k v
  F : V → Type
  D : V → Type
  [field : ∀ v, Field (F v)]
  [finite : ∀ v, Finite (F v)]
  [ring : ∀ v, CommRing (D v)]
  [small : ∀ v, Finite (D v)]
  p : ∀ v, Digit (D v) (F v) (Batch.size (k v) m)

attribute [instance] Deck.field Deck.finite Deck.ring Deck.small

variable {s : Shape} {m : ℕ} {η : ℝ}
variable {q : Direction η s I} {hs : s.height ≤ m}

namespace Deck
variable (U : Deck V m)


abbrev n (v : V) := Batch.size (U.k v) m
abbrev digits (v : V) (j : s.Leaf) := Fin (s.keys (U.k v) m j) → U.F v
abbrev seed (v : V) (j : s.Leaf) (x : U.D v) : U.digits v j :=
  fun i => (U.p v).readDigit x i.val

omit [Fintype V] in
theorem nonzero (v : V) : U.n v ≠ 0 := by
  rw [n,Batch.size_eq]
  have := U.pos v
  positivity

def pack (L : Series u) (H : ℝ) (q : Direction η s I) (hs : s.height ≤ m) :
    Spectrum L I H V where
  n := U.n
  F := U.F
  group v := Batch.raw L (U.F v) H (U.k v) m q hs
  walk v := Batch.track L (U.F v) H (U.k v) m q hs

abbrev word (L : Series u) (H : ℝ) (q : Direction η s I) (hs : s.height ≤ m)
    (v : V) (j : s.Leaf) (x : (U.pack L H q hs).Inputs) : U.digits v j :=
  Batch.source L (U.F v) H (U.k v) m q hs j (x v)

theorem word_typed (v : V) (j : s.Leaf) :
    (U.pack L H q hs).env.Typed (q.sector j) (U.word L H q hs v j) :=
  fun _ _ h => Batch.source_typed (q:=q) (ht:=hs) (H:=H) (k:=U.k v) j (h v)

structure Wires (U : Deck V m) (q : Direction η s I) (A : Env X) where
  leaf : ∀ v, s.Leaf → X → U.D v
  out : ∀ v, X → U.D v
  typed : ∀ v j, A.Typed (q.sector j) (leaf v j)
  recover : ∀ j x y, (∀ v, U.seed v j (leaf v j x) = U.seed v j (leaf v j y)) →
    ∀ v, leaf v j x = leaf v j y

namespace Wires
variable {U} (g : Wires U q A)

def raw (L : Series u) (H : ℝ) (hs : s.height ≤ m) :
    Spectrum.Raw (U.pack L H q hs) X where
  D := U.D
  p := U.p
  out := g.out

def tap (L : Series u) (t : ℝ) : Reading L A :=
  Read.tap (up t) (fun _ x v j => U.seed v j (g.leaf v j x))

def diff (L : Series u) (H : ℝ) (hs : s.height ≤ m) (v : V) (j : s.Leaf)
    (z : X × (U.pack L H q hs).Inputs) : U.digits v j :=
  U.seed v j (g.leaf v j z.1) - U.word L H q hs v j z.2

omit [Finite X] [Nonempty X] in
theorem diff_typed (v : V) (j : s.Leaf) :
    (A.prod (U.pack L H q hs).env).Typed (q.sector j) (g.diff L H hs v j) := by
  intro x y h
  unfold diff
  rw [g.typed v j h.1,U.word_typed (L:=L) (H:=H) (hs:=hs) (q:=q) v j h.2]

def link (L : Series u) (H c : ℝ) (hs : s.height ≤ m) :
    Reading L (A.prod (U.pack L H q hs).env) :=
  Finset.univ.sup fun v => Finset.univ.sup fun j =>
    Read.tap (up (H+c)) (fun _ => g.diff L H hs v j)

theorem sees_link {w : Signal W (X × (U.pack L H q hs).Inputs)}
    (ha : W.Assigns (fun _ => A.prod (U.pack L H q hs).env) w) :
    W.Sees (g.link L H c hs) w ↔
    ∀ v j, W.At (up (H+c)) (fun i z => g.diff L H hs v j (w i z)) := by
  simp only [link,World.sees_finset_sup,Finset.mem_univ,forall_true_left,
    World.sees_tap,ha,true_and]

end Wires
end Deck
end ErdosWoods.Comparison.Orders.Tree
