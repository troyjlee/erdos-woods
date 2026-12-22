import OrdersStageSum

/-!
# Triangular measurements over a finite set of slots

The filtration depends on the slot. The block weights, flag bases and
the tested arithmetic packet rows are shared.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]

variable {S : Finset (Jets.Slot p K)} {l h : List (Jets.Slot p K)}
variable {f : Strip b} {c : 𝓞 K}
variable {F : Jets.Slot p K → Pairing P.R}

namespace Stage
variable {A : β → Stage P} {d : Column N → ℝ}
variable {Y : Jets.Slot p K → Column N → Column N → 𝓞 K}
variable {E : γ → Column N → 𝓞 K} {w : Jets.Slot p K → γ → ℕ}


/-- A supply of integral triangularizations. No prescription is needed
at slots outside S. -/
structure Lifts (N : β → ℕ) (A : β → Stage P) (S : Finset (Jets.Slot p K)) (c : 𝓞 K)
    (E : γ → Column N → 𝓞 K) (w : Jets.Slot p K → γ → ℕ) where
  mat : Jets.Slot p K → β → Pairing (𝓞 K)
  match_active : ∀ s ∈ S, ∀ a : Column N, 0 < vector N A s a →
    (mat s a.1).map P.of = (A a.1).matrix s
  lift : ∀ s ∈ S, Filtration.Lift E (w s) (vector N A s) (mat s) c

namespace Lifts

variable (C : Lifts N A S c E w)

def lifted (s : Jets.Slot p K) : Column N → Column N → 𝓞 K :=
  if hs : s ∈ S then (C.lift s hs).U else 0

theorem lifted_eq (s : Jets.Slot p K) (hs : s ∈ S) :
    C.lifted s = (C.lift s hs).U := dite_eq_left hs

theorem shape : Shape A S c C.lifted := by
  constructor
  · intro s hs a ha k hk
    rw [C.lifted_eq s hs]
    exact (C.lift s hs).later a ha k hk
  · rintro s hs ⟨a,i⟩ ha k
    rw [C.lifted_eq s hs,(C.lift s hs).leading a i ha k,map_mul,
      ← C.match_active s hs ⟨a,i⟩ ha,← rho_map]
    rfl

def detAt (n : ℕ) (s : Jets.Slot p K) : ℝ :=
  if hs : s ∈ S then determinantCharge P s (C.lift s hs).layer n else 0

def loss (n : ℕ) : ℝ := ∑ s ∈ S, C.detAt n s

variable (W : Windows N A S D c d g)

def original (S : Finset (Jets.Slot p K))
    (E : γ → Column N → 𝓞 K) (w : Jets.Slot p K → γ → ℕ) (g : Strip b) :=
  S.sup fun s => (observations T I s E (w s) g).pull (literals T (Column N))

include W in
theorem replace (hs : ∀ s ∈ S, s.1 ≤ b.shifts) (hg : g.On D)
    (hn : 2*n ≤ b.n) (hw : ∀ s ∈ S, ∀ i, w s i ≤ n) :
    (original T I S E w g).defect
      (S.sup fun s => (observations T I s (C.lifted s) (vector N A s) g).pull
        (literals T (Column N))) ≤ C.loss n * D.width := by
  rw [loss, Finset.sum_mul]
  refine (defect_finset_sup _ _ _).trans (Finset.sum_le_sum fun s hs' => ?_)
  rw [C.lifted_eq s hs',detAt,dite_eq_left hs']
  exact (defect_pull_le _ _ _).trans
    (slot_cost T I (hs s hs') hn (hw s hs') (W.budget s) hg (C.lift s hs').layer)

def gain (n : ℕ) := (∑ a, (A a).cost (N a) c) - C.loss n

include W in
theorem triangular_price (hc : c ≠ 0) (hs : ∀ s ∈ S, s.1 ≤ b.shifts) (hg : g.On D)
    (hn : 2*n ≤ b.n) (hw : ∀ s ∈ S, ∀ i, w s i ≤ n) :
    (original T I S E w g).defect
      (listen I (Column N) (p.val^b.n) (gauges N A) d) ≤
      (∑ a, (A a).mass (N a)) * g.area - D.width * C.gain n := by
  refine (defect_triangle _ _ _).trans ((add_le_add (C.replace T I W hs hg hn hw)
    (total_cost T I W hc hs C.shape)).trans (le_of_eq ?_))
  rw [gain,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

#print axioms triangular_price
end Lifts
end Stage
end ErdosWoods.Comparison.Orders.Jet
