import OrdersStage

/-!
# Summing the stage costs

The separating heights only occur in the assumptions. Each stage pays
its total order times the area of the full strip, less the measured
leading volume from its bottom portion.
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


def vector (N : β → ℕ) (A : β → Stage P) (s : Jets.Slot p K) (a : Column N) : ℕ :=
  (A a.1).orders (N a.1) s a.2

def gauges (N : β → ℕ) (A : β → Stage P) :=
  Matrix.blockDiagonal' (fun i => (A i).gauge (N i))

structure Windows (N : β → ℕ) (A : β → Stage P)
    (S : Finset (Jets.Slot p K)) (D : Band) (c : 𝓞 K)
    (d : Column N → ℝ) (g : Strip b) where
  cut : β → Strip b
  under : ∀ a, cut a ≤ g
  ready : ∀ a, (A a).Ready S D c (N a) (fun i => d ⟨a,i⟩) (cut a)
  gap : ∀ a, ∀ k : Column N, k.1 < a → (cut a).Ceil (d k)

omit [Fintype β] in
theorem Windows.budget (W : Windows N A S D c d g)
    (s : Jets.Slot p K) (a : Column N) : 2 * vector N A s a ≤ b.n :=
  limit_order (A a.1).main (A a.1).offset s (W.ready a.1).precision a.2

/-- Only active rows need a nontrivial lift, and both triangularity and
the diagonal coefficients are imposed only on active rows. -/
structure Shape (A : β → Stage P) (S : Finset (Jets.Slot p K)) (c : 𝓞 K)
    (Y : Jets.Slot p K → Column N → Column N → 𝓞 K) : Prop where
  later : ∀ s ∈ S, ∀ a, 0 < vector N A s a → ∀ k, a.1 < k.1 → Y s a k = 0
  lead : ∀ s ∈ S, ∀ a, 0 < vector N A s a → ∀ k,
    P.of (Y s a ⟨a.1,k⟩) = P.of c * rho (N a.1) ((A a.1).matrix s) a.2 k

variable (W : Windows N A S D c d g)

include W in
theorem stage_cost (hc : c ≠ 0) (hs : ∀ s ∈ S, s.1 ≤ b.shifts)
    (hy : Shape A S c Y) (a : β) :
    (blockView T I S (A a).main (A a).offset (fun s i => Y s ⟨a,i⟩) g).defect
      (listen I (Column N) (p.val^b.n) (gauges N A) d) ≤
        (A a).mass (N a) * g.area - D.width * (A a).cost (N a) c := by
  let a1 := W.ready a
  have h := block_price T I (fun k => (A k).gauge (N k)) (B:=fun k => rho (N k) (A k).inv)
    (fun k => (A k).inv_gauge (N k)) hs d (W.gap a)
    (l:=(A a).main) (h:=(A a).offset) (V:=fun s i => Y s ⟨a,i⟩)
    (fun s h i hi k hk => hy.later s h ⟨a,i⟩ hi k hk)
    (F:=(A a).matrix) (c:=c)
    (fun s h i hi => funext fun k => hy.lead s h ⟨a,i⟩ hi k)
    a1.in_slots a1.precision (W.under a)
  refine h.trans ((add_le_add le_rfl ((A a).priced T I hc hs a1)).trans (le_of_eq ?_))
  unfold mass
  ring

omit [LinearOrder β] in
theorem views (S : Finset (Jets.Slot p K))
    (Y : Jets.Slot p K → Column N → Column N → 𝓞 K) (A : β → Stage P) (g : Strip b) :
    (S.sup fun s => (observations T I s (Y s) (vector N A s) g).pull (literals T (Column N))) ≤
    Finset.univ.sup fun a : β =>
      blockView T I S (A a).main (A a).offset (fun s i => Y s ⟨a,i⟩) g := by
  refine Finset.sup_le fun s hs => ?_
  rw [observations,pull_finset_sup]
  apply Finset.sup_le
  rintro ⟨a,i⟩ _
  refine le_trans ?_ (Finset.le_sup (f:=fun k : β =>
    blockView T I S (A k).main (A k).offset (fun s j => Y s ⟨k,j⟩) g) (Finset.mem_univ a))
  unfold blockView
  refine le_trans ?_ (Finset.le_sup (f:=fun s =>
    Finset.univ.sup fun j => exposure T I s (order (A a).main (A a).offset s j) (Y s ⟨a,j⟩) g) hs)
  exact Finset.le_sup (f:=fun j =>
    exposure T I s (order (A a).main (A a).offset s j) (Y s ⟨a,j⟩) g) (Finset.mem_univ i)

include W in
theorem total_cost (hc : c ≠ 0) (hs : ∀ s ∈ S, s.1 ≤ b.shifts) (hy : Shape A S c Y) :
    (S.sup fun s =>
      (observations T I s (Y s) (vector N A s) g).pull (literals T (Column N))).defect
      (listen I (Column N) (p.val^b.n) (gauges N A) d) ≤
        ∑ a, ((A a).mass (N a) * g.area - D.width * (A a).cost (N a) c) := by
  let Q := listen (L:=L) I (Column N) (p.val^b.n) (gauges N A) d
  have hQ : (Finset.univ.sup fun _ : β => Q) ≤ Q := Finset.sup_le fun _ _ => le_rfl
  refine (defect_mono (views T I S Y A g) hQ).trans ((defect_finset_sup _ _ _).trans ?_)
  exact Finset.sum_le_sum fun a _ => stage_cost T I W hc hs hy a

#print axioms total_cost
end Stage
end ErdosWoods.Comparison.Orders.Jet
