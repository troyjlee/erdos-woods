import OrdersDeterminant

/-!
# Using triangularizations computed over the number field

Packet representatives are first cleared by m. Changes of basis are
cleared independently by r. The leading multiplier m*r is positive in
valuation units, and the contribution from r cancels exactly against
the extra determinant loss.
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
variable {X : γ → Column N → K} {m r₀ : 𝓞 K}
variable {E : γ → Column N → 𝓞 K} {w : Jets.Slot p K → γ → ℕ}


structure FieldLifts (N : β → ℕ) (A : β → Stage P) (S : Finset (Jets.Slot p K))
    (X : γ → Column N → K) (w : Jets.Slot p K → γ → ℕ) where
  mat : Jets.Slot p K → β → Pairing (𝓞 K)
  match_active : ∀ s ∈ S, ∀ a : Column N, 0 < vector N A s a →
    (mat s a.1).map P.of = (A a.1).matrix s
  lift : ∀ s ∈ S, Filtration.Lift X (w s) (vector N A s)
    (fun a => (mat s a).map (algebraMap (𝓞 K) K)) 1

namespace FieldLifts
variable (C : FieldLifts N A S X w)

def Integral (m r₀ : 𝓞 K) (E : γ → Column N → 𝓞 K) :=
  ∀ s, ∀ hs : s ∈ S, (C.lift s hs).Integral m r₀ E

theorem clear (hm : m ≠ 0) (he : Clears m X E) :
    ∃ r₀ : 𝓞 K, r₀ ≠ 0 ∧ Nonempty (C.Integral m r₀ E) := by
  obtain ⟨r₀,hr,hh⟩ := Lift.integral_family
    (fun s : S => C.lift s.val s.property) hm he
  exact ⟨r₀,hr,⟨fun s hs => Classical.choice (hh ⟨s,hs⟩)⟩⟩

def convert (c : C.Integral m r₀ E) : Lifts N A S (m*r₀) E w :=
  ⟨C.mat,C.match_active,fun s hs => (c s hs).data⟩

def loss (n : ℕ) : ℝ :=
  ∑ s ∈ S, if hs : s ∈ S then shiftedValue s (multiple (C.lift s hs) n) else 0

def gain (m : 𝓞 K) (n : ℕ) := (∑ a, (A a).cost (N a) m) - C.loss n

theorem loss_after (hr : r₀ ≠ 0) (h : C.Integral m r₀ E)
    (hw : ∀ s ∈ S, ∀ i, w s i ≤ n) :
    (C.convert h).loss n = C.loss n +
      ∑ s ∈ S, (∑ i, (w s i : ℝ)) * P.w s (P.of r₀) := by
  rw [Lifts.loss,loss,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Lifts.detAt,dite_eq_left hs,dite_eq_left hs]
  exact integral_determinant P s hr (h s hs) (hw s hs)

theorem cost_sum (hm : m ≠ 0) (hr : r₀ ≠ 0) (h : C.Integral m r₀ E)
    (hw : ∀ s ∈ S, ∀ i, w s i ≤ n)
    (hc : ∀ a, ∀ s ∈ (A a).main ++ (A a).offset, s ∈ S) :
    (∑ a, (A a).cost (N a) (m*r₀)) = (∑ a, (A a).cost (N a) m) +
      ∑ s ∈ S, (∑ i, (w s i : ℝ)) * P.w s (P.of r₀) := by
  have hn (a : 𝓞 K) (ha : a ≠ 0) (s : Jets.Slot p K) : P.ev s (P.of a) ≠ 0 := by
    rw [P.ev_of,map_ne_zero_iff _ s.2.injective]
    exact_mod_cast ha
  have hl (a : 𝓞 K) := sum_prefix (C.convert h) hw hc (P.of a)
  simp only [cost,Finset.sum_add_distrib]
  rw [← hl,← hl,add_assoc (_ + _)]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul,P.w_mul (hn m hm s) (hn r₀ hr s),mul_add]

theorem gain_after (hm : m ≠ 0) (hr : r₀ ≠ 0) (h : C.Integral m r₀ E)
    (hw : ∀ s ∈ S, ∀ i, w s i ≤ n)
    (hc : ∀ a, ∀ s ∈ (A a).main ++ (A a).offset, s ∈ S) :
    (C.convert h).gain n = C.gain m n := by
  rw [Lifts.gain, gain, C.loss_after hr h hw, C.cost_sum hm hr h hw hc, add_sub_add_right_eq_sub]

#print axioms clear
#print axioms gain_after
end FieldLifts
end Stage
end ErdosWoods.Comparison.Orders.Jet
