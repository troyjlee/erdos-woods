import OrdersSweepLayers

/-!
# Separating the rates of different embeddings

The split auxiliary prime is taken outside the discriminant. All off-diagonal
contacts within one shift are therefore units, even at high orders.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

open OAI.NumberTheory.Transcendence.Arith
variable {d : ℕ} {τ : A → K →+* ℂ_[p]}


theorem layers_le (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {f : Fin j → Strip b} (hf : ∀ i, f i ≤ g) :
    layers T I s f ≤ T.jet I s j g :=
  Finset.sup_le fun i _ => (T.jet_mono I s _ (hf i)).trans (Jet.depth_mono T I hs hj
    (Nat.succ_le_of_lt i.isLt) _)

theorem die (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (f : Fin j → Strip b) :
    T.C.star (P.eta s ^ j) (layers T I s f) = ⊥ := by
  rw [layers,Coeff.star_finset_sup]
  apply le_bot_iff.mp
  refine Finset.sup_le fun i _ => le_of_eq ?_
  exact T.C.kill_dvd (Jet.kill T I hs (by omega : 2*(i.val+1) ≤ b.n) (f i))
    (pow_dvd_pow _ (Nat.succ_le_of_lt i.isLt))

theorem unchanged (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) {a : P.R}
    (ha : ‖P.ev s a‖ = 1) (f : Fin j → Strip b) :
    T.C.star a (layers T I s f) = layers T I s f := by
  rw [layers,Coeff.star_finset_sup]
  exact Finset.sup_congr rfl fun i _ => Jet.unit T I hs (by omega) ha _

omit [Fintype A] in
theorem fan_cost (hd : d ≤ b.shifts) (hj : 2*j ≤ b.n) (hτ : Function.Injective τ)
    (hu : ‖(discr K : ℂ_[p])‖ = 1) (f : A → Fin j → Strip b)
    (S : Finset A) :
    (∑ a ∈ S, ∑ i, (f a i).area) ≤
      (S.sup fun a => layers T I (d,τ a) (f a)).cap := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha,Finset.sup_insert,← T.C.cap_add (P.eta (d,τ a) ^ j),
      add_comm (T.C.star _ _).cap]
    refine add_le_add ((layers_cost T I (s:=(d,τ a)) hd hj (f a)).trans (cap_mono ?_))
      (ih.trans (cap_mono ?_))
    · exact T.C.le_ker.mpr ⟨le_sup_left, die T I hd hj _⟩
    · refine Finset.sup_le fun c hc => ?_
      have e := P.contact_unram hu d (hτ.ne (ne_of_mem_of_not_mem hc ha))
      have e' : ‖P.ev (d,τ c) (P.eta (d,τ a)^j)‖ = 1 := by rw [map_pow,norm_pow,e,one_pow]
      rw [← unchanged T I (s:=(d,τ c)) hd hj e' (f c)]
      exact T.C.star_mono _ (le_sup_of_le_right
        (le_sup (f:=fun a => layers T I (d,τ a) (f a)) hc))

#print axioms fan_cost
end ErdosWoods.Comparison.Orders.Tree.Sweep
