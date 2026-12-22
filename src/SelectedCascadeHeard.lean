import SelectedCascadeRaw
import SelectedCascadePass

/-! Differential requests on unreduced data. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.I → Type} {A : ∀ k : L.ι, Env (X k.1)}
  {I : Sector} {W : World L.series} {x : W.Val (fun k => X k.1)}

def Heard (A : ∀ k : L.ι, Env (X k.1)) (W : World L.series)
    (x : W.Val (fun k => X k.1)) (I : Sector) (u : ℝ → ℝ) (a : Raw L X) :=
  Clean L A I a ∧ W.Has (L.win I .id 0 u) (fun k q => reduce L a k (x k q))

namespace Heard
variable {u y : ℝ → ℝ} {a b : Raw L X}

theorem zero : Heard A W x I u 0 := by
  refine ⟨.zero,?_⟩
  exact W.has_const _ (fun k => L.red k 0)

variable [∀ m, Finite (X m)]

theorem add (ha : Heard A W x I u a) (hb : Heard A W x I u b) :
    Heard A W x I u (a+b) := by
  refine ⟨ha.1.add hb.1,(ha.2.add hb.2).congr ?_⟩
  filter_upwards [ha.1.code,hb.1.code] with k h₁ h₂
  exact funext fun q => ((L.lab k.1).red_add (h₁ (x k q)) (h₂ (x k q))).symm

theorem sum {α : Type} {s : Finset α} {f : α → Raw L X}
    (ha : ∀ i ∈ s, Heard A W x I u (f i)) : Heard A W x I u (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => add) zero ha

variable {q : L.I → L.B} {d : ℝ}

theorem lifted (hq : Tiny L q d) (hd : 0 < d) (ha : Clean L A I a)
    (h : ∀ q' : ∀ k, L.R k, Attenuates L q' d →
      W.Has (L.win I .id 0 y) (fun k j => q' k * reduce L a k (x k j))) :
    Heard A W x I y (amplify L q a) := by
  obtain ⟨q',hq',he⟩ := hq.take hd
  refine ⟨.scale hq hd ha,(h q' hq').congr ?_⟩
  filter_upwards [he, ha.code] with k h₁ h₂
  funext j
  rw [← h₁.2]
  exact ((L.lab k.1).red_mul h₁.1 (h₂ (x k j))).symm

variable [L.WindowLaws]

theorem along (hq : Tiny L q d) (hd : 0 < d)
    (hy : Radial 0 y) (hu : Radial 0 u)
    (h : ∀ r, 0 < r → y r ≤ u r + d/r) (ha : Heard A W x I u a) :
    Heard A W x I y (amplify L q a) :=
  lifted hq hd ha.1 (fun _ hq' => transfer hy hu h hq' ha.2)

theorem direct [∀ m, Nonempty (X m)] {t : ℝ} (hq : Tiny L q d) (hd : 0 < d)
    (hy : Radial 0 y) (ht : 0 ≤ t) (h : ∀ r, 0 < r → y r ≤ t + d/r)
    (ha : Clean L A I a) (hx : W.Assigns A x)
    (hk : W.At (up t) (fun k j => reduce L a k (x k j))) :
    Heard A W x I y (amplify L q a) :=
  lifted hq hd ha (fun _ hq' => from_tap hy ht h hq' (hx.typed ha.reduced) hk)

#print axioms direct
end Heard
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
