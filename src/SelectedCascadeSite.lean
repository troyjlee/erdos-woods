import SelectedCascadePulse

/-! A family confined to a single site can use every integral
    polynomial combination of the observations available there. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice

namespace Site
variable {D X : Type} [Fintype D] [Finite X] (L : PriceModel) (f : D → X → L.K)

def bank : Leg L X := ∑ d, Leg.power L (f d)

theorem closed : (bank L f).Closed := Leg.Closed.sum fun d _ => Leg.closed_power L (f d)

def ring : Subring (X → L.K) := (closed L f).subring

theorem fixed {a : L.K} (ha : L.av a ≤ 1) :
    (fun _ : X => a) ∈ ring L f := (bank L f).const_mem _ ha

theorem coord {d : D} (h : ∀ x, L.av (f d x) ≤ 1) :
    f d ∈ ring L f := by
  have hle : Leg.power L (f d) ≤ bank L f :=
    single_le_sum (fun j _ => (Leg.power L (f j)).nonneg) (mem_univ d)
  exact Leg.le_iff.mp hle (Leg.mem_power h)

variable {a : Plane} {M : Leg L X} {g : Fam L.K X}

omit [Finite X] in
theorem one_site (ht : ∀ i j, g.lay.rel a i j → i = j)
    (h : ∀ j, (fun x => g.coeff x j) ∈ M.space) :
    ∃ Z, (M.atSite a).Gen Z ∧ Z.Sim L.int g := by
  obtain ⟨m,t,ht'⟩ := M.exists_gen

  refine ⟨Fam.atom a t,ht'.atSite a,
    (ht'.sim (g := fun j x => g.coeff x j) a h).trans ?_⟩
  refine Fam.sim_pull id ?_ (fun _ _ => rfl)
  intro s i j hs
  exact fun hsa => ht i j (hsa ▸ hs)

variable {A ν B : Type} [Field A] [Field B] [Nonempty X]
  {ι : D → Type} [Finite ν] (R : Rig A X ι)
  (U : Pulse ν A X D) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem present {s : Plane} {g : Fam p.lab.K X}
    (hr : ∀ d, up (R.top d) = s)
    (h : ∀ d x, p.av (U.read a w d x) ≤ 1)
    (ht : ∀ i j, g.lay.rel s i j → i = j)
    (hg : ∀ j, (fun x => g.coeff x j) ∈ ring p.lab (U.read a w)) :
    ∃ Z, (U.signal R a p w).Gen Z ∧ Z.Sim p.lab.int g := by
  rw [U.signal_eq R a p w h]
  simp_rw [hr]
  rw [← Leg.place_sum]
  exact one_site p.lab ht hg

#print axioms present
end Site
end ErdosWoods.Comparison.Orders.Cascade
