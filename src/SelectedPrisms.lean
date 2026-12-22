module

public import OAI.NumberTheory.Beal.Jets.PrismLift
public import Mathlib.Algebra.DualNumber
import all OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.PrismTensor

/-!
# Compatible coefficient prisms

We use the same Fontaine ring at both coefficient fields.  The tensor
description is needed only to produce the commutative diagrams below.
The subsequent comparison works entirely with these diagrams.
-/

set_option autoImplicit false
noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets

namespace ErdosWoods.Comparison.Orders.Descent

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

@[expose] public section

/-- A comparison of two evaluation fibres, optionally at different shifts. -/
structure ShiftMap (f : F →+* E) (P : Prism p F) (Q : Prism p E) (s t : ℕ) where
  map : P.R →+* Q.R
  ev (τ : E →+* ℂ_[p]) (x : P.R) :
    Q.ev (t,τ) (map x) = P.ev (s,τ.comp f) x
  xi : map (P.xi s) = Q.xi t

/-- A single map on the whole prism, preserving the integral and
Teichmüller coordinates as well as evaluation. -/
structure Restriction (f : F →+* E) (P : Prism p F) (Q : Prism p E) where
  map : P.R →+* Q.R
  ev (s : ℕ) (τ : E →+* ℂ_[p]) (x : P.R) :
    Q.ev (s,τ) (map x) = P.ev (s,τ.comp f) x
  of (a : 𝓞 F) : map (P.of a) = Q.of (RingOfIntegers.mapRingHom f a)
  teich (s : ℕ) (x : ℂ_[p]) : map (P.teich s x) = Q.teich s x
  teich_iff (x : Q.R) : Q.isTeich x ↔ ∃ y, P.isTeich y ∧ map y = x
  deriv : P.D = Q.D

def Restriction.shift {f : F →+* E} {P : Prism p F} {Q : Prism p E}
    (m : Restriction f P Q) (s : ℕ) : ShiftMap f P Q s s where
  map := m.map
  ev := m.ev s
  xi := by rw [P.xi_def,Q.xi_def,map_sub,map_natCast,m.teich]

/-- Changing the embedding and the shift simultaneously. -/
def Homogeneous (Q : Prism p E) : Prop :=
  ∀ (g : Gal(E/ℚ)) (s t : ℕ), Nonempty (ShiftMap g.toRingHom Q Q s t)

/-- A bracket and its derivative as a dual number. The named constructor
keeps natural powers in the dual-number ring, not the product ring. -/
def tangent (P : Prism p F) (x : ℂ_[p]) : DualNumber ℂ_[p] := ⟨x,P.D x⟩

/-- First jets of the evaluation maps. -/
structure Dual (P : Prism p F) where
  ev2 : Slot p F → P.R →+* DualNumber ℂ_[p]
  fst_dualEv (i : Slot p F) (x : P.R) :
    TrivSqZeroExt.fst (ev2 i x) = P.ev i x
  dualEv_xi (i : Slot p F) : ev2 i (P.xi i.1) = ⟨0,-1⟩
  dualEv_const (i : Slot p F) (x : 𝓞 F) : ev2 i (P.of x) = ⟨i.2 x,0⟩
  dualEv_teich (i : Slot p F) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ev2 i (P.teich i.1 x) = ⟨x,P.D x⟩
  dualEv_teich_power (s : ℕ) (σ : F →+* ℂ_[p]) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ev2 (s,σ) (P.teich 0 x) = tangent P x ^ (p.val^s)
  dualSq (i : Slot p F) (x : P.R) (h : ev2 i x = 0) : P.eta i ^ 2 ∣ x

end

variable [IsGalois ℚ F] [IsGalois ℚ E]

private def restrict (A : Fontaine p) (f : F →+* E) :
    Restriction f (A.prism F) (A.prism E) where
  map := A.pair (A.incl E) ((A.const E).comp (RingOfIntegers.mapRingHom f))
  ev s τ x := by
    let m := A.pair (A.incl E) ((A.const E).comp (RingOfIntegers.mapRingHom f))
    have h : (A.ev s τ).comp m = A.ev s (τ.comp f) := by
      apply A.pair_ext
      · intro a
        simp [m]
      · intro a
        simp [m,RingOfIntegers.mapRingHom_apply]
    exact RingHom.congr_fun h x
  of _ := A.pair_const _ _ _
  teich _ _ := A.pair_incl _ _ _
  teich_iff x := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨A.incl F a, ⟨a,ha,rfl⟩, A.pair_incl _ _ _⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨a,ha,(A.pair_incl _ _ _).symm⟩
  deriv := rfl

private theorem homogeneous (A : Fontaine p) : Homogeneous (A.prism E) := by
  intro g s t
  let b := (A.frob t).symm.toRingHom.comp (A.frob s).toRingHom
  let m := A.pair ((A.incl E).comp b)
    ((A.const E).comp (RingOfIntegers.mapRingHom g.toRingHom))
  refine ⟨m,?_,?_⟩
  · intro τ x
    have h : (A.ev t τ).comp m = A.ev s (τ.comp g.toRingHom) := by
      apply A.pair_ext
      · intro a
        simp [m,b,Fontaine.atShift_apply]
      · intro a
        simp [m,RingOfIntegers.mapRingHom_apply]
    exact RingHom.congr_fun h x
  · have h : b (A.ξ s) = A.ξ t := by
      apply (A.frob t).injective
      simp [b]
    change m (A.incl E (A.ξ s)) = A.incl E (A.ξ t)
    simp only [m,Fontaine.pair_incl,RingHom.comp_apply,h]

/-- A common choice of coefficient prisms.  The absolute prism carries
a comparison of any two shifts and Galois-conjugate branches. -/
public theorem common (p : Nat.Primes) (f : F →+* E) :
    ∃ (P : Prism p F) (Q : Prism p E), P.Lifts ∧ Q.Lifts ∧
      Nonempty (Restriction f P Q) ∧ Homogeneous Q := by
  obtain ⟨A⟩ := nonempty_fontaine p
  exact ⟨A.prism F, A.prism E, A.lifts F, A.lifts E, ⟨restrict A f⟩, homogeneous A⟩

private def jets (A : Fontaine p) : Dual (A.prism F) where
  ev2 i := A.dualEv i.1 i.2
  fst_dualEv i x := A.fst_dualEv i.1 i.2 x
  dualEv_xi i := A.dualEv_xi i.1 i.2
  dualEv_const i x := A.dualEv_const i.1 i.2 x
  dualEv_teich i _ hx := A.dualEv_teich i.1 i.2 hx
  dualEv_teich_power s σ x hx := by
    change A.dualEv s σ (A.incl F (A.br 0 x)) =
      tangent (A.prism F) x ^ (p.val^s)
    have hz := A.dualEv_teich 0 σ hx
    rw [Fontaine.teich,A.dualEv_incl,A.frob_teich 0 (A.br_mem ..),pow_zero,pow_one] at hz
    rw [A.dualEv_incl,A.frob_teich s (A.br_mem ..),map_pow]
    exact congrArg (fun z : DualNumber ℂ_[p] => z ^ (p.val^s)) hz
  dualSq i x h := A.dualSq i.1 i.2 x h

/-- The same inclusion intertwines the dual evaluations on all lifts. -/
public theorem commonDual (p : Nat.Primes) (f : F →+* E) :
    ∃ (P : Prism p F) (Q : Prism p E) (m : Restriction f P Q) (U : Dual P) (V : Dual Q),
      P.Lifts ∧ Q.Lifts ∧ Homogeneous Q ∧
      ∀ (s : ℕ) τ x, V.ev2 (s,τ) (m.map x) = U.ev2 (s,τ.comp f) x := by
  obtain ⟨A⟩ := nonempty_fontaine p
  refine ⟨A.prism F, A.prism E, restrict A f, jets A, jets A,
    A.lifts F, A.lifts E, homogeneous A, ?_⟩
  intro s τ x
  let m := A.pair (A.incl E) ((A.const E).comp (RingOfIntegers.mapRingHom f))
  have h : (A.dualEv s τ).comp m = A.dualEv s (τ.comp f) := by
    apply A.pair_ext
    · intro a
      simp [m,Fontaine.dualEv_incl]
    · intro a
      simp [m,Fontaine.dualEv_const,RingOfIntegers.mapRingHom_apply]
      rfl
  exact RingHom.congr_fun h x

end ErdosWoods.Comparison.Orders.Descent
