import RelativeScalar
import LocalPacket
import SelectedHistory
import SelectedCongruence

/-!
# The two actual row matrices in the descent

The relative matrix lifts the values of the entries at the chosen
place, with vanishing first coefficient. The absolute matrix uses
integral constants, pulled back by the inverse automorphism on each
slot. After extension, they agree modulo the square of every slot
parameter. Both orders needed in the comparison are covered by this
one congruence, also after the common change to flag coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Matrix OAI.NumberTheory.Beal.Jets Descent
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {f : F →+* E} {P : Prism p F} {Q : Prism p E}

def scaled (C : Pairing (𝓞 E)) : Pairing (𝓞 E) := (discr E:𝓞 E) • C

def constants (C : Pairing (𝓞 E)) (g : Gal(E/ℚ)) : Pairing (𝓞 E) :=
  (RingOfIntegers.mapRingHom g.symm.toRingHom).mapMatrix (scaled C)

variable (ι : E →+* ℂ_[p]) (C : Slot p F → Pairing (𝓞 E))

def relativeMatrix (P : Prism p F) (i : Slot p F) : Pairing P.R :=
  Matrix.of fun a b => liftScalar P i.1 (ι (scaled (C i) a b:E))

variable [IsGalois ℚ E]
def absoluteMatrix (f : F →+* E) (Q : Prism p E) (j : Slot p E) : Pairing Q.R :=
  Q.of.mapMatrix (constants (C (restrictSlot f j)) ((embeddings ι).symm j.2))

theorem constant_value (j : Slot p E) (M : Pairing (𝓞 E)) (a b : Fin 2) :
    j.2 (constants M ((embeddings ι).symm j.2) a b:E) = ι (scaled M a b:E) := by
  obtain ⟨s,τ⟩ := j
  obtain ⟨g,rfl⟩ := (embeddings ι).surjective τ
  dsimp only
  rw [Equiv.symm_apply_apply]
  change ι (g (g.symm (scaled M a b:E))) = _
  rw [g.apply_symm_apply]

variable (m : Restriction f P Q) (U : Dual P) (V : Dual Q)
omit [IsGalois ℚ E] in
include m V in
theorem relative_value (i : Slot p F) (a b : Fin 2) :
    U.ev2 i (relativeMatrix ι C P i a b) = ⟨ι (scaled (C i) a b:E),0⟩ := by
  apply eval_lift U i (Fontaine.branch_norm ι _)
  rw [m.deriv]
  have eq : (scaled (C i) a b:E) = (discr E:E) * (C i a b:E) := by
    change (algebraMap (𝓞 E) E) ((discr E:𝓞 E) * C i a b) = _
    rw [map_mul,map_intCast]
  rw [eq,map_mul,map_intCast]
  exact cleared_derivative V (i.1,ι) _

omit [NumberField F] in
theorem absolute_value (j : Slot p E) (a b : Fin 2) :
    V.ev2 j (absoluteMatrix ι C f Q j a b) =
      ⟨ι (scaled (C (restrictSlot f j)) a b:E),0⟩ := by
  change V.ev2 j (Q.of (constants (C (restrictSlot f j)) ((embeddings ι).symm j.2) a b)) = _
  rw [V.dualEv_const,constant_value]

variable (compat : ∀ s τ x, V.ev2 (s,τ) (m.map x) = U.ev2 (s,τ.comp f) x)
include compat

theorem congruent (j : Slot p E) (a b : Fin 2) :
    Q.eta j ^ 2 ∣ absoluteMatrix ι C f Q j a b -
      liftRows m (relativeMatrix ι C P) j a b := by
  apply V.dualSq
  rw [map_sub]
  apply sub_eq_zero.mpr
  rw [absolute_value]
  change _ = V.ev2 (j.1,j.2) (m.map (relativeMatrix ι C P (restrictSlot f j) a b))
  rw [compat]
  exact (relative_value ι C m U V (restrictSlot f j) a b).symm

theorem agreement (L : List (Slot p E)) (h : ∀ j, L.count j ≤ 2) :
    Agree Q (liftRows m (relativeMatrix ι C P)) (absoluteMatrix ι C f Q) L := by
  intro j a b
  exact (pow_dvd_pow _ (h j)).trans (congruent ι C m U V compat j a b)

#print axioms agreement
end ErdosWoods.Comparison.Orders.Relative
