import Three.Threshold.Numbers
import Three.Simultaneous.Witness

/-!
# The lower test in the single-rule comparison

The degree cutoff applies to each of the three summands. The weighted
bound applies to the original product of polynomials.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Three.Threshold
open Real
variable {L r d : ℝ} {p j n : ℕ}

open Simultaneous
variable {R F : Type*} [CommRing R] [Field F]
variable {E : Tests R} {τ : Size R} {φ : R →+* F}

def Below (D : Size R) (r : ℝ) (A : R) : Prop := ∃ n, D.le n A ∧ (n:ℝ) < r

def Above (O : Order R) (r : ℝ) (A : R) : Prop := ∃ n, O.ge n A ∧ r < (n:ℝ)

def Dominated (D τ : Size R) : Prop :=
  ∀ {n A}, D.le n A → τ.le (n*38500000) A

def Admitted (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (U : R) : Prop :=
  Below E.deg (L*p) U ∧ Below τ (gamma*L*p*38500000) U ∧
    ∃ A B C : R, U = A+B+C ∧
      Below E.deg (L*p) A ∧ Below E.deg (L*p) B ∧ Below E.deg (L*p) C ∧
      Above E.grid ((16*e)*L*p) A ∧ Above E.origin ((0*e)*L*p) B ∧
      Above E.flag ((price+5*e)*L*p) C

def LowerTest (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (φ : R →+* F) : Prop :=
  ∃ A : R, φ A ≠ 0 ∧ ∀ G : R, Below E.deg ((3*e)*L*p) G → Admitted p L E τ (A*G)

theorem lower {A : R} (w : Witness p E τ φ A) (big : 1152921504606846976 ≤ L) (pp : 0 < p)
    (dom : Dominated E.deg τ) : LowerTest p L E τ φ := by
  refine ⟨A^power L, by rw [map_pow]; exact pow_ne_zero _ w.alive,?_⟩
  rintro G ⟨n,bound,tiny⟩
  have lim := ordinary big pp tiny
  have terms := (w.terms.pow (power L)).mul (Pieces.small (E:=E) bound)
  rw [Nat.add_zero] at terms
  have cost := τ.mul (τ.pow w.weighted (power L)) (dom bound)
  obtain ⟨U,V,W,eq,u,v,z,gu,ov,fw⟩ := terms.separate (order_room big pp)
  exact ⟨⟨_,terms.cost,lim⟩,⟨_,cost,weighted big tiny⟩,U,V,W,eq,⟨_,u,lim⟩,
    ⟨_,v,lim⟩,⟨_,z,lim⟩,⟨_,gu,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,ov,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,fw,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩⟩

#print axioms lower
end ErdosWoods.Three.Threshold
