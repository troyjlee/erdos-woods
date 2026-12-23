import Three.Orders.Drop
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Specializing a polynomial module at a regular point

At weighted degree h take the linear space of polynomials in Y
obtained on setting X equal to x. The dimension can only increase
b+1 times as long as the Y degree is at most b.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Module

abbrev Rows (K : Type*) [Field K] := Submodule K[X] K[X][Y]

variable {x : K} {M : Rows K}

theorem scale_mem (a : K[X]) (h : P ∈ M) : C a * P ∈ M := by
  rw [C_mul']
  exact M.smul_mem a h

def atX (x : K) : K[X][Y] →+* K[X] := mapRingHom (evalRingHom x)

@[simp] theorem atX_C (x : K) (c : K[X]) : atX x (C c) = C (c.eval x) :=
  Polynomial.map_C (evalRingHom x)

theorem atX_coeff (x : K) (P : K[X][Y]) (i : ℕ) :
    (atX x P).coeff i = (P.coeff i).eval x :=
  coeff_map (evalRingHom x) i

theorem atX_zero (x : K) {P : K[X][Y]} (e : atX x P = 0) :
    ∃ Q : K[X][Y], P = C (X-C x)*Q := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  change (P.coeff i).eval x = 0
  rw [← atX_coeff,e,coeff_zero]

def layer (M : Rows K) (x : K) (p h : ℕ) : Submodule K K[X] where
  carrier := {g | ∃ P ∈ M, Bound p h P ∧ atX x P = g}
  zero_mem' := ⟨0,M.zero_mem,Bound.zero _ _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P,hP,bP,rfl⟩ ⟨Q,hQ,bQ,rfl⟩
    exact ⟨_,M.add_mem hP hQ,bP.add bQ,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨P,hP,bP,rfl⟩
    refine ⟨_,scale_mem (C a) hP,bP.scalar _,?_⟩
    rw [map_mul,atX_C,eval_C,C_mul']

theorem layer_mono {k : ℕ} (le : h ≤ k) : layer M x p h ≤ layer M x p k := by
  rintro _ ⟨P,hP,bP,rfl⟩
  exact ⟨P,hP,bP.mono le,rfl⟩

theorem layer_le (fit : h < p*(b+1)) : layer M x p h ≤ degreeLT K (b+1) := by
  rintro _ ⟨P,hP,bP,rfl⟩
  rw [mem_degreeLT]
  have small : P.natDegree < b+1 := by
    by_cases e : P = 0
    · simp [e]
    by_contra! h
    have := Nat.mul_le_mul_left p h
    have := bP.total e
    omega
  have a : (atX x P).natDegree ≤ P.natDegree := natDegree_map_le
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (a.trans_lt small))

/-- A two-degree interval with the same specialization space. -/
theorem plateau (M : Rows K) (x : K) (fit : h+2*(b+2) < p*(b+1)) :
    ∃ k, h ≤ k ∧ k ≤ h+2*(b+1) ∧ layer M x p (k+2) ≤ layer M x p k := by
  have : FiniteDimensional K (degreeLT K (b+1)) :=
    Module.Finite.of_injective (degreeLTEquiv K (b+1)).toLinearMap (degreeLTEquiv K _).injective
  have d : finrank K (degreeLT K (b+1)) = b+1 := by
    rw [(degreeLTEquiv K (b+1)).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]
  by_contra! fail
  have inc (i : ℕ) (hi : i ≤ b+2) : i ≤ finrank K (layer M x p (h+2*i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [show h+2*(i+1) = h+2*i+2 by omega]
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt (ih (by omega))
      have : FiniteDimensional K (layer M x p (h+2*i+2)) :=
        Submodule.finiteDimensional_of_le (layer_le (b:=b) (by omega))
      by_contra! less
      have eq := Submodule.eq_of_le_of_finrank_le (layer_mono (Nat.le_add_right _ _)) less
      exact fail (h+2*i) (by omega) (by omega) eq.ge
  have last := (inc (b+2) le_rfl).trans (Submodule.finrank_mono (layer_le fit))
  omega

#print axioms plateau
end ErdosWoods.Three.Orders
