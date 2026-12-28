import Three.Threshold.Comparison

/-!
# A conditional reduction to the comparison and interpolation inputs

The comparison and the upper test for the grid are independent
hypotheses. The lower test is discharged by the auxiliary polynomial.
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

open Grouped Orders ErdosWoods.Three.Witt
variable {N : ℕ}

theorem outside (K : Type*) [Field K] [CharP K p]
    (hn : 2 ≤ N) (avoid : ¬p ∣ cubic N) : (Cubic.form K).eval (N:K) ≠ 0 := by
  have nz := (CharP.cast_eq_zero_iff K p (cubic N)).not.mpr avoid
  rw [cubic,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_add,
    Nat.cast_one] at nz
  rw [Cubic.form,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X]
  convert nz using 2
  ring

/-- A sufficient list of inputs for a single choice of the five blocks.
The scale and prime here are weaker than in Section 5. -/
theorem exclude {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    [IsDomain R] [CharP R p] {f : K →+* R} {z : Chart p R} {W : Order R}
    (a : Data N) (hn : 2 ≤ N) (big : 1152921504606846976 ≤ L) (hp : 1152921504606846976 ≤ p)
    (avoid : ¬p ∣ cubic N)
    (plain : z.Costs E.deg) (weighted : z.Weighted τ)
    (zero : ∀ u, E.deg.le 0 (f u)) (other : ∀ u, τ.le 0 (f u))
    (dom : Dominated E.deg τ)
    (orders : z.Local (weight a.row) E)
    (nz : φ (lo z.s) ≠ 0) (ratio : φ (lo z.y) = φ (lo z.s)^43 * (N:F))
    (grid : UpperTest p L (11*e) E.deg E.grid φ)
    (origin : ∀ A, E.origin.ge 1 A → φ A = 0)
    (target : ∀ A, W.ge 1 A → φ A = 0)
    (cmp : Comparison p L (density a) E τ W φ) : False := by
  obtain ⟨s,m,b⟩ := valid a.row
  have pos : ∀ i, 1 ≤ weight a.row i := by
    intro i
    exact s.ge.trans (m.monotone (Fin.zero_le i))
  have val : φ (lo z.y) = φ (lo z.s)^43 * (φ.comp f) (N:K) := by
    rw [map_natCast];exact ratio
  obtain ⟨A,w⟩ := Chart.witness hp pos b plain orders weighted zero other nz val
    (outside K hn avoid)
  obtain ⟨lo,hi⟩ := density_range a hn
  exact incompatible cmp lo hi big (lower w big (by omega) dom) grid origin target

theorem cutoff_large : 100000 ≤ cutoff := calc
  _ ≤ (2:ℝ)^17 := by norm_num
  _ ≤ (2:ℝ)^31403743 := pow_le_pow_right₀ (by norm_num) (by decide : 17 ≤ 31403743)

/-- At a height H with H ≥ 100000 it suffices to exclude the graph data.
This implication does not assume that an arithmetic comparison exists. -/
theorem estimate_of_exclusion (h : 100000 ≤ L)
    (out : ∀ N : ℕ, 2 ≤ N → L ≤ log N → Data N → False) : Estimate L := by
  intro N hn high
  by_contra! small
  obtain ⟨a⟩ := select hn (h.trans high) small
  exact out N hn high a

#print axioms exclude
#print axioms estimate_of_exclusion
end ErdosWoods.Three.Threshold
