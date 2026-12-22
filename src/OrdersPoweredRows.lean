import OrdersDemand
import OrdersSyndetic

/-!
# Simultaneous admissibility of the symmetric basis

The same denominator multiplier is used for all monomials. The exact
cost of raising the archimedean row to degree n is at most n log 2.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
namespace Program
variable {U : Program K ι} {n : ℕ} {b : ι → ℕ} {σ : Gal(K/ℚ)}
variable {F : FinPlace K → Flag K (Rows n)} {P₀ : Set (Pole K (Rows n))}
variable {M : Pairing K} {x : K} {d : ℝ}

def Permitted (U : Program K ι) (b : ι → ℕ) (n : ℕ)
    (P₀ : Set (Pole K (Rows n))) (σ : Gal(K/ℚ)) (D : Band) :=
  ∀ (v : FinPlace K) j, v.resPrime ∈ U.ledger.primes D j →
    v ∉ U.S ∧ v.abv (U.G j v).det = 1 ∧ U.Allowed b n P₀ σ v

theorem Compatible.permitted (h : U.Compatible b n F P₀ σ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → U.Permitted b n P₀ σ D := by
  obtain ⟨B,hB⟩ := U.ledger.regular
    (U.S.finite_toSet.eventually_cofinite_notMem.and (U.unit.and h.allowed))
  refine ⟨B,fun D hd v j hj => ?_⟩
  obtain ⟨away,ok,all⟩ := hB D hd v j hj
  exact ⟨away,ok j,all⟩

theorem Permitted.outer (h : U.Permitted b n P₀ σ D)
    (hm : ∀ i, U.Ready d D (M i)) (hv : v ∉ U.S)
    (i : Rows n) {f : Form K (Rows n)}
    (hf : f.value = (U.ledger.scalar b K D • rho n M) i) :
    Expansion P₀ v σ D f := by
  by_cases ho : ∀ j, v.resPrime ∉ U.ledger.primes D j
  · refine clear (fun i => ?_) ?_ i hf
    · rcases (hm i).away v hv with hi|⟨j,hj,_⟩
      · exact hi
      exact (ho j hj).elim
    rw [Ledger.local_size,U.ledger.off b ho,exp_zero]
  push Not at ho
  obtain ⟨j,hj⟩ := ho
  obtain ⟨-,unit,allowed⟩ := h v j hj
  refine allowed.charge j hj (fun i => ?_) ?_ i hf
  · rcases (hm i).away v hv with hi|⟨k,hk,use⟩
    · exact Power.integral hi (U.integral j v) unit
    · rwa [U.ledger.unique hj hk]
  rw [Ledger.local_size,U.ledger.on b hj]

theorem Compatible.apply (h : U.Compatible b n F P₀ σ)
    (allowed : U.Permitted b n P₀ σ D) (hs : U.HasBasis d D)
    {t : ℝ} (hsize : n*log 2 - U.ledger.total b D + n*(-D.hi*d) ≤ -(D.hi*t)) :
    ShortRows U.S F P₀ t σ D := by
  obtain ⟨B,ok⟩ := hs
  let A := U.ledger.scalar b K D • rho n (Matrix.of B)
  choose Y eq using fun i => Form.present (A i)
  refine ⟨Y,?_,fun i w k => ?_,fun v hv i => ?_,fun v hv i => ?_⟩
  · rw [show Matrix.of (fun k => (Y k).value) = A by ext k l; simp [eq]]
    obtain ⟨Y,hY⟩ := Power.span B (U.ledger.scalar_ne b D) n
    refine ⟨Y,hY.trans ?_⟩
    ext i j
    simp [Matrix.one_apply]
  · rw [eq]
    unfold A
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,Ledger.size]
    refine (mul_le_mul_of_nonneg_left
      (Power.arch (M:=Matrix.of B) w (fun i => (ok i).small w) i k) (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith
  · refine h.flagged (M:=Matrix.of B) hv (fun i => (ok i).anchor v hv) ?_ i (eq i)
    rw [Ledger.local_size,U.ledger.off b (fun j hj => (allowed v j hj).1 hv),exp_zero]
  exact allowed.outer (M:=Matrix.of B) ok hv i (eq i)

end Program
#print axioms Program.Compatible.apply
end ErdosWoods.Comparison.Orders.Discount
