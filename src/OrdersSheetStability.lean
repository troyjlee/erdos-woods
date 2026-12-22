import OrdersSheet

/-!
# From a strict flag condition to short rows for each independent sheet
-/

set_option autoImplicit false
set_option maxHeartbeats 320000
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
open Jets
variable {t₀ : ℚ} (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ))
namespace Sheet
variable (Y : Sheet K ι)
variable (S : Finset (FinPlace K))

def margin (Y : Sheet K ι) (S : Finset (FinPlace K)) (x : Row K) :=
  ∑ v ∈ S, v.place.weight *
    (if aligned x (fun j => (Y.basis v 0 j : K)) then -Y.shift v else Y.shift v)

def Useful (Y : Sheet K ι) (S : Finset (FinPlace K)) : Prop :=
  0 < Y.mass Y.main ∧ ∃ d > Y.mass Y.main / 4, ∀ x : Row K, x ≠ 0 → d ≤ Y.margin S x

def Plain (Y : Sheet K ι) (S : Finset (FinPlace K)) : Prop :=
  ∀ v ∈ S, Y.basis v = 1 ∧ Y.shift v = 0

omit [Fintype ι] in
theorem signed (x : Row K) (v : FinPlace K) :
    (Y.anchor σ v).signed x =
    if aligned (fun j => σ⁻¹ (x j)) (fun j => (Y.basis v 0 j : K)) then -Y.shift v else Y.shift v := by
  apply if_congr _ rfl rfl
  conv_rhs => rw [aligned, ← σ.injective.eq_iff, map_mul, map_mul,
      ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
      AlgEquiv.one_apply]
  rw [Anchor.cross, sub_eq_zero]
  change σ (Y.basis v 0 0) * x 1 = σ (Y.basis v 0 1) * x 0 ↔ _
  rw [mul_comm (x 0),mul_comm (x 1),eq_comm]

theorem satisfies {d : ℝ} (h : ∀ x : Row K, x ≠ 0 → d ≤ Y.margin S x) :
    (Y.program r₀ σ S).Matches d := by
  intro x hx
  have h' : (fun j => σ⁻¹ (x j)) ≠ (0 : Row K) := by
    intro hx'
    apply hx
    ext i
    exact (map_eq_zero_iff σ⁻¹ σ⁻¹.injective).mp (congrFun hx' i)
  change d ≤ ∑ v ∈ S, v.place.weight * (Y.anchor σ v).signed x
  simp_rw [signed]
  exact h _ h'

theorem schedule [IsGalois ℚ K] {n : ℕ} (hn : 0 < n) (hy : Y.Useful S) :
    Schedule S (Y.flag n) (Y.poles r₀ n) σ (Y.gain n) := by
  rw [← Y.gain_eq r₀ σ S]
  refine .mk _ _ rfl (Y.compatible r₀ σ S n) (Or.inr ⟨hn,?_⟩)
  change 0 < (Y.ledger r₀ σ).target (fun i => Y.main i.1) ∧
    ∃ ρ > (Y.ledger r₀ σ).target (fun i => Y.main i.1) / 2, _
  rw [target]
  obtain ⟨hm,d,hd,h⟩ := hy
  exact ⟨by linarith only [hm],d,by linarith only [hd],Y.satisfies r₀ σ S h⟩

theorem zero_basis (hy : Y.Plain S) (D : Band) :
    (Y.program r₀ σ S).HasBasis 0 D := by
  have hbound : ∀ i j : Fin 2, ∀ v : Place K, v.abv (Pi.basisFun K (Fin 2) i j) ≤ 1 := by
    intro i j v
    by_cases h : j = i <;> simp [Pi.basisFun_apply,h]
  refine ⟨Pi.basisFun K _, fun i => ⟨Module.Basis.ne_zero _ _,?_,?_,?_⟩⟩
  · intro w j
    by_cases h : j = i <;> simp [Pi.basisFun_apply,h]
  · intro v hv
    obtain ⟨he,hz⟩ := hy v hv
    refine ⟨Pi.basisFun K (Fin 2) i,?_,?_⟩
    · intro j
      change v.abv _ ≤ exp (((Y.anchor σ v).room D).w j)
      have hz' : ((Y.anchor σ v).room D).w j = 0 := by
        fin_cases j <;> simp [Anchor.room,anchor,hz]
      rw [hz',exp_zero]
      exact hbound i j v.place
    · change _ = ∑ j, (Pi.basisFun K (Fin 2) i) j • (Y.anchor σ v).basis j
      ext j
      simp [anchor,he,Pi.basisFun_apply,Matrix.one_apply,Finset.sum_apply,apply_ite]
  · intro v _
    exact Or.inl (fun j => hbound i j v.place)

theorem scalar [IsGalois ℚ K] (hy : Y.Plain S) :
    Schedule S (Y.flag 0) (Y.poles r₀ 0) σ (Y.gain 0) := by
  rw [← Y.gain_eq r₀ σ S]
  exact .mk _ _ rfl (Y.compatible r₀ σ S 0) (Or.inl ⟨rfl,Y.zero_basis r₀ σ S hy⟩)

end Sheet
#print axioms Sheet.schedule
#print axioms Sheet.scalar
end ErdosWoods.Comparison.Orders.Discount
