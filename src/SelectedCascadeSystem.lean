import SelectedCascadeEmpirical
import OAI.NumberTheory.Beal.Gauss.ConstantTensors
import OAI.NumberTheory.Beal.Gauss.Zoom

/-!
# A common arena for the customary and deformed comparisons

The proof of ordinary validity specializes the argument in OpenAI's
`Gauss.Existence`, retaining the original `Core` witness for the
additional joint comparison.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter Topology

variable {K A ν X J : Type} [Field K] [NumberField K] [Field A] [Fintype X] [Nonempty X]
  {i : K →+* A} {S : Gauss.System i} {T : Trial A ν X} {n : ℕ}
variable [Costs]

theorem ordinary [Finite ν] [Fintype J] [Nonempty J] {sign : J → ν → Bool}
    {d : Params K ν} {M : (K →+* ℂ) → ℝ} (hc : Core S)
    (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena)
      (S.coldPrice T d.w) := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  apply pf_eps (fun ε σ => (1+ε)*M σ+T.dim)
  · intro σ
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε he
  refine pf_limit atTop (fun _ σ => (1+ε)*M σ+T.dim) (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hc.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε) ?_
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε he] with r hr
  obtain ⟨n,U,hn,hU,hl,ht⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r U).idx
  have hw := hc.pf_sign (T.batchTape R r U).lay (T.batchTape_ne R r hU)
    (T.batchTape_int R r U) (d:=d) (h.batch R r he ht)
  refine hw.transfer hc (Nat.cast_pos.mpr hn) (hc.bounded_poly _) (hc.bounded_stage T R r)
    (fun p _ w => ?_)
  simp only [System.polyProf,← T.batchTape_ord,Trial.stage]
  exact (sub_le_sub (Costs.ord_batch_le _ _ _ hU) hl).trans_eq (by ring)

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

omit [Costs] in
theorem ordinary_bound (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  obtain ⟨R,hR⟩ := torus_family i (fun p : X × T.gears.idx =>
    fun _ : Unit => T.gears.coeff p.1 p.2)
  refine ⟨R,fun τ z hz => ⟨fun _ _ => R,?_,by simp⟩⟩
  intro _ x k
  rw [← norm_prod,← map_prod]
  have h := hR (x,k) τ z hz
  simpa [anorm, Trial.gears, Fam.tpi, Fam.atom] using h

theorem global_bound [Finite ν] (hs : Core S) (v : FinPlace K) (T : Trial A ν X) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := ordinary_bound i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold Gauss.System.loss
  simpa [PolynomialFormula, d, Gauss.System.coldPrice] using ordinary hs hc

theorem valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact global_bound hs v T
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact ordinary (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

theorem arena [IsAlgClosed A] (i : K →+* A) :
    ∃ S : Gauss.System i, Core S ∧ S.Valid := by
  obtain ⟨S,h⟩ := exists_core i
  exact ⟨S, h, valid h⟩

#print axioms arena
end ErdosWoods.Comparison.Orders.Cascade
