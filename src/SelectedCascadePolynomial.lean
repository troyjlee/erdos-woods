import SelectedCascadeEstimate

/-!
# Product formula for different auxiliary polynomials at infinity
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Fintype X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}
open Topology
namespace Shift
variable [Finite ν] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    {P : X → MvPolynomial ν A} {Q : InfinitePlace K → X → MvPolynomial (Option ν) A}
    {d : Shift K ν} {M : (K →+* ℂ) → ℝ}

theorem cuts (hS : Core S) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (hQ : ∀ v, atOne A ν ∘ Q v = P) (ha : d.Torus i Q M)
    (L : Layout Plane X) (V : Finset (FinPlace K)) {ε : ℝ} (he : 0 < ε) :
    Cuts S L V d.t
      (fun _ u => S.polyProf L P S.cold d.w - S.polyProf L P (S.lab u) d.w - 2*ε)
      (d.rate S L P Q M ε) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨D,hD,hd⟩ := clear_all Q
  obtain ⟨R,hR⟩ := torus_family i Q
  refine ⟨D,hD,ε,he,R+ε,?_⟩
  have hu : ∀ᶠ n in atTop, ∀ v, Small (Flat.width s) ε n (powers (Q v) n) :=
    eventually_all.mpr fun v => small (Q v) _ he
  filter_upwards [hu,small P (Flat.width s) he,eventually_gt_atTop 0] with n hu hp hn
  obtain ⟨m,hm,hl⟩ := extremal hS hP hs hL hp hn d.w
  let C := S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m)
  have hw := S.cold.price.width_nonneg _ hs
  let F : Cut S (L.pow n) n D (n*ε) C := {
    main := coeff (tpow P n) m
    low := fun v => discarded S L n m (C - 2*n*ε) (Q v)
    integral := int_coeff_pow hi n m
    clear := fun v => discarded_clear (hd v)
    exact_price := amt_coe hm.ne
    gap := fun v => (discarded_bound hs hL (hu v)).trans_eq (by congr 1;ring)
  }
  refine ⟨C,F,fun v _ u => ?_,fun v => discarded_arch hw (hu v) (hR v),
    bound hS hP hs hL hQ hu hm rfl hl hR ha⟩
  change amt S (S.lab u) _ (coeff (tpow P n) m) ≤ _
  rw [amt_coe hm.ne,WithBot.coe_le_coe]
  dsimp [System.polyProf,C]
  linarith only [hl,hm.le (hS.good u) d.w]

theorem polynomial (hS : Core S) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (hQ : ∀ v, atOne A ν ∘ Q v = P) (ha : d.Torus i Q M)
    (L : Layout Plane X) (V : Finset (FinPlace K)) :
    d.Formula S V M (S.polyProf L P) (d.firstCost S L Q)
      (poly S.arena S.cold L P d.w) := by
  let f := S.polyProf L P
  let g := d.firstCost S L Q
  let c := f S.cold d.w
  have near (ε : ℝ) (he : 0 < ε) :
      (∑ v ∈ V, v.place.weight *
        (S.mean v d.t (fun u => c - f (S.lab u) d.w) - 2*ε)) ≤
      𝔼 σ, d.t * d.rate S L P Q M ε σ := by
    have h := (cuts hS hP hi hQ ha L V he).compare hS d.ht (fun v _ =>
      ((Mean.Bdd.const _).sub (hS.bounded_poly L v d.t d.w)).sub (.const _))
    rw [mul_expect] at h
    simpa only [map_sub,Mean.sub,Mean.const] using h
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto_of_tendsto _ _ ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), _ from eventually_nhdsWithin_of_forall near))
  · refine tendsto_finsetSum _ fun v hv => ?_
    simpa using! (tendsto_const_nhds (x:=S.mean v d.t (fun u => c - f (S.lab u) d.w)) |>.sub
      (hε.const_mul 2)).const_mul v.place.weight
  simp only [Finset.expect]
  refine (tendsto_finsetSum _ fun σ _ => ?_).const_smul _
  have h := ((tendsto_const_nhds (x:=M σ)).add
    (((hε.const_mul (4+2*d.q)).const_add (d.gain S f g c σ)).div_const d.t)
      |>.add hε).const_mul d.t
  simpa only [rate,add_zero,mul_zero,mul_add,mul_div_cancel₀ _ d.ht.ne'] using! h

#print axioms polynomial
end Shift
end ErdosWoods.Comparison.Orders.Cascade
