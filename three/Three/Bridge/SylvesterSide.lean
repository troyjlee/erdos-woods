import Three.Bridge.SylvesterPair
import Three.Bridge.Side

/-! # Projection along the second Witt coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open w439130.w846084 w357961.w560388.w846893
open MvPolynomial Finsupp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev PlaneRing (K : Type) [Field K] := MvPolynomial Var K

abbrev Projection (K : Type) [Field K] :=
  PlaneRing K →ₐ[K] MvPolynomial Top (PlaneRing K)

def line (τ : Projection K) : PlaneRing K →+* Polynomial (PlaneRing K) :=
  (uniqueAlgEquiv (PlaneRing K) Top).toRingEquiv.toRingHom.comp τ.toRingHom

theorem line_coeff (τ : Projection K) (h : PlaneRing K) (n : ℕ) :
    (line τ h).coeff n = (τ h).coeff (single top n) :=
  coeff_uniqueAlgEquiv _ _ _

theorem line_const (τ : Projection K) (c : K) :
    line τ (C c) = Polynomial.C (C c) := by
  change uniqueAlgEquiv _ _ (τ (algebraMap K _ c)) = _
  rw [τ.commutes]
  exact (uniqueAlgEquiv (PlaneRing K) Top).commutes (C c)

theorem line_zero (τ : Projection K)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h) (h : PlaneRing K) :
    (line τ h).coeff 0 = h := by
  rw [line_coeff,jet,Finsupp.single_zero,Finsupp.mapDomain_zero,w379477]
  rfl

omit [Fact p.Prime] in
theorem line_base {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    (j : Var) (hj : j ∈ low) : line τ (X j) = Polynomial.C (X j) := by
  have out : j ∉ Set.range inc := by rintro ⟨v,rfl⟩; exact v.property hj
  change uniqueAlgEquiv _ _ (τ (X j)) = _
  rw [ht.base _ out]
  exact (uniqueAlgEquiv (PlaneRing K) Top).commutes _

omit [Fact p.Prime] in
theorem line_fixed {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    {h : PlaneRing K} (hh : h ∈ supported K low) : line τ h = Polynomial.C h := by
  refine Algebra.adjoin_induction (s := X '' low) ?_ (line_const τ) ?_ ?_ hh
  · rintro _ ⟨j,hj,rfl⟩
    exact line_base ht j hj
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,map_add]
  · intro x y _ _ hx hy
    rw [map_mul,hx,hy,map_mul]

theorem line_top {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h) :
    line τ (X vertical) = Polynomial.X + Polynomial.C (X vertical) := by
  ext n
  cases n with
  | zero => rw [line_zero τ jet,Polynomial.coeff_add,Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero,zero_add]
  | succ n =>
    rw [Polynomial.coeff_add, Polynomial.coeff_C_succ,add_zero,line_coeff]
    have notin : single top (n+1) ∉ (τ (X (inc top)) - X top).support := by
      intro h
      have h' := ht.lead top _ h
      rw [weight_single,smul_eq_mul,Function.comp_apply,add_mul,one_mul] at h'
      omega
    have eq := MvPolynomial.notMem_support_iff.mp notin
    rw [out, AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at eq
    rw [eq, MvPolynomial.coeff_X, Polynomial.coeff_X]
    simp

def reset (K : Type) [Field K] : PlaneRing K →ₐ[K] PlaneRing K :=
  bind₁ fun i => if i = vertical then 0 else X i

theorem reset_mem (f : PlaneRing K) : reset K f ∈ supported K low := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [reset,bind₁_C_right]
    exact (supported K low).algebraMap_mem c
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,reset,bind₁_X_right]
    refine mul_mem ha ?_
    split
    · exact zero_mem _
    · rename_i ne
      exact X_mem_supported.mpr (by by_contra bad; exact ne (top_val ⟨i,bad⟩))

theorem reset_line {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    (f : PlaneRing K) :
    (line τ f).map (reset K).toRingHom = Polynomial.taylor (-X vertical) (line τ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [line_const,Polynomial.map_C,Polynomial.taylor_C]; exact congrArg _ (bind₁_C_right _ _)
  | add a b ha hb => rw [map_add,Polynomial.map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,Polynomial.map_mul,Polynomial.taylor_mul,ha]
    by_cases hi : i = vertical
    · subst i
      rw [line_top ht jet,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_add,
        Polynomial.taylor_X,Polynomial.taylor_C]
      simp [reset]
    · rw [line_base ht i (by by_contra bad; exact hi (top_val ⟨i,bad⟩)),
        Polynomial.map_C,Polynomial.taylor_C]
      simp [reset,hi]

theorem line_supported {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    (f g : PlaneRing K) {n : ℕ} (hf : (line τ f).natDegree = n)
    (hg : (line τ g).natDegree ≤ n) :
    Polynomial.resultant (line τ f) (line τ g) n n ∈ supported K low := by
  have h := reset_mem (Polynomial.resultant (line τ f) (line τ g) n n)
  change (reset K).toRingHom _ ∈ _ at h
  rwa [← Polynomial.resultant_map_map,reset_line ht jet,reset_line ht jet,
    Resultant.translate _ _ _ hf hg] at h

theorem constant_low {τ : Projection K} (ht : w473735 (fibreWeight p 0) inc τ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    (f : PlaneRing K) (hf : (line τ f).natDegree = 0) :
    f ∈ supported K low := by
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hf
  rw [line_zero τ jet] at hc
  have eq := reset_line ht jet f
  rw [hc,Polynomial.taylor_C,Polynomial.map_C] at eq
  exact (show reset K f = f from Polynomial.C_injective eq) ▸ reset_mem f

end ErdosWoods.Three.Bridge.Side
