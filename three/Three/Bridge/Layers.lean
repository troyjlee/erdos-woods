import P.M78287

/-!
# One eliminated variable with separate row ideals

The norm construction follows Project 11, P.M78287 (w657301). In the
one-variable case a row of index j can be put into a smaller ideal than
the later rows. We retain the whole product of the increasing ideals
rather than replacing all of them by a power of the largest ideal.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
open MvPolynomial Finsupp
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open w439130.w846084
open private w356453 w294565 w447375 w487368 w632283 w562559 w979003
  w979003.v078602 w979003.v566596 w979003.v227210 w588639 w366085 from P.M78287

theorem layers (hU : w784897) (hW : w708594) (hD : w212733) (hM : w223609)
    (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K]
    (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : ℕ → Ideal (MvPolynomial σ K))
    (hF : w444436 w f τ U a γ g) (t : φ) (uniq : ∀ v, v = t) (hδ : δ ≤ a t)
    (mono : Monotone J) (jet : ∀ Q ∈ U, ∀ β, β t < δ → (τ Q).coeff β ∈ J (β t)) :
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧
      R ∈ ∏ j ∈ Finset.range δ, J j ∧ w548576 w R (γ * ∏ v, a v) := by
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, w214873, w344011⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + w356441 τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((w356441 τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.w384247 Q hQ) β m (w366085 hm)
  have w317217 : w755146 (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have w713276 : (w356441 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((w356441 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact w713276 (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have w089497 : ∀ v, w635421 w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : w356453 a G := hU φ _ (w ∘ f) a g G w317217
  let g₀ := w356441 τ f₀
  have w168374 : ∀ i : (v : φ) → Fin (a v), w635421 w (w ∘ f) (g₀ * monomial (w294565 a i) 1)
      (γ + weight (w ∘ f) (w294565 a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - w294565 a i) + weight (w ∘ f) (w294565 a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R w832503 w465604 w675626 using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (w294565 a i) 1) w317217 w089497 (w168374 i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (w487368 a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (w294565 a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, w632283, ← map_mul, w562559 a G hG (w832503 i) (w465604 i)]
  have w557112 : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (w294565 a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (w487368 a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, w624850⟩ := Ideal.mem_span_insert.mp w344011
  have w462571 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (w487368 a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _]
    change Ideal.Quotient.mk (Ideal.span (Set.range G)) (C M) = _
    have eq : Ideal.Quotient.mk (Ideal.span (Set.range G)) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [w624850, map_add, map_mul,eq,add_zero]
  have w251654 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, w462571, Polynomial.leadingCoeff_mul]
  have w713276 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have w221876 : N.leadingCoeff ≠ 0 := fun h0 => w713276 (by rw [w251654, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ w713276 (Subalgebra.pow_mem _ w214873 _) (Dvd.intro_left _ w251654.symm)
  let J' : ℕ → Ideal (Polynomial (MvPolynomial σ K)) := fun j => (J j).map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, β t < δ → F.coeff β ∈ J' (β t)}
      add_mem' := fun hF hG β hβ => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact (J' _).add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine Ideal.sum_mem _ fun x hx => ?_
        have le : x.2 t ≤ β t := by
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact Ideal.mul_mem_left _ _ (Ideal.map_mono (mono le) (hF _ (le.trans_lt hβ))) }
  have lifted : ∀ Q ∈ U, w356441 τ Q ∈ I := fun Q hQ β hβ => by
    rw [w588639]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (jet Q hQ β hβ))
  have each : ∀ v, G v ∈ I := fun v β hβ => by
    have ne : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [uniq v,single_eq_same] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [ne, ite_false, zero_add]
    exact lifted _ (hh v) β hβ
  have contained : Ideal.span (Set.range G) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact each v)
  have entry : ∀ i' i, (i' t : ℕ) < δ → (R i).coeff (w294565 a i') ∈ J' (i' t) := by
    intro i' i hi'
    have h₁ : g₀ * monomial (w294565 a i) 1 ∈ I := I.mul_mem_right _ (lifted f₀ hf₀)
    have small : w294565 a i' t < δ := by rwa [w447375]
    have main := h₁ (w294565 a i') small
    have rem := contained (w465604 i) (w294565 a i') small
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at rem
    rw [← w447375 a i' t]
    simpa only [sub_sub_cancel] using (J' _).sub_mem main rem
  have product : N ∈ ∏ j ∈ Finset.range δ, J' j := by
    rw [w557112]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    let row := fun i => ((π i) t).val
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => row i < δ]
    refine Ideal.mul_mem_right _ _ ?_
    have eq : ∏ i ∈ Finset.univ.filter (fun i => row i < δ), J' (row i) =
        ∏ j ∈ Finset.range δ, J' j := by
      refine Finset.prod_bij (fun i _ => row i)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) ?_ ?_ (fun _ _ => rfl)
      · intro i _ k _ e
        apply π.injective
        funext v
        rw [uniq v]
        exact Fin.ext e
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        let i : (v : φ) → Fin (a v) := fun v => ⟨j, by
          rw [uniq v]
          exact hj'.trans_le hδ⟩
        have val : row (π.symm i) = j := by unfold row; rw [π.apply_symm_apply]
        exact ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, val.symm ▸ hj'⟩, val⟩
    rw [← eq]
    exact Ideal.prod_mem_prod fun i hi => entry _ _ (Finset.mem_filter.mp hi).2
  have base : N.leadingCoeff ∈ ∏ j ∈ Finset.range δ, J j := by
    have : N ∈ Ideal.mapHom (Polynomial.C : MvPolynomial σ K →+* _)
        (∏ j ∈ Finset.range δ, J j) := by rw [map_prod]; exact product
    exact Ideal.mem_map_C_iff.mp this _
  have w226332 : w979003 w (∑ i, weight (w ∘ f) (w294565 a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (w294565 a i)) N := by
    rw [w557112]
    refine w979003.v078602 _ fun π _ => w979003.v566596 _ ?_
    have := w979003.v227210 Finset.univ (c := fun i => weight (w ∘ f) (w294565 a (π i)))
      (y := fun i => γ + weight (w ∘ f) (w294565 a i)) fun i _ => fun j m hm => w675626 i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (w294565 a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, w221876, hRS, base, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (w226332 N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end ErdosWoods.Three.Bridge.Side
