import Three.Bridge.Side
import Three.Bridge.Layers

/-!
# A two-weight elimination determinant

Specialization of the construction of P.M71548 to one variable of
Witt length two. The bound on the ordinary degree is dγ; the added
weight (d−2)p on the second digit contributes at most a further (d−2)γ. The
matrix order needed to eliminate that digit is then only 2(γ+1).
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893
open private w509001 w743196 from P.M71548

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {Q : v129527 K Plane} {d γ δ : ℕ}

private theorem mix (hd : 2 ≤ d) (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ)) (hv : degreeOf vertical Q ≤ γ) :
    w548576 (fibreWeight p (d-2)) Q (2*(d-1)*γ*p) := by
  intro a ha
  have iw := w743196 (p:=p) (m:=1) a
  rw [pow_one] at iw
  have ordinary : w731930 p a 0 ≤ p*(d*γ) := by
    have eq : weight (fun v : Var => p^v.1.2) a = w731930 p a 0 := by
      have eq (v : Var) : v.1.1 = 0 := Subsingleton.elim _ _
      simp [w731930,eq]
    rw [←eq]
    have e := mul_le_mul_of_nonneg_left (w606670.mp hQ a ha) (Nat.cast_nonneg (α:=ℝ) p)
    rw [←iw] at e
    exact_mod_cast e
  rw [fibreWeight_apply]
  exact (Nat.add_le_add ordinary
    (Nat.mul_le_mul_right _ (degreeOf_le_iff.mp hv _ ha))).trans_eq (by
    rw [show 2*(d-1:ℕ) = d+(d-2) by omega]
    ring)

theorem box [Infinite K] (hd : 2 ≤ d) (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ))
    (hv : degreeOf vertical Q ≤ γ) {c : ℝ} (bound : w472901 (w652669 p c Q) low)
    (hle : δ ≤ γ) :
    ∃ R, R ≠ 0 ∧ R ∈ supported K low ∧
      R ∈ (∏ j ∈ Finset.range (2*δ), w652669 p (c+j) Q) ∧
      R ∈ w271546 p _ K 1 (4*(d-1)*γ*(γ+1):ℕ) := by
  classical
  obtain ⟨τ,hτ,hcoeff⟩ := is_form p (d-2) K
  let w := fibreWeight p (d-2)
  let k := ((d-2)+1)*p
  let ex : Top → ℕ := fun _ => 2*(γ+1)
  let U : Submodule K (v129527 K Plane) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : v174850 Plane | v957260 p 1 I ≤ c})
  have within : ∀ Q' ∈ U, Q' ∈ w652669 p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (w652669 p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact w846084.w588131 hI Q) hQ'
  have hrange : (Set.range inc)ᶜ = low := by
    ext v
    simp [inc]
  have hk : 0 < k := Nat.mul_pos (by omega) (Fact.out : p.Prime).pos
  have spec : w444436 w inc τ U ex (2*(d-1)*γ*p) (2*(γ+1)*k) := by
    refine ⟨hτ, Submodule.fg_span ((w563870 (p := p) c).image _), ?_, ?_, ?_, ?_⟩
    · let M : Submodule K (v129527 K Plane) := restrictSupport K {a | weight w a ≤ 2*(d-1)*γ*p}
      have hUM : U ≤ M := by
        apply Submodule.span_le.2
        rintro _ ⟨I,_,rfl⟩ a ha
        exact Nat.le_trans (Nat.le_add_right _ _) (fibre_D (d-2) (mix hd hQ hv) ha)
      exact fun _ h => hUM h
    · rw [show 2*(d-1)*γ*p = 2*γ*((d-1)*p) by ring]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (show d-1 ≤ d-2+1 by omega)))
        (Nat.mul_lt_mul_of_pos_right (by omega) hk)
    · exact fun v => congrArg (2*(γ+1) * ·) (side_weight p (d-2) v)
    · obtain ⟨R, hR, hn, hRS⟩ := bound
      refine ⟨R, ?_, hn, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have jet : ∀ Q' ∈ U, ∀ β, β top < 2*δ →
      (τ Q').coeff β ∈ w652669 p (c+β top) Q := by
    intro Q' hQ' β _
    rw [hcoeff]
    refine w846084.w531450 ?_ Q (w911167 (within Q' hQ') _)
    have h₂ := w743196 (p:=p) (m:=1) (β.mapDomain Subtype.val)
    have eq : weight (fun v : Var => p^v.1.2) (β.mapDomain Subtype.val) = β top*p :=
      (w509001 _ _ _).trans (base_sum p β)
    rw [eq,pow_one] at h₂
    apply add_le_add_right
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
    rw [←h₂,mul_comm]
    exact_mod_cast le_rfl
  obtain ⟨R,nz,supp,mem,deg⟩ :=
    layers w877589 w934703 w053693 (w604025 w992386 w464224)
      Var Top K w inc τ U ex _ _ (2*δ) (fun j => w652669 p (c+j) Q)
      spec top (fun _ => Subsingleton.elim _ _) (by unfold ex; omega)
      (fun _ _ h => w846084.w531450 (add_le_add_right (Nat.cast_le.mpr h) _) Q) jet
  rw [hrange] at supp
  refine ⟨R,nz,supp,mem, w606670.mpr fun a ha => ?_⟩
  have e : ∏ v, ex v = 2*(γ+1) := by
    simp [ex]
  have y := deg a ha
  rw [e] at y
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  refine (low_le (d-2) a).trans ?_
  exact_mod_cast (show weight w a ≤ p*(4*(d-1)*γ*(γ+1)) from y.trans_eq (by ring))

end ErdosWoods.Three.Bridge.Side
