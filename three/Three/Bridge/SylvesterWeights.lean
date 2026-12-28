import Three.Bridge.SylvesterSide

/-! # The two degree bounds after projection onto the vertical line -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893
open private w509001 w743196 from P.M71548

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {Q : v129527 K Plane} {d γ : ℕ} {c : ℝ}

def span (p : ℕ) [Fact p.Prime] (Q : v129527 K Plane) (c : ℝ) : Submodule K (v129527 K Plane) :=
  Submodule.span K ((fun I => D p K I Q) '' {I : v174850 Plane | v957260 p 1 I ≤ c})

theorem span_self (hc : 0 ≤ c) : Q ∈ span p Q c :=
  Submodule.subset_span ⟨0, by simpa [v957260] using hc, by dsimp only; rw [w379477]; rfl⟩

theorem within {f : PlaneRing K} (hf : f ∈ span p Q c) : f ∈ w652669 p c Q :=
  (Submodule.span_le (p := (w652669 p c Q).restrictScalars K)).2
    (by rintro _ ⟨I, hI, rfl⟩; exact w846084.w588131 hI Q) hf

theorem span_low (bound : w472901 (w652669 p c Q) low) :
    ∃ R ∈ Ideal.span (span p Q c : Set (PlaneRing K)), R ≠ 0 ∧ R ∈ supported K low := by
  obtain ⟨R,hR,hn,hRS⟩ := bound
  refine ⟨R,?_,hn,hRS⟩
  refine (Ideal.span_le.2 ?_) hR
  rintro _ ⟨I,hI,rfl⟩
  exact Ideal.subset_span (Submodule.subset_span ⟨I,hI,rfl⟩)

private theorem degrees (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ)) (hv : degreeOf vertical Q ≤ γ)
    (b : ℕ) : w548576 (fibreWeight p b) Q ((d+b)*γ*p) := by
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
    (Nat.mul_le_mul_right _ (degreeOf_le_iff.mp hv _ ha))).trans_eq (by ring)

variable {τ : Projection K}

theorem coefficients (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ)) (hv : degreeOf vertical Q ≤ γ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    (b : ℕ) {f : PlaneRing K} (hf : f ∈ span p Q c)
    (j : ℕ) (a : v174850 Plane) (ha : a ∈ ((line τ f).coeff j).support) :
    weight (fibreWeight p b) a + j*((b+1)*p) ≤ (d+b)*γ*p := by
  have hu : w548576 (fibreWeight p b) f ((d+b)*γ*p) := by
    let M : Submodule K (v129527 K Plane) :=
      restrictSupport K {a | weight (fibreWeight p b) a ≤ (d+b)*γ*p}
    have hUM : span p Q c ≤ M := by
      apply Submodule.span_le.2
      rintro _ ⟨I,_,rfl⟩ a ha
      exact Nat.le_trans (Nat.le_add_right _ _) (fibre_D b (degrees hQ hv b) ha)
    exact hUM hf
  rw [line_coeff,jet] at ha
  have eq := side_sum p b (single top j)
  rw [single_eq_same] at eq
  rw [← eq,← w509001]
  exact fibre_D b hu ha

theorem vertical_le (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ)) (hv : degreeOf vertical Q ≤ γ)
    (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    (f : PlaneRing K) (hf : f ∈ span p Q c) : (line τ f).natDegree ≤ γ := by
  by_contra! big
  have ne : line τ f ≠ 0 := by intro h; rw [h,Polynomial.natDegree_zero] at big; omega
  obtain ⟨a,ha⟩ := MvPolynomial.ne_zero_iff.mp
    (show (line τ f).coeff (line τ f).natDegree ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr ne)
  have est := coefficients hQ hv jet (d*γ) hf _ a (MvPolynomial.mem_support_iff.mpr ha)
  have sm : (line τ f).natDegree * (d*γ+1) ≤ (d+d*γ)*γ := by
    apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
    rw [mul_assoc]
    exact Nat.le_trans (Nat.le_add_left _ _) est
  linarith only [sm, Nat.mul_le_mul_right (d*γ+1) (show γ+1 ≤ _ from big),
    Nat.zero_le γ]

theorem coefficient_order (jet : ∀ h β, (τ h).coeff β = D p K (β.mapDomain Subtype.val) h)
    {f : PlaneRing K} (hf : f ∈ span p Q c) (j : ℕ) :
    (line τ f).coeff j ∈ w652669 p (c+j) Q := by
  rw [line_coeff,jet]
  refine w846084.w531450 ?_ Q (w911167 (within hf) _)
  have h₂ := w743196 (p:=p) (m:=1) ((single top j).mapDomain Subtype.val)
  have eq : weight (fun v : Var => p^v.1.2) ((single top j).mapDomain Subtype.val) = j*p :=
    (w509001 _ _ _).trans ((base_sum p (single top j)).trans (by rw [single_eq_same]))
  rw [eq,pow_one] at h₂
  apply add_le_add_right
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [←h₂,mul_comm]
  exact_mod_cast le_rfl

end ErdosWoods.Three.Bridge.Side
