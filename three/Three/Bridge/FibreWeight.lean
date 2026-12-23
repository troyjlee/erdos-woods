import Three.Bridge.Vertical

/-!
# Weighted degree under divided derivatives

The extra weight assigned to the second coordinate survives the Witt
translation. For one variable this follows from ordinary homogeneity,
and for products it follows by the Leibniz identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def fibreWeight (p d : ℕ) (v : Var) : ℕ :=
  p^v.val.2 + if v = vertical then d*p else 0

theorem fibreWeight_apply (p d : ℕ) (a : v174850 Plane) :
    weight (fibreWeight p d) a = w731930 p a 0 + a vertical*(d*p) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb =>
    simp only [map_add,ha,hb,Finsupp.add_apply,add_mul,w731930]
    omega
  | single v k =>
    have h : v.val.1 = 0 := Subsingleton.elim _ _
    by_cases eq : v = vertical
    · subst v
      simp [w731930,weight_single,fibreWeight,mul_add,h]
    simp [w731930,weight_single,fibreWeight,h,eq,Ne.symm eq]

private theorem weight_variable (p d : ℕ) [Fact p.Prime] (v : Var) (c : v174850 Plane)
    (eq : w731930 p c 0 = p^v.val.2) :
    weight (fibreWeight p d) c ≤ fibreWeight p d v := by
  have key : c vertical * p ≤ w731930 p c 0 := by
    rw [w731930,weight_eq_sum]
    have u := Finset.single_le_sum
      (f:=fun v : Var => c v • (if v.1.1 = 0 then p ^ v.1.2 else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ vertical)
    simpa [vertical] using u
  rw [fibreWeight_apply,eq,fibreWeight]
  rw [eq] at key
  by_cases h : v = vertical
  · subst v
    change c vertical * p ≤ p^1 at key
    rw [pow_one] at key
    have u := Nat.le_of_mul_le_mul_right (key.trans (Nat.one_mul p).symm.le) (Fact.out : p.Prime).pos
    simp only [↓reduceIte]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ u).trans (Nat.one_mul _).le) _
  have l : v.val.2 = 0 := by
    have e : v.val.2 < 2 := v.2
    by_contra ne
    exact h (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (show v.val.2 = 1 by omega)))
  rw [l,pow_zero] at key
  have z : c vertical = 0 := by
    by_contra bad
    have hu := (Fact.out : p.Prime).one_lt
    have hl := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero bad)
    omega
  simp [z]

private theorem X_bound (d : ℕ) {I a : v174850 Plane} {v : Var}
    (ha : a ∈ (D p K I (X v)).support) :
    weight (fibreWeight p d) a + weight (fibreWeight p d) I ≤ fibreWeight p d v := by
  obtain ⟨b,hb,t⟩ := w166669 ha
  rw [support_X,Finset.mem_singleton] at hb
  subst b
  rw [←map_add]
  apply weight_variable
  have x : v.1.1 = 0 := Subsingleton.elim _ _
  unfold w731930 at *
  rw [map_add]
  simpa [weight_single,x] using (congrFun t 0).symm

private theorem M_bound (p d : ℕ) [Fact p.Prime] (χ : K) (s : v174850 Plane) :
    ∀ I a, a ∈ (D p K I (monomial s χ)).support →
      weight (fibreWeight p d) a + weight (fibreWeight p d) I ≤ weight (fibreWeight p d) s := by
  induction s using Finsupp.induction₂ with
  | zero =>
    intro I a ha
    obtain ⟨b,hb,t⟩ := w166669 ha
    have b0 : b = 0 := (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb))
    rw [b0] at t
    have u := congrFun t 0
    have z : a + I = 0 := by
      have eq (v : Var) : v.1.1 = 0 := Subsingleton.elim _ _
      have z' : weight (fun v : Var => p^v.1.2) (a + I) = 0 := by
        simpa [w731930,map_add,eq] using u.symm
      apply Finsupp.ext
      intro v
      by_contra nz
      have e := Finsupp.le_weight_of_ne_zero' (fun v : Var => p^v.1.2)
        (s:=v) (f:=a+I) nz
      rw [z'] at e
      exact (pow_pos (Fact.out : p.Prime).pos _).not_ge e
    rw [←map_add,z]
  | add_single v n s _ nz ih =>
    clear nz
    induction n with
    | zero => simpa using ih
    | succ k h =>
      intro I a ha
      rw [single_add,←add_assoc,monomial_add_single,pow_one,w079083] at ha
      obtain ⟨u,hu,ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
      obtain ⟨c,hc,b,hb,rfl⟩ := w367133 ht
      have eq : u.1 + u.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      rw [←eq,single_add,←add_assoc,map_add,map_add,map_add _ (s+_),
        weight_single,one_smul]
      linarith only [h _ _ hc,X_bound d hb]

theorem fibre_D (d : ℕ) {I a : v174850 Plane} {Q : v129527 K Plane} {y : ℕ}
    (h : w548576 (fibreWeight p d) Q y) (ha : a ∈ (D p K I Q).support) :
    weight (fibreWeight p d) a + weight (fibreWeight p d) I ≤ y := by
  rw [Q.as_sum,map_sum] at ha
  obtain ⟨u,hu,ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  exact (M_bound p d _ _ I a ht).trans (h u hu)

end ErdosWoods.Three.Bridge
