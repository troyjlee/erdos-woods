import P.M85002
import Three.Witt.Ghost

/-!
# Vertical degree on a line of length-two Witt vectors

The first output depends only on the low input, and the second output
has degree at most one in the high input. The bound holds for lines of
every ordinary degree. This permits two different degree estimates in
the elimination determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893
open ErdosWoods.Three.Witt

abbrev Plane := w158898 1 2
abbrev Var := v973332 Plane
def vertical : Var := ⟨(0,1),by decide⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
private theorem constant_v (t : ℤ) (j : ℕ) :
    degreeOf vertical ((t : WittVector p (v129527 K Plane)).coeff j) = 0 := by
  have he := WittVector.map_coeff
    (C : K →+* v129527 K Plane) (t : WittVector p K) j
  rw [map_intCast] at he
  rw [he,degreeOf_C]

omit [CharP K p] in
private theorem verticalX (l : Fin 1) :
    degreeOf vertical (lo (w317477 p Plane K l)) ≤ 0 ∧
    degreeOf vertical (hi (w317477 p Plane K l)) ≤ 1 := by
  rw [lo_eq]
  simp only [hi,w317477,WittVector.coeff_mk]
  rw [dite_eq_left (by change 0 < 2; decide),dite_eq_left (by change 1 < 2; decide)]
  have ne (h : 0 < Plane l) : vertical ≠ ⟨(l,0),h⟩ := fun e =>
    (by have := congrArg (fun v : Var => v.1.2) e
        exact Nat.one_ne_zero this)
  change degreeOf vertical (X (⟨(l,0),by change 0<2;decide⟩:Var) : v129527 K Plane) ≤ 0 ∧
      degreeOf vertical (X (⟨(l,1),by change 1<2;decide⟩:Var) : v129527 K Plane) ≤ 1
  erw [degreeOf_X,degreeOf_X,ite_eq_right (ne _)]
  split <;> omega

private theorem verticalEval (Ψ : MvPolynomial (Fin 1) ℤ) :
    degreeOf vertical (lo (aeval (w317477 p Plane K) Ψ)) ≤ 0 ∧
    degreeOf vertical (hi (aeval (w317477 p Plane K) Ψ)) ≤ 1 := by
  induction Ψ using MvPolynomial.induction_on with
  | C t =>
    rw [aeval_C, lo_eq]
    exact ⟨(constant_v t 0).le,(constant_v t 1).le.trans (Nat.zero_le _)⟩
  | add x y hx hy =>
    rw [map_add, map_add, hi_add]
    refine ⟨(degreeOf_add_le ..).trans (max_le hx.1 hy.1),
      (degreeOf_sub_le ..).trans (max_le
        ((degreeOf_add_le ..).trans (max_le hx.2 hy.2)) ?_)⟩
    unfold cross
    refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i _ => ?_)
    refine (degreeOf_mul_le ..).trans ?_
    rw [←map_natCast (C : K →+* v129527 K Plane), degreeOf_C]
    rw [Nat.add_zero]
    refine (degreeOf_mul_le ..).trans ?_
    apply (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)).trans
    simp only [Nat.eq_zero_of_le_zero hx.1,Nat.eq_zero_of_le_zero hy.1]
    simp
  | mul_X x n hx =>
    rw [map_mul,aeval_X,map_mul,hi_mul]
    have u := verticalX (K:=K) (p:=p) n
    refine ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add hx.1 u.1),
      (degreeOf_add_le ..).trans (max_le ?_ ?_)⟩
    · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) u.2).trans ?_)
      rw [Nat.eq_zero_of_le_zero hx.1,Nat.mul_zero,Nat.zero_add]
    · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) hx.2).trans ?_)
      rw [Nat.eq_zero_of_le_zero u.1,Nat.mul_zero,Nat.zero_add]

variable {ι : Type} {dep : ι → ℕ} {Ξ : ι → MvPolynomial (Fin 1) ℤ}

private theorem verticalVar (hn : ∀ l, dep l ≤ 2) (j : v973332 dep) :
    (degreeOf vertical (ev K dep (w600693.w596062 p 2 K dep Ξ) (X j)) : ℝ) ≤ w269440 p j := by
  rw [ev,aeval_X,w600693.w596062,w600693.w763474]
  have r := verticalEval (K:=K) (p:=p) (Ξ j.1.1)
  rcases j with ⟨⟨i,b⟩,hb⟩
  change b < dep i at hb
  have d := hn i
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · rw [lo_eq] at r
    have y := Nat.eq_zero_of_le_zero r.1
    have k := degreeOf_pow_le vertical ((aeval (w317477 p Plane K) (Ξ i)).coeff 0) (p^(2-dep i))
    rw [y,Nat.mul_zero] at k
    exact le_trans (by exact_mod_cast k : _ ≤ (0:ℝ)) (w267481 _).le
  · have r' : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    simp only [w269440, show dep i = 2 by omega, Nat.sub_self,pow_zero,pow_one]
    rw [div_self (by positivity)]
    exact_mod_cast r.2

omit [CharP K p] in
private theorem component (y : w300491 p ι (v129527 K Plane))
    {N : ℝ} {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K 1 N) (hN : 0 ≤ N)
    (bound : ∀ j : v973332 dep, (degreeOf vertical ((y j.1.1).coeff j.1.2):ℝ) ≤ w269440 p j) :
    (degreeOf vertical (ev K dep y Q) : ℝ) ≤ N := by
  conv_lhs => rw [Q.as_sum,map_sum]
  refine le_trans (Nat.cast_le.mpr (degreeOf_sum_le ..)) ?_
  by_cases zero : Q.support = ∅
  · simp [zero,hN]
  obtain ⟨i,hi,t⟩ := Finset.exists_mem_eq_sup Q.support (Finset.nonempty_iff_ne_empty.mpr zero)
    (fun a => degreeOf vertical (ev K dep y (monomial a (Q.coeff a))))
  rw [t,ev,aeval_monomial]
  refine (Nat.cast_le.mpr (degreeOf_mul_le ..)).trans ?_
  rw [algebraMap_eq,degreeOf_C,zero_add,prod]
  refine (Nat.cast_le.mpr (degreeOf_prod_le ..)).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (w606670.mp hQ i hi)
  rw [v957260,weight_apply,sum]
  apply Finset.sum_le_sum
  intro j _
  refine (Nat.cast_le.mpr (degreeOf_pow_le ..)).trans ?_
  rw [Nat.cast_mul,nsmul_eq_mul,Pi.one_apply,one_mul]
  exact mul_le_mul_of_nonneg_left (bound j) (Nat.cast_nonneg _)

/-- No factor from the degree of the integer line is required here. -/
theorem verticalDegree (hn : ∀ l, dep l ≤ 2) {N : ℝ} {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K 1 N) (hN : 0 ≤ N) :
    (degreeOf vertical (ev K dep (w600693.w596062 p 2 K dep Ξ) Q) : ℝ) ≤ N := by
  refine component _ hQ hN fun j => ?_
  have q := verticalVar (K:=K) (p:=p) (Ξ:=Ξ) hn j
  rwa [ev,aeval_X] at q

end ErdosWoods.Three.Bridge
