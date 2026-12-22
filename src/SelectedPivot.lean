import SelectedReady

/-!
# One lift of a relative pivot

Among the lifts of this request, the list C has already been handled.
Its parameters multiply the first column of the current basis. The
parameter ratio contributes once for each earlier request at the same
relative slot. Both terms are present with exactly the same sign in
the absolute prior contact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

def liftRows (m : Restriction f P Q) (D : Slot p F → Pairing P.R)
    (j : Slot p E) : Pairing Q.R := m.map.mapMatrix (D (restrictSlot f j))

theorem marker_others (Q : Prism p E) (j : Slot p E) {C : List (Slot p E)} (hj : j ∉ C) :
    markers Q C = others Q j C := by
  rw [markers_split Q j,List.count_eq_zero.mpr hj,pow_zero,one_mul]

theorem w_power_product (Q : Prism p E) (j : Slot p E) (n : ℕ)
    {x y : Q.R} (hx : Q.ev j x ≠ 0) (hy : Q.ev j y ≠ 0)
    {C : List (Slot p E)} (hj : j ∉ C) (u : Q.Rˣ) :
    Q.ev j (x^n * y * (markers Q C * u.val)) ≠ 0 ∧
    Q.w j (x^n * y * (markers Q C * u.val)) =
      n * Q.w j x + Q.w j y + prior Q j C := by
  have hn : Q.ev j (x^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero n hx
  have hn' : Q.ev j (x^n * y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hn hy
  rw [marker_others Q _ hj, ← mul_assoc]
  refine ⟨?_,?_⟩
  · rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero hn' (others_ne _ _ _)) ((u.isUnit.map (Q.ev j)).ne_zero)
  · rw [w_mul_unit,Q.w_mul hn' (others_ne _ _ _), Q.w_mul hn hy,Q.w_pow,prior]

variable (m : Restriction f P Q) {D : Slot p F → Pairing P.R}
  {L : List (Slot p F)} {T A B M : Pairing P.R} {i : Slot p F}

theorem lift_pivot (k : Pivot P D L T i M A B)
    (u : Q.Rˣ) {C : List (Slot p E)} {j : Slot p E} (hj : restrictSlot f j = i)
    (fresh : j ∉ C) :
    ∃ W : Pairing Q.R,
      liftRows m D j * (m.map.mapMatrix (T * A) * dilate (markers Q C * u.val)) =
        raise Q j ((C ++ expand f L).count j) * W ∧
      Q.eta j ∣ W 0 1 ∧ Q.ev j (W 0 0) ≠ 0 ∧ Q.ev j (W 1 1) ≠ 0 ∧
      first Q (liftRows m D) j W - prior Q j (C ++ expand f L) =
        first P D i (M*A) - prior P i L := by
  subst i
  let i := restrictSlot f j
  obtain ⟨v,hv,hn,hw⟩ := m.ratio (i:=i) (j:=j) rfl
  let n := L.count i
  have hr : m.map.mapMatrix (raise P i n) = raise Q j n * dilate (v^n) := by
    rw [← dilate_raise,map_dilate,map_pow,hv,mul_pow,dilate_mul,dilate_raise]
  let N := m.map.mapMatrix (M*A)
  let W := dilate (v^n) * N * dilate (markers Q C * u.val)
  have hx : Q.ev j (N 0 0) ≠ 0 := (m.ev_slot j _).trans_ne k.x
  have hpower := w_power_product Q j n hn hx fresh u
  have h00 : W 0 0 = v^n * N 0 0 * (markers Q C * u.val) := by
    simp [W,dilate,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine ⟨W,?_,?_,by rw [h00]; exact hpower.1,?_,?_⟩
  · rw [liftRows, List.count_append, List.count_eq_zero.mpr fresh, zero_add,
      expand_count, ← mul_assoc, ← map_mul, ← mul_assoc, k.factor, mul_assoc (raise P _ _),
      map_mul, hr]
    simp only [W,N,n,i,mul_assoc]
  · apply (Q.ker j _).mp
    have h01 : Q.ev j (N 0 1) = 0 :=
      (m.ev_slot j _).trans ((P.ker _ _).mpr k.clear)
    simp only [W,dilate,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.cons_val_one,
      Matrix.cons_val_zero,Matrix.cons_val_fin_one,mul_one,map_mul,h01,mul_zero]
  · have h11 : W 1 1 = N 1 1 := by simp [W,dilate,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rw [h11]
    exact (m.ev_slot j _).trans_ne k.y
  · have hdet : depthShift Q (liftRows m D) j = depthShift P D i := by
      rw [depthShift,liftRows,← RingHom.map_det,m.w]
      rfl
    have hn' : Q.w j (N 0 0) = P.w i ((M*A) 0 0) := m.w j _
    rw [first,first,hdet,h00,hpower.2,hn',hw,prior_add,m.prior_expand]
    dsimp only [i,n]
    ring

end ErdosWoods.Comparison.Orders.Descent
