import Three.BeneluxEdgeMasks

/-!
# Short product ranges for the seventh-power endpoint

Enumerate positive magnitudes along the hyperbolas f·d ≤ 3000,
f·g ≤ 3500 and t·g ≤ 3500. The F,D signs agree. The signs in
the other pairs are independent. All three checks reduce in the kernel.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000000
set_option maxRecDepth 12000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private def rows (p : ℕ → ℕ → Bool) (L R K : ℕ) :=
  (List.range (R-L)).all fun j =>
    let a := j+L
    (List.range (K/a)).all fun i => p a (i+1)

private theorem found {p : ℕ → ℕ → Bool} {L R K a b : ℕ}
    (grid : rows p L R K = true) (lo : L≤a) (hi : a<R) (bp : 0<b)
    (cap : a*b≤K) (ap : 0<a) : p a b = true := by
  have row := List.all_eq_true.mp grid (a-L) (List.mem_range.mpr (by omega))
  dsimp only at row
  rw [Nat.sub_add_cancel lo] at row
  have ub := (Nat.le_div_iff_mul_le ap).mpr (by rwa [mul_comm] : b*a ≤ K)
  have pair := List.all_eq_true.mp row (b-1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel bp] at pair

private def bothFD (f d : ℕ) :=
  maskedFD f d f d && maskedFD (rev f) (rev d) (-(f:ℤ)) (-(d:ℤ))

private def fourFG (f g : ℕ) :=
  let F : ℤ := f
  let G : ℤ := g
  maskedFD f (63*f+rev g) F (63*F-G) && maskedFD f (63*f+g) F (63*F+G) &&
    maskedFD (rev f) (rev (63*f+g)) (-F) (-(63*F)-G) &&
    maskedFD (rev f) (rev (63*f)+g) (-F) (-(63*F)+G)

private def bothTG (t g : ℕ) :=
  maskedTG t g t g && maskedTG t (rev g) t (-(g:ℤ))

private theorem bothFD_eq (f d : ℕ) :
    bothFD f d = (checkFD f d && checkFD (-(f:ℤ)) (-(d:ℤ))) := by
  rw [bothFD, maskedFD_eq .rfl .rfl, maskedFD_eq (rev_eq f) (rev_eq d)]

private theorem bothTG_eq (t g : ℕ) :
    bothTG t g = (checkTG t g && checkTG t (-(g:ℤ))) := by
  rw [bothTG,maskedTG_eq .rfl .rfl,maskedTG_eq .rfl (rev_eq g)]

private theorem fourFG_eq (f g : ℕ) :
    fourFG f g =
      (checkFD f (63*(f:ℤ)-g) && checkFD f (63*(f:ℤ)+g) &&
       checkFD (-(f:ℤ)) (-(63*(f:ℤ))-g) && checkFD (-(f:ℤ)) (-(63*(f:ℤ))+g)) := by
  have h : ((63*f+rev g : ℕ):ℤ) ≡ 63*(f:ℤ)-g [ZMOD modulus] := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sub_eq_add_neg]
    exact Int.ModEq.rfl.add (rev_eq g)
  have k : ((63*f+g : ℕ):ℤ) ≡ 63*(f:ℤ)+g [ZMOD modulus] := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have r := rev_eq (63*f+g)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,neg_add,←sub_eq_add_neg] at r
  have z := (rev_eq (63*f)).add (Int.ModEq.refl (g:ℤ))
  rw [←Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at z
  unfold fourFG
  dsimp only
  rw [maskedFD_eq .rfl h,maskedFD_eq .rfl k,
      maskedFD_eq (rev_eq f) r,maskedFD_eq (rev_eq f) z]

private theorem fd : rows bothFD 8 3001 3000 = true := by decide +kernel
private theorem fg : rows fourFG 8 3501 3500 = true := by decide +kernel
private theorem tg : rows bothTG 1 3501 3500 = true := by decide +kernel

private theorem product_bound {x y : ℤ} {K : ℕ} (cap : |x| * |y| ≤ K) :
    x.natAbs*y.natAbs ≤ K := by
  have e : (x.natAbs:ℤ)*y.natAbs ≤ K := by
    rwa [Int.natCast_natAbs,Int.natCast_natAbs]
  exact_mod_cast e

private theorem row_hit {x y : ℤ} {L K : ℕ} {p : ℕ → ℕ → Bool}
    (table : rows p L (K+1) K = true)
    (lp : 0<L) (big : (L:ℤ) ≤ |x|) (yn : y ≠ 0) (cap : |x| * |y| ≤ K) :
    p x.natAbs y.natAbs = true := by
  have bound := product_bound cap
  have mini : L ≤ x.natAbs := by rw [←Int.natCast_natAbs] at big;omega
  have yb : 0 < y.natAbs := by omega
  have mx : x.natAbs ≤ K := le_trans (Nat.le_mul_of_pos_right _ yb) bound
  exact found table mini (by omega) yb bound (by omega)

theorem fd_pass {F D : ℤ} (big : 8 ≤ |F|) (sign : 0<F ∧ 0<D ∨ F<0 ∧ D<0)
    (cap : |F| * |D| ≤ 3000) : checkFD F D = true := by
  have e := row_hit (x:=F) (y:=D) fd (by decide) big (by omega) cap
  rw [bothFD_eq,Bool.and_eq_true,Int.natCast_natAbs,Int.natCast_natAbs] at e
  rcases sign with h|h
  · simpa only [abs_of_pos h.1,abs_of_pos h.2] using e.1
  simpa only [abs_of_neg h.1,abs_of_neg h.2,neg_neg] using e.2

theorem fg_pass {F D G : ℤ} (big : 8 ≤ |F|) (g : G=63*F-D) (gn : G≠0)
    (cap : |F| * |G| ≤ 3500) : checkFD F D = true := by
  have e := row_hit (x:=F) (y:=G) fg (by decide) big gn cap
  simp only [fourFG_eq, Bool.and_eq_true, Int.natCast_natAbs] at e
  rw [show D=63*F-G by omega]
  rcases le_total 0 F with h|h <;> rcases le_total 0 G with k|k
  · simpa only [abs_of_nonneg h,abs_of_nonneg k] using e.1.1.1
  · simpa only [abs_of_nonneg h,abs_of_nonpos k,sub_eq_add_neg] using e.1.1.2
  · simpa only [abs_of_nonpos h,abs_of_nonneg k,mul_neg,neg_neg] using e.1.2
  simpa only [abs_of_nonpos h,abs_of_nonpos k,mul_neg,neg_neg,sub_eq_add_neg] using e.2

theorem tg_pass {t G : ℤ} (tp : 0<t) (gn : G≠0)
    (cap : t * |G| ≤ 3500) : checkTG t G = true := by
  have e := row_hit (x:=t) (y:=G) tg (by decide) (by rw [abs_of_pos tp];omega)
    gn (by rw [abs_of_pos tp];exact cap)
  rw [bothTG_eq,Bool.and_eq_true,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos tp] at e
  rcases le_total 0 G with h|h
  · simpa only [abs_of_nonneg h] using e.1
  simpa only [abs_of_nonpos h,neg_neg] using e.2

end ErdosWoods.Three.Benelux.Dividing.Edge
