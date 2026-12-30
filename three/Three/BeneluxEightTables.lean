import Three.BeneluxCenterSeven

/-!
# The finite arithmetic in the center eighth-power obstruction

Here j+k = A(A+8). If one of j,k is small, the identity for X²
reduces to at most 120·15 cases in each orientation. The other table
tests a quadratic in A, using the necessary discriminant condition.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace ErdosWoods.Three.Benelux.Dividing.Eight

private def rejects (a j k : ℤ) : Bool :=
  let d := j*k-16*a^2
  let n := a^2*(k-4*a)
  if d=0 then n != 0 else n%d != 0 || n/d < 1000000

private theorem low :
    ∀ a : Fin 121, ∀ c : Fin 16, 0 < a.val → 0 < c.val →
      let t : ℤ := (a.val:ℤ)*(a.val+8)-c.val
      rejects a c t = true ∧ rejects a t c = true := by
  decide +kernel

theorem low_bound {A j k X : ℤ} (high : 1000≤X) (ap : 0<A) (cap : A≤120)
    (jp : 0<j) (kp : 0<k) (small : j≤15 ∨ k≤15)
    (sum : j+k=A*(A+8)) (eq : (j*k-16*A^2)*X^2=A^2*(k-4*A)) : False := by
  have ck (c : ℤ) (cp : 0<c) (cq : c≤15) :
      rejects A c (A*(A+8)-c) = true ∧ rejects A (A*(A+8)-c) c = true := by
    have e := low ⟨A.toNat,by omega⟩ ⟨c.toNat,by omega⟩ (by change 0<A.toNat;omega) (by change 0<c.toNat;omega)
    simpa only [Int.toNat_of_nonneg ap.le,Int.toNat_of_nonneg cp.le] using e
  have f : rejects A j k = true := by
    rcases small with h|h
    · simpa only [show A*(A+8)-j=k by omega] using (ck j jp h).1
    simpa only [show A*(A+8)-k=j by omega] using (ck k kp h).2
  unfold rejects at f
  dsimp only at f
  rw [←eq] at f
  split at f
  · next h => simp [h] at f
  next h =>
    have hx : 1000000 ≤ X^2 := by nlinarith
    simp [Int.mul_ediv_cancel_left _ h,hx.not_gt] at f

private def rejectLarge (j b : ℤ) : Bool :=
  let p := 128-b*(j-16)
  let q := 2*j^2+64*j+8*b*j
  let t := (8+b)*j^2
  let disc := q^2-4*p*t
  decide (q < 1000*p) || (Int.sqrt disc)^2 != disc

private theorem table :
    ∀ i : Fin 127, ∀ v : Fin (127/(i.val+1)), rejectLarge (i.val+17) (v.val+1) = true := by
  decide +kernel

theorem large_bound {A j b : ℤ} (high : 1000≤A) (jp : 17≤j) (bp : 0<b)
    (small : b*(j-16)<128)
    (eq : (128-b*(j-16))*A^2+(8+b)*j^2=(2*j^2+64*j+8*b*j)*A) : False := by
  have top : j≤143 := by nlinarith only [small,jp,show 1≤b by omega]
  let i : Fin 127 := ⟨(j-17).toNat,by omega⟩
  have ei : (i.val:ℤ)+17=j := by dsimp [i];omega
  have h : b.toNat ≤ 127/(i.val+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    zify
    rw [Int.toNat_of_nonneg bp.le,show (i.val:ℤ)+1=j-16 by omega]
    omega
  have e := table i ⟨(b-1).toNat,by omega⟩
  change rejectLarge (i.val+17) (((b-1).toNat:ℤ)+1) = true at e
  rw [ei,show ((b-1).toNat:ℤ)+1=b by omega] at e
  let p := 128-b*(j-16)
  let q := 2*j^2+64*j+8*b*j
  let t := (8+b)*j^2
  change p*A^2+t=q*A at eq
  have big : 1000*p ≤ q := by
    apply le_of_mul_le_mul_right _ (show 0<A by omega)
    have tp : 0<t := by unfold t; positivity
    have pp : 0<p := by unfold p;omega
    linarith only [eq,tp,mul_le_mul_of_nonneg_left high (by positivity : 0≤p*A)]
  have disc : q^2-4*p*t = (2*p*A-q)*(2*p*A-q) := by
    linarith only [congrArg (fun z : ℤ => z*(4*p)) eq]
  change (decide (q<1000*p) || (Int.sqrt (q^2-4*p*t))^2 != (q^2-4*p*t)) = true at e
  rw [disc,Int.sqrt_eq,Int.natAbs_sq] at e
  simp [sq,big.not_gt] at e

#print axioms low_bound
#print axioms large_bound
end ErdosWoods.Three.Benelux.Dividing.Eight
