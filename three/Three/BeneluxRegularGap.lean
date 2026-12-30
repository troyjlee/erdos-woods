import Three.BeneluxRegularIndex

/-! # Certificates for a square-root gap on an unbounded progression

Q(t) approximates D times a possible integral root. Two successive
reductions of the signed error allow a short check even for a large D.
The first uses 2n, a small divisor of D, to bound the possible quotients
when dividing t by 2n. The second uses the entire D. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Regular

def gapCheckWith (omitAt : ℕ → Bool) (Q : ℤ → ℤ) (D sign : ℤ) (n b B : ℕ) : Prop :=
  ∀ r : Fin n, let m := 2*n; let u := 2*r.val
    let d := ((-sign * Q u) % m).toNat
    0<d ∧ ∀ a : Fin (B / (d*m) + 1), let t := u + m*a.val
      t<b ∨ omitAt t ∨ (B:ℤ) ≤ t*((-sign * Q t) % D)

instance (omitAt : ℕ → Bool) (Q : ℤ → ℤ) (D sign : ℤ) (n b B : ℕ) : Decidable (gapCheckWith omitAt Q D sign n b B) := by
  unfold gapCheckWith; infer_instance

abbrev gapCheck := gapCheckWith (fun _ => false)

private theorem remainder {x m : ℤ} (hx : 0<x) (hm : 0<m) : x%m≤x := by
  lift x to ℕ using hx.le
  lift m to ℕ using hm.le
  exact_mod_cast Nat.mod_le x m

private theorem gap_floor (omitAt : ℕ → Bool) (Q : ℤ → ℤ) (D sign : ℤ) (n b B : ℕ)
    (dp : 0<D) (np : 0<n) (dv : (↑(2*n:ℕ):ℤ)∣D)
    (period : ∀ x y : ℤ, x ≡ y [ZMOD (↑(2*n:ℕ):ℤ)] →
       Q x ≡ Q y [ZMOD (↑(2*n:ℕ):ℤ)])
    (ok : gapCheckWith omitAt Q D sign n b B) {t : ℕ} (low : b≤t) (even : t%2=0) (accept : ¬omitAt t)
    {w : ℤ} (wp : 0<w) (res : w ≡ -sign * Q t [ZMOD D]) :
    (B:ℤ) ≤ t*w := by
  let m := 2*n
  have mp : 0<m := by unfold m;omega
  let r : Fin n := ⟨t%m/2,by have v := Nat.mod_lt t mp;unfold m at *;omega⟩
  let u := 2*r.val
  have u0 : u=t%m := by
    have h := Nat.mod_mod_of_dvd t (show 2∣m from dvd_mul_right _ _)
    unfold u r;simp only;omega
  let d := ((-sign * Q u) % m).toNat
  have h : 0<d ∧ ∀ a : Fin (B/(d*m)+1), let v := u + m*a.val
      v<b ∨ omitAt v ∨ (B:ℤ) ≤ v*((-sign * Q v)%D) := ok r
  have eq : w ≡ -sign * Q u [ZMOD m] := (res.of_dvd dv).trans
    ((period _ _ (Int.natCast_modEq_iff.mpr (by rw [u0];exact (Nat.mod_modEq _ _).symm))).mul_left _)
  have dw : (d:ℤ)≤w := by
    unfold d
    rw [←show w % m = -sign * Q u % m from eq]
    have := remainder wp (by exact_mod_cast mp : 0<(m:ℤ))
    omega
  by_contra! small
  have room : t/m < B/(d*m)+1 := by
    have p : 0<d*m := Nat.mul_pos h.1 mp
    suffices a : t/m ≤ B/(d*m) from by omega
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [mul_comm d m,←mul_assoc]
    apply (Nat.mul_le_mul_right d (Nat.div_mul_le_self t m)).trans
    have : (t:ℤ)*d≤B := (mul_le_mul_of_nonneg_left dw (by positivity : 0≤(t:ℤ))).trans small.le
    exact_mod_cast this
  have z := h.2 ⟨_,room⟩
  dsimp only at z
  rw [u0,Nat.mod_add_div] at z
  have e : (-sign*Q t)%D≤w := by
    rw [←show w%D=(-sign*Q t)%D from res]
    exact remainder wp dp
  exact small.not_ge (((z.resolve_left low.not_gt).resolve_left accept).trans (mul_le_mul_of_nonneg_left e (by positivity)))

theorem gap_reject_with (omitAt : ℕ → Bool) (Q : ℤ → ℤ) (D sign : ℤ) (n b B : ℕ)
    (dp : 0<D) (np : 0<n) (dv : (↑(2*n:ℕ):ℤ)∣D)
    (period : ∀ x y : ℤ, x ≡ y [ZMOD (↑(2*n:ℕ):ℤ)] →
       Q x ≡ Q y [ZMOD (↑(2*n:ℕ):ℤ)])
    (ok : gapCheckWith omitAt Q D sign n b B) {t : ℕ} (low : b≤t) (even : t%2=0) (accept : ¬omitAt t)
    {P : ℤ} (qp : 0<Q t) (ep : 0<sign*(D^2*P-Q t^2))
    (eu : (t:ℤ)*(sign*(D^2*P-Q t^2)) < B*Q t)
    {z : ℕ} (sq : P=(z:ℤ)^2) : False := by
  let w := sign*(D*z-Q t)
  rw [sq] at ep eu
  have q : 0<D*z+Q t := by positivity
  have e : sign*(D^2*(z:ℤ)^2-Q t^2) = w*(D*z+Q t) := by unfold w;ring
  rw [e] at ep eu
  have wp := pos_of_mul_pos_left ep q.le
  have res : w ≡ -sign * Q t [ZMOD D] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-sign*z,by unfold w;ring⟩
  have h := gap_floor omitAt Q D sign n b B dp np dv period ok low even accept wp res
  exact eu.not_ge (by rw [←mul_assoc];exact mul_le_mul h (le_add_of_nonneg_left (by positivity)) qp.le (by positivity))

theorem gap_reject (Q : ℤ → ℤ) (D sign : ℤ) (n b B : ℕ)
    (dp : 0<D) (np : 0<n) (dv : (↑(2*n:ℕ):ℤ)∣D)
    (period : ∀ x y : ℤ, x ≡ y [ZMOD (↑(2*n:ℕ):ℤ)] →
       Q x ≡ Q y [ZMOD (↑(2*n:ℕ):ℤ)])
    (ok : gapCheck Q D sign n b B) {t : ℕ} (low : b≤t) (even : t%2=0)
    {P : ℤ} (qp : 0<Q t) (ep : 0<sign*(D^2*P-Q t^2))
    (eu : (t:ℤ)*(sign*(D^2*P-Q t^2)) < B*Q t)
    {z : ℕ} (sq : P=(z:ℤ)^2) : False := by
  exact gap_reject_with _ _ _ _ _ _ _ dp np dv period ok low even (by decide) qp ep eu sq

end ErdosWoods.Three.Benelux.Regular
