import Three.BeneluxEndsCenter
import Three.BeneluxEndsCeiling

/-!
# Congruences for the paired tenth-power quotients

The same growing center prime controls both quotients. At 2 the two
numerators are 48 and 0 modulo 64 and Q is 4 modulo 16, so J is 12
modulo 16 and B is 0 modulo 16. For odd p we only need a square
divisor test on the seven possible small positive values.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem two {Z s J B : ℤ} (z : 4∣Z) (t : 4∣s-2)
    (j : J*Q Z s=jn Z s) (b : B*Q Z s=bn Z s) : J%16=12 ∧ B%16=0 := by
  have h : 16∣Q Z s-4 ∧ 64∣jn Z s-48 ∧ 64∣bn Z s := by
    obtain ⟨u,rfl⟩ := z
    obtain ⟨v,hv⟩ := t
    rw [show s=2+4*v by omega]
    unfold Q jn bn
    refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  obtain ⟨⟨w,hw⟩,hJ,hB⟩ := h
  have q : Q Z s=4+16*w := by omega
  rw [←j,q] at hJ
  rw [←b,q] at hB
  ring_nf at hJ hB
  obtain ⟨u,rfl⟩ : 4∣J := by omega
  obtain ⟨v,rfl⟩ : 4∣B := by omega
  ring_nf at hJ hB
  omega

private theorem specialize {Z s J B d : ℤ} (z : d∣Z) (t : d∣s-2)
    (j : J*Q Z s=jn Z s) (b : B*Q Z s=bn Z s) :
    d∣72240-4*J ∧ d∣15360+4*B := by
  have dz : 0 ≡ Z [ZMOD d] := Int.modEq_iff_dvd.mpr (by simpa)
  have dt : 2 ≡ s [ZMOD d] := Int.modEq_iff_dvd.mpr t
  have q : Q 0 2 ≡ Q Z s [ZMOD d] := by unfold Q; gcongr
  have h : jn 0 2 ≡ jn Z s [ZMOD d] := by unfold jn; gcongr
  have k : bn 0 2 ≡ bn Z s [ZMOD d] := by unfold bn; gcongr
  rw [←j] at h
  rw [←b] at k
  have u := Int.modEq_iff_dvd.mp ((q.mul_left J).trans h.symm)
  have v := Int.modEq_iff_dvd.mp (k.trans (q.mul_left B).symm)
  change d∣72240-J*4 at u
  change d∣B*4-(-15360) at v
  rw [mul_comm] at u v
  exact ⟨u,by rwa [sub_neg_eq_add,add_comm] at v⟩

private theorem odd_bounds {J B : ℤ} {p : ℕ} (hp : 3≤p) (odd : p%2=1)
    (j : (p:ℤ)^2∣72240-4*J) (b : (p:ℤ)^2∣15360+4*B) :
    (0<J → 6≤J) ∧ (0<B → 3≤B) := by
  constructor
  · intro pos
    by_contra! bad
    have h := Int.le_of_dvd (by omega) j
    have bound : p<269 := by
      by_contra! g
      have u := Nat.pow_le_pow_left g 2
      have v : (269:ℤ)^2≤(p:ℤ)^2 := by exact_mod_cast u
      omega
    have test : ∀ i : Fin 269, 3 ≤ i.val → i.val%2=1 →
        ∀ k : Fin 6, 0 < k.val → ¬(i.val:ℤ)^2∣72240-4*k.val := by decide +kernel
    exact test ⟨p,bound⟩ hp odd ⟨J.toNat,by omega⟩ (by simp;omega)
      (by simp only [Int.toNat_of_nonneg pos.le];exact j)
  intro pos
  by_contra! bad
  have h := Int.le_of_dvd (by omega) b
  have bound : p<124 := by
    by_contra! g
    have u := Nat.pow_le_pow_left g 2
    have v : (124:ℤ)^2≤(p:ℤ)^2 := by exact_mod_cast u
    omega
  have test : ∀ i : Fin 124, 3 ≤ i.val → i.val%2=1 →
      ∀ k : Fin 3, 0 < k.val → ¬(i.val:ℤ)^2∣15360+4*k.val := by decide +kernel
  exact test ⟨p,bound⟩ hp odd ⟨B.toNat,by omega⟩ (by simp;omega)
    (by simp only [Int.toNat_of_nonneg pos.le];exact b)

theorem center_residues {X Y V s : ℕ} {J B : ℤ} (xp : 1000≤X) (lo : 1155≤s)
    (same : X.primeFactors=Y.primeFactors) (mid : Y=X*V)
    (eq : 2*V=2+s*(X^2-1))
    (j : J*Q ((X:ℤ)^2) s=jn ((X:ℤ)^2) s)
    (b : B*Q ((X:ℤ)^2) s=bn ((X:ℤ)^2) s) :
    (0<J → 6≤J) ∧ (0<B → 3≤B) := by
  obtain ⟨p,hp,_,_,dz,ds⟩ := center_square_prime xp lo same mid eq
  rcases hp.eq_two_or_odd with rfl|odd
  · obtain ⟨h,k⟩ := two dz ds j b
    omega
  obtain ⟨h,k⟩ := specialize dz ds j b
  exact odd_bounds (by have := hp.two_le;omega) odd h k

#print axioms center_residues
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
