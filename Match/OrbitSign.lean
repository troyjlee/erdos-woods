import Match.PowerOrder
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Exact signed orders

A square root z of a quotient cannot be minus one modulo a sufficiently
large part N of a neighbouring entry. Writing z+1=Nu, expansion gives
4u+sBb ≡ 0 modulo N, where b is the other factor in the gap and B is
the part removed. But 4u<sB and b ≡ ±1 or ±2. This obstruction doubles
the totient divisibility obtained from the usual multiplicative order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ErdosWoods.Three.PowerSpacing

theorem no_minus_root {s N B a b z : ℕ} (lo : 1155≤s) (np : 0<N) (bp : 0<B)
    (form : a=N*B) (two : b≤2*a) (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (zp : 0<z) (eq : 2*z^2=2+s*a*b) (d : N∣z+1)
    (large : 3*s*B≤N) : False := by
  obtain ⟨u,hu⟩ := d
  have ap : 0<a := by rw [form];positivity
  have sp : 0<s := by omega
  have small : 4*u<s*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=N)
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    calc
      (4*u*N)^2 ≤ (8*z)^2 := Nat.pow_le_pow_left (by nlinarith only [hu,zp]) _
      _ = 64*z^2 := by ring
      _ ≤ 128*(s*a^2) := by
        linarith only [eq,Nat.mul_le_mul_left (s*a) two,show 0<s*a^2 by positivity]
      _ < s*(s*a^2) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = (s*B*N)^2 := by rw [form];ring
  have id : 4*u+s*B*b=N*(2*u^2) := by
    apply Nat.eq_of_mul_eq_mul_left np
    rw [form] at eq
    linarith only [eq,hu,congrArg (fun k => k^2) hu]
  have zero : s*B*a ≡ 0 [MOD N] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ⟨B,form⟩ _)
  have hit : 4*u+s*B*b ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr ⟨_,id⟩
  have sb := Nat.le_mul_of_pos_right s bp
  rw [mul_assoc] at large
  have plus (δ : ℕ) (h : δ=1 ∨ δ=2) (e : b=a+δ) : False := by
    have z : 4*u+s*B*δ ≡ 0 [MOD N] := by
      rw [e,mul_add] at hit
      simpa using ((zero.add_right (s*B*δ)).add_left (4*u)).symm.trans hit
    rcases h with rfl|rfl <;> simp only [mul_one,mul_two] at z <;>
      have := z.eq_of_lt_of_lt (by omega) np <;> omega
  have minus (δ : ℕ) (h : δ=1 ∨ δ=2) (e : b+δ=a) : False := by
    have z := hit.add_right (s*B*δ)
    rw [add_assoc,←mul_add,e,zero_add] at z
    have g : 4*u ≡ s*B*δ [MOD N] := by simpa using (zero.add_left (4*u)).symm.trans z
    rcases h with rfl|rfl <;> simp only [mul_one,mul_two] at g <;>
      have := g.eq_of_lt_of_lt (by omega) (by omega) <;> omega
  rcases side with h|h|h|h
  · exact plus 1 (by simp) h
  · exact plus 2 (by simp) h
  · exact minus 1 (by simp) h
  exact minus 2 (by simp) h

theorem no_minus_power {N w j : ℕ} (np : 2<N) (jp : 0<j)
    (ord : ∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d)
    (half : ∀ k : ℕ, j=k*2 → ¬N∣w^k+1) : ∀ d : ℕ, ¬N∣w^d+1 := by
  intro d hit
  let k := d%j
  have lt : k<j := Nat.mod_lt d jp
  have e : w^d ≡ w^k [MOD N] := by
    have g := ((ord j).mpr (dvd_refl _)).pow (d/j)
    rw [←pow_mul,one_pow] at g
    simpa only [←pow_add,mul_one,Nat.mod_add_div] using g.mul_left (w^(d%j))
  have dvd := (e.add_right 1).dvd_iff (dvd_refl N) |>.mp hit
  have pos : 0<k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at dvd
    exact np.not_ge (Nat.le_of_dvd (by decide) dvd)
  have h : j ∣ k*2 := by
    apply (ord _).mp
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul]
    have z := (ZMod.natCast_eq_zero_iff (w^k+1) N).mpr dvd
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at z
    rw [eq_neg_of_add_eq_zero_left z]
    ring
  apply half k _ dvd
  obtain ⟨c,hc⟩ := h
  have one : c=1 := by
    by_contra! ne
    rcases show c=0 ∨ 2≤c by omega with rfl|big
    · simp at hc;omega
    have := Nat.mul_le_mul_left j big
    omega
  rw [one,mul_one] at hc
  exact hc.symm

theorem twice_totient {N w j : ℕ} (np : 0<N) (jp : 0<j)
    (ord : ∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d)
    (neg : ∀ d : ℕ, ¬N∣w^d+1) : 2*j ∣ N.totient := by
  let : NeZero N := ⟨np.ne'⟩
  have cp : (w^j).Coprime N := by
    unfold Nat.Coprime
    rw [((ord j).mpr (dvd_refl _)).gcd_eq,Nat.gcd_one_left]
  let g := ZMod.unitOfCoprime w ((Nat.coprime_pow_left_iff jp w N).mp cp)
  have go : orderOf g=j := by
    have eq (d : ℕ) : orderOf g ∣ d ↔ j ∣ d := by
      rw [orderOf_dvd_iff_pow_eq_one,←ord,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      simp only [←Units.val_inj,Units.val_pow_eq_pow_val,g,ZMod.coe_unitOfCoprime,Units.val_one]
    exact Nat.dvd_antisymm ((eq j).mpr (dvd_refl _)) ((eq _).mp (dvd_refl _))
  let H := Subgroup.zpowers g
  let b := ((↑(-1 : (ZMod N)ˣ)) : (ZMod N)ˣ ⧸ H)
  have bn : b≠1 := by
    intro eq
    have hit := (QuotientGroup.eq_one_iff (N:=H) _).mp eq
    obtain ⟨d,e⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hit)
    apply neg d
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    have t := congrArg Units.val e
    simp only [Units.val_pow_eq_pow_val,g,ZMod.coe_unitOfCoprime,Units.val_neg,Units.val_one] at t
    rw [t,neg_add_cancel]
  have bo : orderOf b=2 := by
    apply (orderOf_eq_iff (by decide)).mpr
    constructor
    · unfold b
      rw [←QuotientGroup.mk_pow,neg_one_sq]
      rfl
    intro k small kp
    rwa [show k=1 by omega,pow_one]
  have two : 2∣H.index := by
    rw [Subgroup.index_eq_card,←bo]
    exact orderOf_dvd_natCard b
  have sz : Nat.card H=j := (Nat.card_zpowers g).trans go
  rw [←ZMod.card_units_eq_totient,←Nat.card_eq_fintype_card,←H.index_mul_card,sz]
  exact Nat.mul_dvd_mul two (dvd_refl _)

theorem signed {s N B w j a b : ℕ} (lo : 1155≤s) (np : 0<N) (bp : 0<B)
    (form : a=N*B) (two : b≤2*a) (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (wp : 1<w) (jp : 0<j) (eq : 2*w^j=2+s*a*b) (per : w^j ≡ 1 [MOD N])
    (large : 3*s*B≤N) :
    (∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d) ∧ (∀ d : ℕ, ¬N∣w^d+1) ∧ 2*j∣N.totient := by
  have ord := order lo np bp form two side wp jp eq per large
  have big : 2<N := by have := Nat.le_mul_of_pos_right (3*s) bp; omega
  have minus : ∀ d : ℕ, ¬N∣w^d+1 := by
    apply no_minus_power big jp ord
    intro k half h
    rw [half,pow_mul] at eq
    exact no_minus_root lo np bp form two side (Nat.pow_pos (by omega)) eq h large
  exact ⟨ord,minus,twice_totient np jp ord minus⟩

#print axioms signed
end ErdosWoods.Three.PowerSpacing
