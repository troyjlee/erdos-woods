import Match.TwoPure

/-! # Incomparability of quotients and uniqueness for two-prime centers -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three

theorem match_incomparable {x y z V W : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (high : 2^23≤x+1)
    (v : y+1=(x+1)*V) (w : z+1=(x+1)*W) (d : V∣W) : y=z := by
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨t,lo',gap',_⟩ := high_data lt' same' div'
  have g := Excess.form lt v (by omega) gap
  have h := Excess.form lt' w (by omega) gap'
  have bound := Excess.square_le (by omega) (by omega) g
  have limit : 2^155*(x+1)^3 ≤ V^5 := by
    calc
      _ ≤ (x+1)^7*(x+1)^3 := Nat.mul_le_mul_right _ ((by decide : (2:ℕ)^155≤(2^23)^7).trans
        (Nat.pow_le_pow_left high _))
      _ = ((x+1)^2)^5 := by ring
      _ ≤ V^5 := Nat.pow_le_pow_left bound _
  have small : s<V := (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    ((Excess.heights lt same div (by omega) gap).2.1.trans_le limit)
  have small' : t<V := (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    ((Excess.heights lt' same' div' (by omega) gap').2.1.trans_le limit)
  have eq : s+V*t=t+W*s := by
    have f : 2*V+s=2+s*(x+1)^2 := by omega
    have k : 2*W+t=2+t*(x+1)^2 := by omega
    linarith only [congrArg (· * t) f, congrArg (· * s) k]
  have a : V*t ≡ 0 [MOD V] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have b : W*s ≡ 0 [MOD V] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d s)
  have mo : s ≡ t [MOD V] := by
    have u := a.add_left s
    rw [eq] at u
    simpa using u.symm.trans (b.add_left t)
  rw [←mo.eq_of_lt_of_lt small small',←gap] at gap'
  omega

theorem match_two_unique {x y z p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (high : 2^58≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) : y=z := by
  suffices aux : ∀ a b c d : ℕ, Nat.Prime a → Nat.Prime c → 0<b → 0<d →
      x+1=a^b*c^d → a^b≤c^d → y=z by
    rcases le_total (p^e) (q^m) with h|h
    · exact aux p e q m hp hq ep mp shape h
    exact aux q m p e hq hp mp ep (shape.trans (mul_comm _ _)) h
  intro a b c d ha hc hb _ sh le
  obtain ⟨_,_,j,f⟩ := match_two_pure lt same div high ha hc hb sh le
  obtain ⟨_,_,k,g⟩ := match_two_pure lt' same' div' high ha hc hb sh le
  rcases le_total j k with h|h
  · exact match_incomparable lt same div lt' same' div' (by omega) f g (Nat.pow_dvd_pow a h)
  exact (match_incomparable lt' same' div' lt same div (by omega) g f (Nat.pow_dvd_pow a h)).symm

#print axioms match_incomparable
#print axioms match_two_unique
end ErdosWoods.Three
