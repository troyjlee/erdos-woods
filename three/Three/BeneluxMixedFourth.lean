import Three.BeneluxVietaClosure
import Three.BeneluxFourth

/-!
# The mixed fourth-power classification

Assume the two consecutive supports match. If either small entry
divides its partner and the opposite large entry divides the fourth
power of its partner, both small entries divide their partners.
The divisible fourth-power theorem now gives the square family.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Vieta

/-- The quartic cap itself supplies the integral conic parameter. -/
theorem parameter {u v : ℤ} (cap : N u v ∣ u^4) : ∃ z : ℤ, Law z u v := by
  have h : u+v ≡ u^2*(v-1) [ZMOD N u v] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(u+1),by unfold N; ring⟩
  have hit : N u v ∣ (u+v)^2 := by
    apply (h.pow 2).dvd_iff.mpr
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left cap _
  obtain ⟨z,hz⟩ := hit
  exact ⟨z,hz.trans (mul_comm _ _)⟩

private theorem transfer {a b : ℕ} (hb : 0 < b)
    (same : a.primeFactors = b.primeFactors)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ b) : p ∣ a :=
  Nat.dvd_of_mem_primeFactors (same.symm.subset (Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne'⟩))

/-- The argument applies to either sign of the opposite entry. -/
private theorem signed {u : ℤ} {a b x y D : ℕ}
    (ha : 0 < a) (hy : 0 < y) (hd : 1 < D)
    (eu : u.natAbs = a) (en : (N u (1-D)).natAbs = b) (ex : (u-1).natAbs = x)
    (left : x.primeFactors = y.primeFactors) (right : a.primeFactors = b.primeFactors)
    (d : D ∣ y) (cap : b ∣ a^4) :
    a ∣ b := by
  have cs : N u (1-D) ∣ u^4 := by
    apply Int.natAbs_dvd_natAbs.mp
    rwa [Int.natAbs_pow,eu,en]
  obtain ⟨z,h⟩ := parameter cs
  have cv : Covers u (N u (1-D)) := by
    intro p hp dp
    rw [Int.natCast_dvd,en]
    exact transfer ha right.symm hp (by rw [←eu]; exact Int.natCast_dvd.mp dp)
  have c : Covers (1-(D:ℤ)-1) (u-1) := by
    intro p hp dp
    rw [show 1-(D:ℤ)-1 = -(D:ℤ) by ring,dvd_neg] at dp
    rw [Int.natCast_dvd,ex]
    exact transfer hy left hp ((Int.natCast_dvd_natCast.mp dp).trans d)
  rw [←en,←eu]
  exact Int.natAbs_dvd_natAbs.mpr (force h (by omega) (by omega) cv c)

theorem paired {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (cap : (a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) :
    a ∣ b ∧ a+1 ∣ b+1 := by
  rcases cap with ⟨d,h⟩|⟨d,h⟩
  · refine ⟨d,?_⟩
    obtain ⟨D,e⟩ := d
    have hd : 1 < D := by
      by_contra! low
      have := Nat.mul_le_mul_left a low
      omega
    have en : N ((a:ℤ)+1) (1-D) = (b:ℤ)+1 := by
      unfold N
      rw [e]; push_cast; ring
    exact signed (u:=(a:ℤ)+1) (by omega) (by omega) hd (by omega)
      (by rw [en]; omega) (by omega) left right (by rw [e]; exact dvd_mul_left _ _) h
  · refine ⟨?_,d⟩
    obtain ⟨D,e⟩ := d
    have hd : 1 < D := by
      by_contra! low
      have := Nat.mul_le_mul_left (a+1) low
      omega
    have en : N (-(a:ℤ)) (1-D) = -(b:ℤ) := by
      have eq : (b:ℤ)+1 = ((a:ℤ)+1)*D := by exact_mod_cast e
      unfold N
      linarith only [eq]
    exact signed (u:=-(a:ℤ)) ha (by omega) hd (by omega)
      (by rw [en]; omega) (by omega) right left (by rw [e]; exact dvd_mul_left _ _) h

end Vieta

/-- The fourth-power cap opposite one divisible position forces the
classical family, hence there is no new prime in the gap. -/
theorem Mixed.fourth {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (cap : (a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) :
    b+1 = (a+1)^2 ∧ fresh a b = 1 := by
  obtain ⟨d₀,d₁⟩ := Vieta.paired ha lt left right cap
  apply Divisible.fourth_cap ha lt left right d₀ d₁
  exact cap.elim (fun h => .inr h.2) (fun h => .inl h.2)

#print axioms Vieta.force
#print axioms Vieta.paired
#print axioms Mixed.fourth
end ErdosWoods.Three.Benelux
