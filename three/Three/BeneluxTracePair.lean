import Three.BeneluxTraceRank

/-!
# Paired obstructions for the odd trace index

A factor 17 or 41 of 2n+1 must either occur at least twice at a
ramified prime, or be accompanied by an indicated smaller prime.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem odd_cofactor {n p : ℕ} (big : p<2*n+1) (d : p∣2*n+1) :
    ∃ r, 0<r ∧ 2*n+1=(2*r+1)*p := by
  obtain ⟨v,hv⟩ := d
  have odd := (Nat.odd_mul.mp (show Odd (p*v) by rw [←hv];simp)).2
  obtain ⟨r,rfl⟩ := odd
  refine ⟨r,?_,hv.trans (mul_comm _ _)⟩
  by_contra! h
  rw [show r=0 by omega] at hv
  simp at hv
  omega

theorem orbit_other_rank {z b : ℤ} {n : ℕ} (lo:16≤z) (ev:16∣z) (big:26≤n)
    (sq : U z (n+1)-U z n=b^2) :
    (17∣2*n+1 → 3∣2*n+1 ∨ (289∣2*n+1 ∧ 17∣z+4)) ∧
    (41∣2*n+1 → 3∣2*n+1 ∨ 7∣2*n+1 ∨ (1681∣2*n+1 ∧ 41∣z+4)) := by
  constructor
  · intro d
    obtain ⟨r,rp,e⟩ := odd_cofactor (by omega) d
    have co := Nat.coprime_two_right.mpr (show Odd (2*r+1) from ⟨r,rfl⟩)
    rcases orbit_shared (k:=8) lo ev sq e rp (by decide)
        (fun {c u} h l f => Bracket.minus17 (x:=u) (show 16≤c by omega) l f) with
        ⟨a,v⟩|h|h
    · right
      refine ⟨?_,v⟩; rw [e];exact mul_dvd_mul a (dvd_refl 17)
    · exact (h (co.pow_right 4)).elim
    · left
      by_contra nd
      have t : ¬3∣2*r+1 := fun g => nd (e.symm ▸ dvd_mul_of_dvd_left g (17:ℕ))
      have c := (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr t))
      exact h (co.mul_right (c.pow_right 2))
  · intro d
    obtain ⟨r,rp,e⟩ := odd_cofactor (by omega) d
    have co := Nat.coprime_two_right.mpr (show Odd (2*r+1) from ⟨r,rfl⟩)
    have aux : ∀ p : ℕ, p.Prime → (¬p∣2*n+1) → (2*r+1).Coprime p := by
      intro p hp nd
      apply Nat.coprime_comm.mp
      apply hp.coprime_iff_not_dvd.mpr
      intro a
      apply nd
      rw [e];exact dvd_mul_of_dvd_left a _
    rcases orbit_shared (k:=20) lo ev sq e rp (by decide)
        (fun {c u} h l f => Bracket.minus41 (x:=u) (show 80≤c by omega) l f) with
        ⟨a,v⟩|h|h
    · right;right
      refine ⟨?_,v⟩; rw [e];exact mul_dvd_mul a (dvd_refl 41)
    · exact (h ((co.pow_right 3).mul_right (aux 5 (by decide) (orbit_other lo ev big sq).1))).elim
    · by_cases nd : 3∣2*n+1
      · exact .inl nd
      by_cases nd' : 7∣2*n+1
      · exact .inr (.inl nd')
      exact (h ((co.mul_right (aux 3 (by decide) nd)).mul_right (aux 7 (by decide) nd'))).elim

#print axioms orbit_other_rank
end ErdosWoods.Three.Benelux.Vieta
