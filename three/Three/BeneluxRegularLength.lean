import Three.BeneluxRegularCenter

/-! # The first possible length of a regular chain with even center -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Regular

private def five (t k : ℕ) : ℕ × ℕ :=
  ((pair t 1 k).1%5,(pair t 1 k).2%5)

private theorem step {t u k j : ℕ} (h : five t k = five u j) (e : t%5=u%5) :
    five t (k+1) = five u (j+1) := by
  unfold five at *
  have p : (pair t 1 k).1 ≡ (pair u 1 j).1 [MOD 5] := congrArg Prod.fst h
  have q : (pair t 1 k).2 ≡ (pair u 1 j).2 [MOD 5] := congrArg Prod.snd h
  have t0 : t≡u [MOD 5] := e
  rw [pair_step,pair_step]
  exact Prod.ext (p.add (t0.mul (q.add (t0.mul p)))) (q.add (t0.mul p))

set_option maxRecDepth 8000 in
private theorem cycle (t k : ℕ) :
    five t k = five (t%5) (k%30) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := step ih (by simp)
    by_cases z : k%30=29
    · rw [show k%30+1=30 by omega] at h
      rw [show k.succ%30=0 by omega]
      exact h.trans ((by decide +kernel : ∀ t : Fin 5, five t 30 = five t 0)
        ⟨_,Nat.mod_lt t (by decide)⟩)
    rwa [show k.succ%30=k%30+1 by omega]

set_option maxRecDepth 8000 in
private theorem check : ∀ t : Fin 5, ∀ k : Fin 30, k.val%2=1 →
    (five t k).1≠2 → (five t k).2≠2 →
    (five t k).1=0 ∨ (five t k).2=0 →
    (k.val%10=1 ∧ t.val=4) ∨ (k.val%10=9 ∧ t.val=1) := by decide +kernel

theorem long_index {t R S : ℕ} (odd : t%2=1) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (div : 10∣R*S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    ∃ k : ℕ, pair t 1 k = (R^2,S^2) ∧ 11 ≤ k ∧
      (k%30=1 ∨ k%30=11 ∨ k%30=19 ∨ k%30=29) := by
  obtain ⟨d,k,e,alt⟩ := parity odd rp sp cop eq
  have seed : d=1 ∧ (k%6=1 ∨ k%6=5) := by
    rcases alt with h|h|h
    · exact ⟨h.2.2.2,Or.inl h.2.1⟩
    · exact ⟨h.2.2.2,Or.inr h.2.1⟩
    have hh := h.2.2.1
    have u : R^2%2=S^2%2 := by omega
    rw [Nat.pow_mod,Nat.pow_mod S] at u
    have a := Nat.prime_two.dvd_mul.mp (by omega : 2∣R*S)
    have b : ¬(2∣R ∧ 2∣S) := fun h =>
      Nat.prime_two.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
    rcases (show R%2=0 ∧ S%2=1 ∨ R%2=1 ∧ S%2=0 by omega) with ⟨i,j⟩|⟨i,j⟩ <;>
      rw [i,j] at u <;> contradiction
  rcases seed with ⟨rfl,res⟩
  have c := check ⟨t%5,by omega⟩ ⟨k%30,by omega⟩ (by simp;omega)
  have f := cycle t k
  unfold five at f
  rw [e] at f
  have v : five (t%5) (k%30) = (R^2%5,S^2%5) := f.symm
  simp only [v] at c
  have h : R^2%5=0 ∨ S^2%5=0 := by
    rcases Nat.prime_five.dvd_mul.mp (by omega : 5∣R*S) with a|a
    · exact .inl (Nat.dvd_iff_mod_eq_zero.mp (dvd_pow a (by decide)))
    exact .inr (Nat.dvd_iff_mod_eq_zero.mp (dvd_pow a (by decide)))
  have ne (n : ℕ) : n^2%5 ≠ 2 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ u : Fin 5, u.val^2%5 ≠ 2) ⟨_,Nat.mod_lt n (by decide)⟩
  have := c (ne R) (ne S) h
  have not_one : k ≠ 1 := by
    intro u
    rw [u] at e
    simp only [pair,Prod.mk.injEq] at e
    rcases le_or_gt R t with l|l
    · nlinarith only [e.1,Nat.pow_le_pow_left l 2]
    nlinarith only [e.1,Nat.pow_le_pow_left (show t+1≤R by omega) 2,show 1≤t by omega]
  exact ⟨k,e,by omega,by omega⟩

#print axioms long_index
end ErdosWoods.Three.Benelux.Regular
