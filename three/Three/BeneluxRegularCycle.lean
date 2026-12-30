import Three.BeneluxRegularSecond

/-! # The second chain modulo five -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Regular

private def bits (t a k : ℕ) : ℕ × ℕ :=
  ((pair t a k).1%5,(pair t a k).2%5)

private theorem step {t u a b k j : ℕ} (h : bits t a k = bits u b j) (e : t%5=u%5) :
    bits t a (k+1) = bits u b (j+1) := by
  unfold bits at *
  have p : (pair t a k).1 ≡ (pair u b j).1 [MOD 5] := congrArg Prod.fst h
  have q : (pair t a k).2 ≡ (pair u b j).2 [MOD 5] := congrArg Prod.snd h
  have t0 : t≡u [MOD 5] := e
  rw [pair_step,pair_step]
  exact Prod.ext (p.add (t0.mul (q.add (t0.mul p)))) (q.add (t0.mul p))

private theorem cycle {t a : ℕ} (e : a+1=t) (o : t%5=1 ∨ t%5=4) (k : ℕ) :
    bits t a k = bits (t%5) (a%5) (k%10) := by
  induction k with
  | zero => simp [bits,pair]
  | succ k ih =>
    have h := step ih (by simp)
    by_cases z : k%10=9
    · rw [show k%10+1=10 by omega] at h
      rw [show k.succ%10=0 by omega]
      apply h.trans
      rcases o with u|u
      · rw [u,show a%5=0 by omega];decide +kernel
      rw [u,show a%5=3 by omega];decide +kernel
    rwa [show k.succ%10=k%10+1 by omega]

private theorem cycle_one : ∀ i : Fin 10, i.val%2=1 →
    (bits 1 0 i).1≠2 → (bits 1 0 i).1*(bits 1 0 i).2%5=1 → i.val=1 := by decide +kernel
private theorem cycle_four : ∀ i : Fin 10, i.val%2=1 →
    (bits 4 3 i).1≠3 → (bits 4 3 i).1*(bits 4 3 i).2%5=1 → i.val=3 := by decide +kernel

theorem second_period {R S t a k : ℕ} (e : a+1=t) (o : t%5=1 ∨ t%5=4)
    (idx : k%12=1) (b : pair t a k=(R^2,S^2))
    (x : ((R*S:ℕ):ℤ)^2 ≡ 1 [ZMOD 5]) :
    (k%60=1 ∧ t%5=1) ∨ (k%60=13 ∧ t%5=4) := by
  have c := cycle e o k
  have f : (bits t a k).1*(bits t a k).2%5=1 := by
    unfold bits
    rw [b]
    have q : (R*S)^2 ≡ 1 [MOD 5] := Int.natCast_modEq_iff.mp (by push_cast;simpa using x)
    rw [mul_pow,Nat.ModEq,Nat.mul_mod] at q
    exact q
  have g : (bits t a k).1 ≠ 2 ∧ (bits t a k).1 ≠ 3 := by
    have test : ∀ j : Fin 5, j.val^2%5 ≠ 2 ∧ j.val^2%5 ≠ 3 := by decide
    unfold bits;rw [b]
    change R^2%5 ≠ 2 ∧ R^2%5 ≠ 3
    rw [Nat.pow_mod R]
    exact test ⟨R%5,by omega⟩
  rw [c] at f g
  rcases o with u|u
  · rw [u,show a%5=0 by omega] at f g
    have h : k%10=1 := cycle_one ⟨_,by omega⟩ (by simp;omega) g.1 f
    omega
  rw [u,show a%5=3 by omega] at f g
  have h : k%10=3 := cycle_four ⟨_,by omega⟩ (by simp;omega) g.2 f
  omega

#print axioms second_period
end ErdosWoods.Three.Benelux.Regular
