import Three.BeneluxRegularChain

/-! # Restrictions on the square pair along a regular parameter chain -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Regular

private def bits (t a k : ℕ) : ℕ × ℕ :=
  ((pair t a k).1%16,(pair t a k).2%16)

private theorem next {t u a b k j : ℕ} (h : bits t a k = bits u b j) (e : t%16=u%16) :
    bits t a (k+1) = bits u b (j+1) := by
  unfold bits at *
  have p : (pair t a k).1 ≡ (pair u b j).1 [MOD 16] := congrArg Prod.fst h
  have q : (pair t a k).2 ≡ (pair u b j).2 [MOD 16] := congrArg Prod.snd h
  have t0 : t≡u [MOD 16] := e
  rw [pair_step,pair_step]
  exact Prod.ext (p.add (t0.mul (q.add (t0.mul p)))) (q.add (t0.mul p))

set_option maxRecDepth 8000 in
private theorem check_cycle : ∀ t a : Fin 16, bits t a 24 = bits t a 0 := by
  decide +kernel

private theorem cycle (t a k : ℕ) :
    bits t a k = bits (t%16) (a%16) (k%24) := by
  induction k with
  | zero => simp [bits,pair]
  | succ k ih =>
    have h := next ih (by simp)
    by_cases z : k%24=23
    · rw [show k%24+1=24 by omega] at h
      rw [show k.succ%24=0 by omega]
      exact h.trans (check_cycle ⟨_,Nat.mod_lt t (by decide)⟩ ⟨_,Nat.mod_lt a (by decide)⟩)
    rwa [show k.succ%24=k%24+1 by omega]

private def square (v : ℕ) := v==0 || v==1 || v==4 || v==9

private theorem sq (x : ℕ) : square (x^2%16) = true := by
  have c : ∀ i : Fin 16, square (i.val^2%16)=true := by decide
  rw [Nat.pow_mod];exact c ⟨x%16,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
private theorem check_odd : ∀ t a : Fin 16, t.val%2=1 →
    (a.val=1 ∨ a.val+1=t.val) → ∀ k : Fin 24, k.val%2=1 →
    square (bits t a k).1 = true → square (bits t a k).2 = true →
    (t.val=15 ∧ k.val%6=1 ∧ (bits t a k).2=0 ∧ a.val=1) ∨
    (t.val=1 ∧ k.val%6=5 ∧ (bits t a k).1=0 ∧ a.val=1) ∨
    (t.val%8=1 ∧ k.val%6=1 ∧ (bits t a k).1=(bits t a k).2 ∧ a.val+1=t.val) := by
  decide +kernel

theorem parity {t R S : ℕ} (odd : t%2=1) (rp : 1<R) (sp : 1<S) (cop : R.Coprime S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    ∃ a k, pair t a k = (R^2,S^2) ∧
      ((t%16=15 ∧ k%6=1 ∧ 4∣S ∧ a=1) ∨
       (t%16=1 ∧ k%6=5 ∧ 4∣R ∧ a=1) ∨
       (t%8=1 ∧ k%6=1 ∧ R^2%16=S^2%16 ∧ a+1=t)) := by
  obtain ⟨a,k,ad,pair_eq⟩ := reduce (by positivity) (by positivity) (by omega)
    (cop.pow 2 2) eq
  have kp : 0<k := by
    by_contra! h
    simp only [show k=0 by omega,pair,Prod.mk.injEq] at pair_eq
    nlinarith only [pair_eq.2,sp]
  have ko := index_odd (S:=S) odd kp (by rw [pair_eq])
  have e : bits (t%16) (a%16) (k%24) = (R^2%16,S^2%16) := by
    rw [←cycle]; unfold bits;rw [pair_eq]
  have c := check_odd ⟨t%16,by omega⟩ ⟨a%16,by omega⟩ (by simp;omega)
    (by simp;omega) ⟨k%24,by omega⟩ (by simp;omega)
  simp only [e] at c
  have four (u : ℕ) (d : u^2%16=0) : 4∣u := by
    have test : ∀ j : Fin 16, j.val^2%16=0 → 4∣j.val := by decide
    rw [Nat.pow_mod] at d
    have f : 4∣u%16 := test ⟨_,by omega⟩ d
    omega
  refine ⟨a,k,pair_eq,?_⟩
  rcases c (sq R) (sq S) with u|u|u
  · left; have := four _ u.2.2.1; omega
  · right;left;have := four _ u.2.2.1;omega
  right;right;omega

#print axioms parity
end ErdosWoods.Three.Benelux.Regular
