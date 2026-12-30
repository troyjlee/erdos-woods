import Three.BeneluxRegularIndex

/-! # Lower bounds at small parameter values -/
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace ErdosWoods.Three.Benelux.Regular

private def lim (t : ℕ) : ℕ :=
  if t<4 then 149 else if t<8 then 75 else if t<16 then 50 else
  if t<32 then 38 else if t<64 then 31 else if t<128 then 26 else
  if t<256 then 22 else 20

private def residue (p n : ℕ) : Bool := (n%p)^((p-1)/2)%p != p-1

private def square (a : ℕ) :=
  residue 3 a && residue 5 a && residue 7 a && residue 11 a && residue 13 a && a.sqrt^2==a

private def passes (t a k : ℕ) : Bool :=
  let u := pair t a k
  !(square u.1 && square u.2)

private theorem sq (a : ℕ) : square (a^2) = true := by
  have rp (p : ℕ) (hp : 0<p) (h : ∀ r : Fin p, residue p (r.val^2)) : residue p (a^2) := by
    specialize h ⟨a%p,Nat.mod_lt _ hp⟩
    unfold residue at *
    rw [Nat.pow_mod a 2 p]
    simpa using h
  simp [square,rp 3 (by decide) (by decide),rp 5 (by decide) (by decide),
    rp 7 (by decide) (by decide),rp 11 (by decide) (by decide),rp 13 (by decide) (by decide)]

private theorem small : ∀ n : Fin 255,
    let t := 2*(n.val+1)
    ∀ j : Fin (lim t-1), passes t 1 (j.val+1) && passes t (t-1) (j.val+1) := by
  decide +kernel

private theorem eight : ∀ n : Fin 2047, let t := 2*(n.val+1)
    passes t 1 8 && passes t (t-1) 8 := by
  decide +kernel

private theorem fail {t a k R S : ℕ} (ad : a=1 ∨ a+1=t)
    (b : pair t a k=(R^2,S^2)) (q : passes t 1 k && passes t (t-1) k) : False := by
  have c : passes t a k := by
    rw [Bool.and_eq_true] at q
    rcases ad with f|f
    · rw [f];exact q.1
    rw [show a=t-1 by omega];exact q.2
  simp [passes,b,sq] at c

theorem eight_high {t a R S : ℕ} (tp : 0<t) (te : t%2=0)
    (ad : a=1 ∨ a+1=t) (b : pair t a 8=(R^2,S^2)) : 4096≤t := by
  by_contra! l
  have f := eight ⟨t/2-1,by omega⟩
  dsimp only at f
  rw [show 2*(t/2-1+1)=t by omega] at f
  exact fail ad b f

theorem short_height {t a k R S : ℕ} (tp : 0<t) (te : t%2=0) (lt : t<512)
    (ad : a=1 ∨ a+1=t) (b : pair t a k=(R^2,S^2)) (kp : 0<k) :
    17≤k ∧ 2^297≤t^(2*(k-1)+1) := by
  have l : lim t≤k := by
    by_contra! h
    have f := small ⟨t/2-1,by omega⟩
    dsimp only at f
    rw [show 2*(t/2-1+1)=t by omega] at f
    specialize f ⟨k-1,by omega⟩
    dsimp only at f
    rw [show k-1+1=k by omega] at f
    exact fail ad b f
  have u (m d : ℕ) (h : m≤t) (e : d≤2*(k-1)+1) (n : 2^297≤m^d) :
      2^297≤t^(2*(k-1)+1) :=
    n.trans ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right tp e))
  unfold lim at l
  constructor
  · split_ifs at l <;> omega
  split_ifs at l
  · exact u 2 297 (by omega) (by omega) le_rfl
  · exact u 4 149 (by omega) (by omega) (by decide)
  · exact u 8 99 (by omega) (by omega) (by decide)
  · exact u 16 75 (by omega) (by omega) (by decide)
  · exact u 32 60 (by omega) (by omega) (by decide)
  · exact u 64 50 (by omega) (by omega) (by decide)
  · exact u 128 43 (by omega) (by omega) (by decide)
  exact u 256 38 (by omega) (by omega) (by decide)

#print axioms short_height
end ErdosWoods.Three.Benelux.Regular
