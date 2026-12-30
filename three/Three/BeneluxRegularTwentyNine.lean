import Three.BeneluxRegularThirteen

/-! # A parameter divisor and a square obstruction modulo 29 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Regular

private theorem bad29 {a t R k : ℕ} (e : a+1=t) (hk : k%6=1)
    (sq : (pair t a k).1=R^2) (z : t^2 ≡ 28 [MOD 29]) : False := by
  let T := (t:ℤ)^2+1
  have u : (t:ℤ)^2 ≡ -1 [ZMOD 29] := by
    have c := Int.natCast_modEq_iff.mpr z
    push_cast at c
    exact c.trans (by decide)
  have sh (j : ℕ) :
      ((pair t a (j+3)).1:ℤ) ≡ -((pair t a j).1:ℤ) [ZMOD 29] := by
    apply Int.ModEq.of_dvd (show (29:ℤ)∣T by
      simpa [T] using Int.modEq_iff_dvd.mp u.symm)
    rw [Int.modEq_iff_dvd,pair_step,pair_step t a (j+1),pair_step t a j]
    simp only [Nat.cast_add,Nat.cast_mul]
    let r : ℤ := (pair t a j).1
    let s : ℤ := (pair t a j).2
    refine ⟨-(((t:ℤ)^4+4*(t:ℤ)^2+2)*r+((t:ℤ)^3+3*t)*s),?_⟩
    unfold T r s;ring
  have base (b : ℕ) : ((pair t a (6*b+1)).1:ℤ) ≡ t [ZMOD 29] := by
    induction b with
    | zero =>
      apply Int.ModEq.of_dvd (show (29:ℤ)∣T by
        simpa [T] using Int.modEq_iff_dvd.mp u.symm)
      rw [Int.modEq_iff_dvd]
      refine ⟨1-(t:ℤ),?_⟩
      unfold T;subst t;simp only [pair]; push_cast;ring
    | succ b ih =>
      rw [show 6*b.succ+1=6*b+1+3+3 by omega]
      have w := (sh (6*b+1+3)).trans (sh (6*b+1)).neg
      rw [neg_neg] at w; exact w.trans ih
  have h := base (k/6)
  rw [show 6*(k/6)+1=k by omega,sq] at h
  have r : R^2 ≡ t [MOD 29] := Int.natCast_modEq_iff.mp h
  have c : R^4%29=28 := by
    rw [show 4=2*2 by rfl,pow_mul]
    exact (r.pow 2).trans z
  rw [Nat.pow_mod] at c
  exact (by decide : ∀ n : Fin 29, n.val^4%29≠28) ⟨R%29,by omega⟩ c

private theorem shift_one (n : ℕ) : pair 1 0 (n+1) = pair 1 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair_step,ih,pair_step 1 1 n]

theorem parameters {R S a t k : ℕ} (e : a+1=t) (b : pair t a k=(R^2,S^2))
    (d : (t:ℤ) ∣ ((R*S:ℕ):ℤ)^2+1) (low : t%8=1)
    (idx : k%12=1) (hp : 13≤k)
    (f : (k%60=1 ∧ t%5=1) ∨ (k%60=13 ∧ t%5=4)) :
    (241≤t ∧ 61≤k ∧ k%60=1) ∨ (89≤t ∧ 73≤k ∧ k%60=13) := by
  have no (p : ℕ) (check : ∀ i : Fin p, (i.val^2+1)%p≠0) : ¬p∣t := by
    intro j
    have r : p∣(R*S)^2+1 := j.trans (by exact_mod_cast d : t∣(R*S)^2+1)
    have p0 : 0<p := Nat.pos_of_dvd_of_pos j (by omega)
    have h := Nat.dvd_iff_mod_eq_zero.mp r
    rw [Nat.add_mod,Nat.pow_mod,←Nat.add_mod] at h
    exact check ⟨_,Nat.mod_lt _ p0⟩ h
  have u := no 3 (by decide)
  have v := no 7 (by decide)
  have w := no 11 (by decide)
  have nt : t ≠ 1 := by
    intro z
    rw [z,show a=0 by omega,show k=k-1+1 by omega,shift_one] at b
    have := index_odd (t:=1) (a:=1) (k:=k-1) (S:=S) (by decide) (by omega) (by rw [b])
    omega
  have tt : t ≠ 41 := by
    intro z
    exact bad29 (k:=k) (R:=R) e (by omega) (by rw [b]) (by rw [z];decide)
  have nk : k≠13 := by
    intro h
    rw [h] at b
    exact no_thirteen (S:=S) e (by omega) (by rw [b])
  rcases f with h|h
  · left; refine ⟨?_,by omega,h.1⟩
    by_contra! lt
    have w' : t=1∨ t=41 ∨ t=81 ∨ t=121 ∨ t=161 ∨ t=201 := by omega
    rcases w' with h|h|h|h|h|h <;> omega
  · right; refine ⟨?_,by omega,h.1⟩
    by_contra! lt
    have w' : t=9 ∨ t=49 := by omega
    rcases w' with h|h <;> omega

#print axioms parameters
end ErdosWoods.Three.Benelux.Regular
