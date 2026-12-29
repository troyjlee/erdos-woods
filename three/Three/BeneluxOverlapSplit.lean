import Three.BeneluxPairs

/-!
# Splitting modulo the full common gap

Each of the three parity classes is an invertible square modulo the
common reduced determinant. This also tests repeated prime powers and
the stable primes of the columns themselves.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Overlap

theorem reduced_split {X Y b d N : ℕ} (hx : 0 < X) (lt : X < Y)
    (eq : b^2*d = X*Y) (sf : Squarefree d) (h : X.gcd Y * N ∣ Y-X) :
    d.Coprime N ∧ ∃ t : ℕ, t^2 ≡ d [MOD N] := by
  let g := X.gcd Y
  let u := X/g
  let v := Y/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hy := hx.trans lt
  have bpos : b ≠ 0 := by intro z; simp [z,hx.ne',hy.ne'] at eq
  have gb : g ∣ b := by
    rw [←Nat.factorization_le_iff_dvd gp.ne' bpos]
    intro p
    have f := congrArg (fun m : ℕ => m.factorization p) eq
    change (b^2*d).factorization p = (X*Y).factorization p at f
    rw [Nat.factorization_mul (by positivity) sf.ne_zero,
      Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_pow,Finsupp.add_apply,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at f
    change (X.gcd Y).factorization p ≤ _
    rw [Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply]
    have := sf.natFactorization_le_one p
    omega
  have xu : g*u = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have yv : g*v = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have uv : u < v := Nat.lt_of_mul_lt_mul_left (by rw [xu,yv];exact lt)
  have step : N ∣ v-u := Nat.dvd_of_mul_dvd_mul_left gp (by
    rw [Nat.mul_sub,xu,yv];exact h)
  have cuv : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have cu : u.Coprime N := ((Nat.coprime_sub_self_right uv.le).mpr cuv).of_dvd_right step
  have cv : v.Coprime N := by
    apply Nat.coprime_of_dvd
    intro p pp pv pn
    have pu : p ∣ u := (Nat.dvd_sub_iff_right uv.le pv).mp (pn.trans step)
    exact pp.not_dvd_one (cuv.gcd_eq_one ▸ Nat.dvd_gcd pu pv)
  obtain ⟨a,ae⟩ := gb
  have red : a^2*d=u*v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos gp (n:=2))
    calc
      _ = (g*a)^2*d := by ring
      _ = (g*u)*(g*v) := by rw [←ae,eq,xu,yv]
      _ = _ := by ring
  have unit : (a^2*d).Coprime N := red.symm ▸ cu.mul_left cv
  have cd := unit.of_dvd_left (dvd_mul_left _ _)
  have ca := unit.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  refine ⟨cd,?_⟩
  have np : 0 < N := Nat.pos_of_dvd_of_pos step (by omega)
  by_cases small : N = 1
  · exact ⟨0,by simp [small,Nat.ModEq,Nat.mod_one]⟩
  obtain ⟨m,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime ca (by omega)
  have im : a*m ≡ 1 [MOD N] := inv.trans (Nat.mod_eq_of_lt (by omega : 1 < N)).symm
  have um := (Nat.modEq_iff_dvd' uv.le).mpr step
  refine ⟨u*m,?_⟩
  calc
    _ = u*u*m^2 := by ring
    _ ≡ u*v*m^2 [MOD N] := ((Nat.ModEq.refl u).mul um).mul_right _
    _ = (a*m)^2*d := by rw [←red];ring
    _ ≡ 1^2*d [MOD N] := (im.pow 2).mul_right _
    _ = d := by simp

open Shared Reduced

theorem common_split {x y i b d : ℕ} (hx : 0 < x) (lt : x < y) (hi : i < 3)
    (eq : b^2*d = (x+i)*(y+i)) (sf : Squarefree d) :
    d.Coprime (commonGap x y) ∧ ∃ t : ℕ, t^2 ≡ d [MOD commonGap x y] := by
  apply reduced_split (by omega) (by omega) eq sf
  rw [Nat.add_sub_add_right]
  have h := Nat.mul_dvd_mul_left (x.gcd y*(x+1).gcd (y+1))
    (show commonGap x y ∣ gap x y from Nat.gcd_dvd_left _ _)
  have f := Nat.mul_dvd_mul_left ((x+1).gcd (y+1)*(x+2).gcd (y+2))
    (show commonGap x y ∣ gap (x+1) (y+1) from Nat.gcd_dvd_right _ _)
  rw [gap_mul] at h
  rw [gap_mul,Nat.add_sub_add_right] at f
  interval_cases i
  · exact (Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)).trans h
  · exact (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)).trans h
  · exact (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)).trans f

#print axioms common_split
end ErdosWoods.Three.Benelux.Overlap
