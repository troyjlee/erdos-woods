import Three.BeneluxDivisorParity

/-!
# Cancellation of the factor two in the endpoint divisor

Let g divide M and T, and write M=g m, T=g t. For s odd, subtracting
4M·(s−9)/2 from 2(A−25) leaves a multiple of T whose coefficient
modulo four determines exactly when a second factor two is available.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem odd_square {z : ℤ} (p : z%2=1) : z^2%8=1 := by
  rcases (show 4∣z-1 ∨ 4∣z+1 by omega) with ⟨k,e⟩|⟨k,e⟩
  · have h : z^2=1+8*(2*k^2+k) := by rw [show z=4*k+1 by omega];ring
    omega
  have h : z^2=1+8*(2*k^2-k) := by rw [show z=4*k-1 by omega];ring
  omega

theorem parameter_mod_eight {T V A s : ℤ} (sixteen : 16∣T) (par : s%2=1)
    (v : 2*V=2+s*T) (eq : (2*(T+1)+2-s)^2=A*V) : A%8=1 := by
  have h := odd_square (z:=2*(T+1)+2-s) (by omega)
  have f : 16 ∣ s*T := dvd_mul_of_dvd_right sixteen _
  have h' : 8 ∣ A*(V-1) := dvd_mul_of_dvd_right (by omega) _
  rw [mul_sub,mul_one] at h'
  omega

private theorem high_two {M T g m t : ℤ} (sixteen : 16∣T)
    (dm : M=g*m) (dt : T=g*t) (mm : M%4=2) : 8∣t := by
  obtain ⟨a,e⟩ := (show 4∣M-2 by omega)
  have z : 16∣M*t := by
    rw [dm,mul_right_comm,←dt]
    exact dvd_mul_of_dvd_left sixteen _
  have id : (1-2*a+4*a^2)*(M*t)=2*t+16*a^3*t := by
    rw [show M=4*a+2 by omega]
    ring
  have h := dvd_mul_of_dvd_right z (1-2*a+4*a^2)
  rw [id] at h
  have e' : 16∣16*a^3*t := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  omega

private theorem coefficient {T A s k : ℤ}
    (sixteen : 16∣T) (am : A%8=1) (sk : s-9=2*k) (par : s%4=3) :
    (32-8*s-A*s+8*T-k*(s*(s+4)+s^2*T))%4 = (1-k)%4 := by
  have a : A ≡ 1 [ZMOD 4] := by unfold Int.ModEq;omega
  have b : s ≡ -1 [ZMOD 4] := by unfold Int.ModEq;omega
  have c : T ≡ 0 [ZMOD 4] := by unfold Int.ModEq;omega
  have f := (a.mul b).dvd
  have j := (((b.mul (b.add (Int.ModEq.refl 4))).add ((b.pow 2).mul c)).mul_left k).dvd
  ring_nf at f j ⊢
  omega

theorem odd_common {M T V A s g : ℤ} (tp : 0<T) (sixteen : 16∣T) (par : s%2=1)
    (y : M*T+1=V^2*(T+1)) (v : 2*V=2+s*T)
    (eq : (2*(T+1)+2-s)^2=A*V) (dm : g∣M) (dt : g∣T) :
    g∣A-25 ∧ (s%4=1 → 4*g∣A-25) ∧
    (2*g∣A-25 ↔ s%8≠7 ∨ 2*g∣T) := by
  have p : 4*M=4*(s+1)+T*(s*(s+4)+s^2*T) := by
    apply mul_right_cancel₀ tp.ne'
    have c : (T+1)*(2+s*T)^2=4*(M*T+1) := by rw [←v,y];ring
    linarith only [c]
  obtain ⟨m,dm⟩ := dm
  obtain ⟨t,dt⟩ := dt
  have ng : g ≠ 0 := by intro z;rw [z,zero_mul] at dt;omega
  obtain ⟨k,sk⟩ := (show 2∣s-9 by omega)
  let C := 32-8*s-A*s+8*T-k*(s*(s+4)+s^2*T)
  have id : 2*(A-25)=g*(4*m*k+t*C) := by
    have r : 2*(A-25)=4*(s+1)*k+T*(32-8*s-A*s+8*T) := by
      linarith only [eq,congrArg (·*A) v,congrArg (·*(s+1)) sk]
    unfold C
    rw [dm] at p
    linear_combination r - k*p + (32-8*s-A*s+8*T-k*(s*(s+4)+s^2*T))*dt
  have iff (d : ℤ) : d*g ∣ A-25 ↔ 2*d ∣ 4*m*k+t*C := by
    rw [←Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0),id,
      show 2*(d*g)=g*(2*d) by ring,Int.mul_dvd_mul_iff_left ng]
  by_cases a : s%4=1
  · have j := dvd_mul_of_dvd_left sixteen (s*(s+4)+s^2*T)
    have z := high_two sixteen dm dt (by omega)
    have q : 4*g ∣ A-25 := by
      rw [iff]
      have z1 : 8 ∣ 4*m*k := by
        obtain ⟨v',e⟩ := (show 2∣k by omega)
        exact ⟨m*v',by rw [e];ring⟩
      exact dvd_add z1 (dvd_mul_of_dvd_left z _)
    exact ⟨(dvd_mul_left g 4).trans q,fun _ => q,
      ⟨fun _ => .inl (by omega),fun _ => (mul_dvd_mul_right (by decide : (2:ℤ)∣4) g).trans q⟩⟩
  have h : C%4=(1-k)%4 := coefficient sixteen (parameter_mod_eight sixteen par v eq) sk (by omega)
  have e2 : 2∣C := by omega
  have h1 : 2∣4*m*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣4) _) _
  have h2 : 4∣4*m*k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨by rw [←one_mul g,iff];exact dvd_add h1 (dvd_mul_of_dvd_right e2 _),
    fun q => (a q).elim,?_⟩
  rw [iff,dt,mul_comm 2 g,Int.mul_dvd_mul_iff_left ng]
  have fe : 4 ∣ t*C ↔ s%8≠7 ∨ 2∣t := by
    by_cases z : s%8=7
    · obtain ⟨i,ei⟩ := (show 4∣C-2 by omega)
      have e : t*C=2*t+4*(t*i) := by rw [show C=4*i+2 by omega];ring
      omega
    exact iff_of_true (dvd_mul_of_dvd_right (by omega) _) (.inl z)
  omega

end ErdosWoods.Three.Benelux.Dividing.Nine
