import Three.BeneluxTraceNeighbours

/-!
# Two coprime square parts of the companion

For odd m write S = U((m+1)/2) + U((m−1)/2). Removing the common
factor with z leaves two coprime squares, each strictly larger than 32.
They divide |b|−1 and |b|+1 respectively for b² = U(m)−U(m−1).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride

private theorem part {G H D z Y : ℕ} (zp : 0<z) (dz : 64∣z)
    (big : z<2*G) (cop : G.Coprime (H*D)) (odd : Odd G)
    (eq : z*(G*H)*D=Y^2) :
    ∃ a : ℕ, G = (G.gcd z)*a^2 ∧ 32<a^2 := by
  let c := G.gcd z
  have dc : c∣G := Nat.gcd_dvd_left _ _
  have dzc : c∣z := Nat.gcd_dvd_right _ _
  have cp : 0<c := Nat.gcd_pos_of_pos_right _ zp
  have cc : Nat.Coprime 64 c := Nat.Coprime.pow_left 6
    (Nat.coprime_two_left.mpr (Odd.of_dvd_nat odd dc))
  have small := Nat.le_of_dvd zp (cc.mul_dvd_of_dvd_of_dvd dz dzc)
  let u := G/c
  let v := z/c
  have gu : c*u=G := Nat.mul_div_cancel' dc
  have zv : c*v=z := Nat.mul_div_cancel' dzc
  have f : c^2 * (u*(v*(H*D)))=Y^2 := by
    calc
      _ = (c*v)*(c*u*H)*D := by ring
      _ = _ := by rw [gu,zv,eq]
  obtain ⟨w,wf⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (dvd_of_mul_right_eq _ f)
  rw [wf,mul_pow] at f
  have co : u.Coprime (v*(H*D)) := (Nat.coprime_div_gcd_div_gcd cp).mul_right
    (cop.of_dvd_left (Nat.div_dvd_of_dvd dc))
  obtain ⟨a,ae⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one)
    (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos cp) f)
  rw [ae] at gu
  exact ⟨a,gu.symm,by nlinarith only [gu,small,big,cp]⟩

theorem companion {z k : ℕ} {b : ℤ} (st : Stride z (2*k+1)) (kp : 0<k)
    (sq : U z (2*k+1)-U z (2*k)=b^2) :
    ∃ a c : ℕ, 32<a^2 ∧ 32<c^2 ∧ a.Coprime c ∧
      (↑(a^2):ℤ)∣|b|-1 ∧ (↑(c^2):ℤ)∣|b|+1 ∧
      (↑((2*k+1).gcd z * (a*c)^2):ℤ) = U z (k+1)+U z k := by
  have zp := st.pos
  have dz : 64∣z := by have := st.oddCase;omega
  have ev : (2:ℤ)∣z := by omega
  obtain ⟨G,H,gh,ghco,g,h,gl,hl⟩ := U.split_neighbours zp ev kp sq
  have s := (U.at_parameter z (k+1)).add (U.at_parameter z k)
  rw [←gh] at s
  have me : G*H ≡ 2*k+1 [MOD z] := by
    apply Int.natCast_modEq_iff.mp
    rw [show (↑(2*k+1:ℕ):ℤ)=(↑(k+1:ℕ):ℤ)+k by push_cast;ring]
    exact s
  have og : Odd (G*H) := Nat.odd_iff.mpr (by have h := me.of_dvd (by omega : 2∣z);unfold Nat.ModEq at h;omega)
  let D := (U z (k+1)-U z k).natAbs
  have co : (G*H).Coprime D := by
    have q := (U.cross z ev k).symm
    rw [←gh,Int.natAbs_natCast] at q
    exact q
  obtain ⟨Y,ye⟩ := st.stripped
  have f : z*(G*H)*D=Y.natAbs^2 := by
    rw [←Int.natAbs_pow,←ye,(U.doubling z k).2,sq_sub_sq,←gh,
      mul_assoc,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  obtain ⟨a,ae,al⟩ := part (G:=G) (H:=H) (by omega) dz (by omega)
    (ghco.mul_right (co.of_dvd_left (dvd_mul_right _ _))) (Nat.odd_mul.mp og).1 f
  obtain ⟨c,ce,cl⟩ := part (G:=H) (H:=G) (by omega) dz (by omega)
    (ghco.symm.mul_right (co.of_dvd_left (dvd_mul_left _ _))) (Nat.odd_mul.mp og).2
    (by rw [mul_comm H G];exact f : z*(H*G)*D=Y.natAbs^2)
  have da : a^2∣G := ⟨_,ae.trans (mul_comm _ _)⟩
  have dc : c^2∣H := ⟨_,ce.trans (mul_comm _ _)⟩
  refine ⟨a,c,al,cl,(ghco.of_dvd_left ((dvd_pow_self _ (by decide : 2≠0)).trans da)).of_dvd_right
    ((dvd_pow_self _ (by decide : 2≠0)).trans dc),
    (by exact_mod_cast da : (↑(a^2):ℤ)∣G).trans g,(by exact_mod_cast dc : (↑(c^2):ℤ)∣H).trans h,?_⟩
  rw [←gh,←me.gcd_eq,Nat.gcd_comm,ghco.gcd_mul z,Nat.gcd_comm z G,Nat.gcd_comm z H,mul_pow,mul_mul_mul_comm,←ae,←ce]
#print axioms companion
end ErdosWoods.Three.Benelux.Vieta.Stride
