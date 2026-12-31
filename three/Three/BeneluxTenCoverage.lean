import Three.BeneluxTenRows
import Three.BeneluxTenthNormalized

/-! # Exhaustion of the admissible pairs (D,b) -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten

variable {D b δ p N h : ℕ}

private theorem use_page {f : ℕ → ℕ → ℕ → Bool} {L w n : ℕ}
    (wp : 0<w) (covering : ∀ i : ℕ, i<n → page f L w i=true)
    (lo : 2≤b) (hi : b-2<n*w) : test f L b=true := by
  have k := covering ((b-2)/w) ((Nat.div_lt_iff_lt_mul wp).mpr hi)
  have r := in_below (i:=(b-2)%w) k (Nat.mod_lt _ wp)
  change test f L (2+(w*((b-2)/w)+(b-2)%w))=true at r
  rwa [Nat.div_add_mod,Nat.add_sub_of_le lo] at r

private theorem first_run (lo : 2≤b) (hi : b≤152) : test first 23171 b=true := by
  refine use_page (n:=32) (w:=5) (by decide) ?_ lo (by omega)
  intro i lt
  interval_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f15
  · exact f16
  · exact f17
  · exact f18
  · exact f19
  · exact f20
  · exact f21
  · exact f22
  · exact f23
  · exact f24
  · exact f25
  · exact f26
  · exact f27
  · exact f28
  · exact f29
  · exact f30
  · exact f31

private theorem second_run (lo : 2≤b) (hi : b≤50) : test second 2500 b=true := by
  refine use_page (n:=25) (w:=2) (by decide) ?_ lo (by omega)
  intro i lt
  interval_cases i
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24

private theorem entry {L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (dp : 0<D) (db : D∣b^14) (bd : b∣D) (pl : 2≤p) (pd : p^3∣D) (pb : p∣b)
    (hn : N+δ=h) (cp : h.Coprime δ) (choice : δ=1 ∨ δ=2)
    (dn : (b*D)^2∣N) (z : b*D≤L) (lim : L≤23171) (run : test f L b=true) :
    f D b δ=true := by
  have bp := Nat.pos_of_dvd_of_pos bd dp
  have pu : p<13 := by
    by_contra! bad
    have q : 13*13^3≤b*D := Nat.mul_le_mul (bad.trans (Nat.le_of_dvd bp pb))
      ((Nat.pow_le_pow_left bad 3).trans (Nat.le_of_dvd dp pd))
    omega
  have need : skip D≠true := by
    intro passed
    have r := in_below (i:=p-2) passed (by omega)
    change (!Nat.beq (D%(p-2+2)^3) 0)=true at r
    rw [Nat.sub_add_cancel pl,Nat.mod_eq_zero_of_dvd pd] at r
    contradiction
  have q : both f D b=true := by
    obtain ⟨r,u⟩ := bd
    have rp : 0<r := Nat.pos_of_mul_pos_left (u ▸ dp)
    have le : r≤L/b^2 := (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((show r*b^2=b*D by rw [u];ring).trans_le z)
    have g := in_below (i:=r-1) run (by change r-1<L/b^2;omega)
    change both f (b*(r-1+1)) b=true at g
    rwa [Nat.sub_add_cancel rp,←u] at g
  unfold both at q
  rw [show Nat.mod (Nat.pow b 14) D=0 from Nat.mod_eq_zero_of_dvd db] at q
  change (false || skip D || (f D b 1 && (Nat.beq (D%2) 0 || f D b 2)))=true at q
  simp only [Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at q
  have t := q.resolve_left need
  rcases choice with rfl|rfl
  · exact t.1
  apply t.2.resolve_left
  intro eq
  have two : 2∣D := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp eq)
  have even := (dvd_pow (dvd_mul_of_dvd_right two b) (by decide : 2≠0)).trans dn
  have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
  omega

theorem first_ok (dp : 0<D) (db : D∣b^14) (bd : b∣D)
    (pl : 2≤p) (pd : p^3∣D) (pb : p∣b)
    (hn : N+δ=h) (cp : h.Coprime δ) (choice : δ=1 ∨ δ=2)
    (dn : (b*D)^2∣N) (z : b*D≤23171) : first D b δ=true := by
  have low := pl.trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos bd dp) pb)
  apply entry dp db bd pl pd pb hn cp choice dn z le_rfl
  apply first_run low
  by_contra! bad
  have t := Nat.mul_le_mul (show 153≤b by omega) (show 153≤D by
    exact le_trans (by omega : 153≤b) (Nat.le_of_dvd dp bd))
  omega

theorem second_ok (dp : 0<D) (db : D∣b^14) (bd : b∣D)
    (pl : 2≤p) (pd : p^3∣D) (pb : p∣b)
    (hn : N+δ=h) (cp : h.Coprime δ) (choice : δ=1 ∨ δ=2)
    (dn : (b*D)^2∣N) (z : b*D≤2500) : second D b δ=true := by
  have low := pl.trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos bd dp) pb)
  apply entry dp db bd pl pd pb hn cp choice dn z (by decide)
  apply second_run low
  by_contra! bad
  have t := Nat.mul_le_mul (show 51≤b by omega)
    (le_trans (by omega : 51≤b) (Nat.le_of_dvd dp bd))
  omega

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
