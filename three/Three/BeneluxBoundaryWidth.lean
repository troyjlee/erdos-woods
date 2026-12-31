import Three.BeneluxBoundaryRows
import Three.BeneluxFifthWidth

/-! # Coverage of the two quotient searches on nonsquarefree D -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
open Fifth
variable {D p δ a A h R N : ℕ}

private theorem applyBlock {f : ℕ → Bool} {width n : ℕ} (pos : 0<width)
    (all : ∀ i : ℕ, i<n → block f width i=true) (u : D<n*width) : f D=true := by
  have z := all (D/width) ((Nat.div_lt_iff_lt_mul pos).mpr u)
  have r := in_below (i:=D%width) z (Nat.mod_lt D pos)
  change f (width*(D/width)+D%width)=true at r
  rwa [Nat.div_add_mod] at r

private theorem first_all (up : D<512) : first D=true := by
  refine applyBlock (n:=16) (width:=32) (by decide) ?_ up
  intro i hi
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

private theorem second_all (up : D<160) : second D=true := by
  refine applyBlock (n:=20) (width:=8) (by decide) ?_ up
  intro i hi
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

private theorem needed (dp : 0<D) (up : D<512) (pl : 2≤p) (pd : p^2∣D) :
    skip D≠true := by
  intro h
  have small : p<23 := by
    by_contra! bad
    have t := (Nat.pow_le_pow_left bad 2).trans (Nat.le_of_dvd dp pd)
    omega
  have r := in_below (i:=p-2) h (by omega)
  change (!Nat.beq (D%(p-2+2)^2) 0)=true at r
  rw [Nat.sub_add_cancel pl,Nat.mod_eq_zero_of_dvd pd] at r
  contradiction

private theorem odd (dn : D^3∣N) (hn : N+2=h) (cp : h.Coprime 2) :
    Nat.beq (Nat.mod D 2) 0≠true := by
  rw [Ne,Nat.beq_eq]
  intro e
  have nd : 2∣N := (Nat.dvd_of_mod_eq_zero e).trans ((dvd_pow_self _ (by decide : 3≠0)).trans dn)
  have := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
  omega

theorem wide (dp : 0<D) (up : D<512) (pl : 2≤p) (pd : p^2∣D)
    (choice : δ=1 ∨ δ=2) (cp : h.Coprime δ)
    (ap : 0<a) (np : 0<N) (dn : D^3∣N) (hn : N+δ=h) (large : D^4≤h)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    4*(δ^3*D)≤a := by
  by_contra! bad
  have both := first_all up
  rw [first,Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true] at both
  have pair := both.resolve_left (needed dp up pl pd)
  have test : row D δ a=true := by
    rcases choice with rfl|rfl
    · simp only [one_pow,one_mul] at bad
      have z := in_below (i:=a-1) pair.1 (by change a-1<4*D;omega)
      rwa [show Nat.succ (a-1)=a by omega] at z
    have z := pair.2.resolve_left (odd dn hn cp)
    have lt : (a-1)/32<D := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have page := in_below (i:=(a-1)/32) z lt
    change scan (row D 2) 1 (32*((a-1)/32)+1) 0=true at page
    exact cover (i:=(a-1)%32) page (by omega) (by omega)
  have low : D^4*a^2*(A/a)≤(a+δ^3*D)^4 := by
    calc
      _ = D^4*a*(a*(A/a)) := by ring
      _ ≤ R*A := Nat.mul_le_mul ((Nat.mul_le_mul_right a large).trans (by omega))
        (Nat.mul_div_le _ _)
      _ = _ := rel.symm
  have lt := (Nat.le_div_iff_mul_le (show 0<D^4*a^2 by positivity)).mpr
    (by rw [mul_comm];exact low : A/a*(D^4*a^2)≤(a+δ^3*D)^4)
  have hit := in_below (i:=A/a) test (Nat.lt_succ_of_le lt)
  change rejectA D δ a (δ^8*D^3%a + A/a*a)=true at hit
  rw [←(show A%a=δ^8*D^3%a from second_residue eq rel ca),mul_comm (A/a),Nat.mod_add_div,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

theorem tall (dp : 0<D) (up : D<160) (pl : 2≤p) (pd : p^2∣D)
    (choice : δ=1 ∨ δ=2) (cp : h.Coprime δ)
    (ap : 0<a) (np : 0<N) (dn : D^3∣N) (hn : N+δ=h) (small : h<2^29)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    a≤A := by
  by_contra! lt
  have b : a≤2^(10+5) := by
    by_contra! high
    have hh : h+1≤a^2 := by
      have w := Nat.pow_le_pow_left (show 32768≤a by omega) 2
      omega
    have upper : R≤a^3 := by
      have q := Nat.mul_le_mul (Nat.pow_le_pow_left (show δ≤2 by omega) 4) up.le
      exact (show R≤(h+1)*a by rw [add_mul,one_mul];omega).trans
        (by rw [pow_succ a 2];exact Nat.mul_le_mul_right a hh)
    exact (Nat.pow_le_pow_left (show a≤a+δ^3*D by omega) 4).not_gt
      (by rw [rel,pow_succ];exact Nat.mul_lt_mul_of_le_of_lt upper lt (by positivity))
  have both := second_all up
  rw [second,Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true] at both
  have pair := both.resolve_left (needed dp (by omega) pl pd)
  have run : scan (single D δ) 1 1 10=true := by
    rcases choice with rfl|rfl
    · exact pair.1
    exact pair.2.resolve_left (odd dn hn cp)
  have hit := at_center run ap b
  change rejectA D δ a (δ^8*D^3%a)=true at hit
  rw [←(show A%a=δ^8*D^3%a from second_residue eq rel ca),Nat.mod_eq_of_lt lt,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

#print axioms wide
#print axioms tall
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
