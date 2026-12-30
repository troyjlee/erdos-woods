import Three.BeneluxTraceDoubled

/-!
# The center of a trace orbit needs at least six distinct primes

A doubled index raises the minimum to seven, and a quadrupled
index raises it to eight. This counts primes of the center itself.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open Support
open private half_coprime from Three.BeneluxOrbitHalf

theorem U.extra {z : ℤ} (zp : 0<z) (ev : 2∣z) {p : ℕ} (pp : 0<p) :
    1+count (U z (2*p)).natAbs ≤ count (U z (4*p)).natAbs := by
  obtain ⟨t,rfl⟩ := ev
  have odd : halfTrace t (2*p)%2=1 := by rw [half_double];omega
  have co := half_coprime odd 0
  have hh := trace_grows zp (2*p) (by omega)
  have e : traceU (2*t) (2*p)=2*halfTrace t (2*p) := by unfold traceU halfTrace;ring
  have g : 1<(halfTrace t (2*p)).natAbs := by omega
  have v := U.growth (z:=2*t) (by omega) (2*p-1)
  rw [show 2*p-1+1=2*p by omega] at v
  rw [Int.natAbs_mul] at co
  have u := co.of_dvd_right (dvd_mul_left _ _)
  have b := Nat.add_le_add (pos g) (le_refl (count (U (2*t) (2*p)).natAbs))
  rw [←Support.mul u (Nat.mul_pos (by omega) (by omega))] at b
  rw [show 4*p=2*(2*p) by omega,half_step t (2*p),Int.natAbs_mul,Int.natAbs_mul]
  apply b.trans
  apply mono
  · rw [mul_comm (halfTrace _ _).natAbs, mul_assoc]
    exact dvd_mul_left _ _
  have : 0<(U (2*t) (2*p)).natAbs := by omega
  have : 0<(halfTrace t (2*p)).natAbs := by omega
  positivity

theorem Stride.term_count {z n : ℕ} {b : ℤ} (st : Stride z (n+1)) (big : 4≤n)
    (eight : ¬8∣n+1) (sq : U z (n+1)-U z n=b^2) :
    (if 4∣n+1 then 7 else if 2∣n+1 then 6 else 5) ≤
      count (z * (U z (n+1)).natAbs) := by
  have hi := st.high
  have u := U.growth (z:=(z:ℤ)) (by omega) n
  have wp : 0<(U z (n+1)).natAbs := by omega
  have d := st.ev
  by_cases v : 2∣n+1
  · obtain ⟨p,l,hp,dv,e⟩ := st.even_shape (by omega) eight v
    have j := U.double_distinct hi (by omega) hp (by omega) dv
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    apply le_trans _ (mono (dvd_mul_left _ _) (Nat.mul_pos (by omega) wp))
    rcases e with e|e
    · rw [ite_eq_right (by omega),ite_eq_left v,e]
      exact j
    rw [ite_eq_left (by omega),e]
    exact le_trans (Nat.add_le_add_left j 1) (U.extra st.pos (by omega) hp.pos)
  rw [ite_eq_right (by omega),ite_eq_right v]
  let j := n/2
  have ne : n=2*j := by dsimp [j];omega
  have f := U.at_parameter (z:ℤ) (n+1)
  have odd : ¬2 ∣ (U z (n+1)).natAbs := by
    intro h
    have m := (f.of_dvd (show (2:ℤ)∣z by omega)).dvd_iff.mp (Int.natCast_dvd.mpr h)
    exact v (by exact_mod_cast m)
  have q : 4≤count (U z (n+1)).natAbs := by
    rw [ne] at st sq ⊢
    exact st.odd_distinct (by omega) sq
  have cp := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  apply le_trans _ (mono (mul_dvd_mul (by omega : 2∣z) (dvd_refl _)) (Nat.mul_pos (by omega) wp))
  rw [Support.mul cp (by omega)]
  exact Nat.add_le_add (pos (by decide : 1<2)) q

#print axioms Stride.term_count
end ErdosWoods.Three.Benelux.Vieta

namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

theorem trace_center_count {z X n : ℕ} (zp : 0<z) (ev : 2∣z) (big : 4≤n) (dx : 8∣X)
    (eq : (X:ℤ)^2=z*U z (n+1)*(U z (n+1)-U z n)) :
    (if 4∣n+1 then 8 else if 2∣n+1 then 7 else 6) ≤ X.primeFactors.card := by
  obtain ⟨_,_,R,S,B,e,co,rp,rs,sq,u,t,_⟩ := trace_squares (by omega) (by omega) eq
  have st := orbit_stride zp ev (by exact_mod_cast dx) eq sq
  have eight := orbit_no_eight st.pos (by omega) (by exact_mod_cast dx) eq sq
  have f := st.term_count big eight sq
  have h : S^2=z*B := by exact_mod_cast t
  rw [u,Int.natAbs_natCast,←h,Support.count,Nat.primeFactors_pow S (by decide : 2≠0)] at f
  change _ ≤ Support.count X
  rw [e,Support.mul co (Nat.mul_pos (by omega) (by omega))]
  have c := Support.pos rp
  unfold Support.count at *
  split_ifs at * <;> omega

theorem Trace.six {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    6 ≤ X.primeFactors.card := by
  obtain ⟨Z,n,z,e,_,_,_,_,big,_,_,_,_,pr,_⟩ := tr.indices eight
  have c := trace_center_count z (by omega) (by omega) eight pr
  split_ifs at c <;> omega

#print axioms trace_center_count
#print axioms Trace.six
end ErdosWoods.Three.Benelux.Dividing.Nine
