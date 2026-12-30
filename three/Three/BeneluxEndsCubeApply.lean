import Three.BeneluxEndsCube
import Three.BeneluxEndsException
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound
import Three.BeneluxElevenSound

/-! # Apply the finite endpoint test below 65536 -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Ends.Eleven

theorem no_elevenths_of_checked (ok : Checked 1001 65536) {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬ (y∣x^11 ∧ y+2∣(x+2)^11) := by
  have ne := center_ne_1023 lt same div
  rintro ⟨left,right⟩
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have large := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  obtain ⟨U,u⟩ := l
  obtain ⟨W,w⟩ := r
  have h : 2*U=2+s*((x+1)*(x+1+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [u,det]
  have k : 2*W=2+s*((x+1)*(x+1-1)) := by
    rw [Nat.add_sub_cancel]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [w,det]
  obtain ⟨up,wp,cp,_⟩ := endpoint_support hx lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset u w gap
  have a : U∣(x+1-1)^10 := by
    rw [u,pow_succ' x 10] at left
    rw [Nat.add_sub_cancel]
    exact Nat.dvd_of_mul_dvd_mul_left hx left
  have b : W∣(x+1+1)^10 := by
    rw [w,pow_succ' (x+2) 10] at right
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+2) right
  have xb := Dividing.Ends.Cube.interval lo cp h k a b
  exact reject_row (by omega) xb h k a b up wp (ok _ (by omega) xb ne)

#print axioms no_elevenths_of_checked
end ErdosWoods.Three.Benelux.Shared
