import Match.MixedNeutral

/-! # Saving a factor of two in the shifted gap at odd starts -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Mixed
open Benelux ConcentratedSupport Real
variable {x y s : ℕ}

theorem even_gap_dvd (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (odd : ¬2∣y) :
    2*highPart (x+1) (y+1)^2*matchedLayer (x+1) (y+1) 1 2 ∣ s-2 := by
  let X := x+1
  let Y := y+1
  let P := highPart X Y
  let T := matchedLayer X Y 1 2
  obtain ⟨hx,lo⟩ := gap_floor lt same div gap
  have eq : x.primeFactors=y.primeFactors := same 0 (by decide)
  have ox : ¬2∣x := by
    intro hit
    exact odd (Nat.dvd_of_mem_primeFactors (eq.subset
      (Nat.prime_two.mem_primeFactors hit (by omega))))
  have mod := odd_pair_mod_eight (by omega) (by omega) eq (same 2 (by decide))
  have nt : ¬2∣T := by
    have supp : T.primeFactors =
        X.primeFactors.filter (fun r => X.factorization r=1 ∧ Y.factorization r=2) :=
      Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
    intro ht
    have mem := Nat.prime_two.mem_primeFactors ht (pos X Y 1 2).ne'
    rw [supp] at mem
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp mem
    have four : 4∣Y := (Nat.prime_two.pow_dvd_iff_le_factorization (by unfold Y;omega : Y≠0)).mpr
      (show 2≤Y.factorization 2 by omega)
    have hit : 2≤X.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by unfold X;omega : X≠0)).mp
        (by unfold X;unfold Y at four;omega : 2^2∣X)
    omega
  obtain ⟨V,v⟩ := div 1 (by decide)
  have u := Excess.form lt v (by omega) gap
  have dx : 2∣(x+1)^2 := dvd_pow (by omega) (by decide : 2≠0)
  have ds : 2∣s*(x+1)^2 := dvd_mul_of_dvd_right dx _
  have vs : P^2∣V := by
    have paid : X*P^9∣Y := highPart_ninth (by unfold X;omega) (by unfold Y;omega) (div 1 (by decide))
    change (x+1)*P^9∣y+1 at paid
    rw [v] at paid
    exact (Nat.pow_dvd_pow P (by decide : 2≤9)).trans
      (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+1) paid)
  have large : 2*P^2 ∣ s-2 := by
    apply (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left 2 vs)).mpr
    rw [u]
    exact Nat.mul_dvd_mul (by omega : 2∣s) (pow_dvd_pow_of_dvd (highPart_dvd X Y) 2)
  obtain ⟨z,ez⟩ := large
  have paid : P^2*T∣s-2 := gap_dvd lt same div gap
  rw [ez,mul_assoc,mul_comm 2 _,mul_assoc] at paid
  have tp := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (highPart_pos X Y)) paid
  have dz := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : T%2=1))).dvd_of_dvd_mul_right tp
  rw [ez]
  exact Nat.mul_dvd_mul_left _ dz

end ErdosWoods.Three.Mixed
