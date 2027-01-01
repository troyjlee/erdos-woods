import Match.MixedLayers

/-! # The simple and double neutral layers
Two accounting identities keep a prime of the quotient from being
counted as a neutral double. All logarithms are natural. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ErdosWoods.Three.Mixed
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Finset Real
open ConcentratedSupport
open private log_budget from Match.HighCost

private theorem local_counts {u v g : ℕ} (a : 0<u) (b : u≤v)
    (d : min (v-u) 2 ≤ g) :
    let one := if v=1 then 1 else 0
    let step := if u=1 ∧ v=2 then 1 else 0
    let two := if u=2 ∧ v=2 then 1 else 0
    let mark := min (v-1) 2
    4 ≤ 2*u+2*one+g+step ∧
    3 ≤ u+2*one+step+mark ∧
    3 ≤ u+2*one+two+g+step ∧
    2 ≤ 2*one+two+step+mark := by
  dsimp
  split_ifs <;> omega

variable {x y s : ℕ}

theorem counts (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    let X := x+1
    let Y := y+1
    let r := log (rad X)
    let a := log (singlePart Y)
    let b := log (matchedLayer X Y 2 2)
    let t := log (matchedLayer X Y 1 2)
    let z := allRepeated 2 Y
    4*r ≤ 2*log X+2*a+log s+t ∧ 3*r ≤ log X+2*a+t+z ∧
    3*r ≤ log X+2*a+b+log s+t ∧ 2*r ≤ 2*a+b+t+z := by
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have sp : 0<s-2 := by have := (gap_floor lt same div gap).2;omega
  have supp : X.primeFactors = Y.primeFactors := same 1 (by decide)
  obtain ⟨V,hV⟩ := (show X∣Y from div 1 (by decide))
  have vp := Nat.pos_of_mul_pos_left (hV ▸ yp : 0<X*V)
  have loc (p : ℕ) (hit : p ∈ X.primeFactors) :
      let a : ℝ := if Y.factorization p=1 then log p else 0
      let b : ℝ := if X.factorization p=2 ∧ Y.factorization p=2 then log p else 0
      let t : ℝ := if X.factorization p=1 ∧ Y.factorization p=2 then log p else 0
      let z := (min (Y.factorization p-1) 2:ℕ)*log p
      let U := (X.factorization p:ℝ)*log p
      let G := ((s-2).factorization p:ℝ)*log p
      4*log p ≤ 2*U+2*a+G+t ∧ 3*log p ≤ U+2*a+t+z ∧
      3*log p ≤ U+2*a+b+G+t ∧ 2*log p ≤ 2*a+b+t+z := by
    obtain ⟨pr,dx,_⟩ := Nat.mem_primeFactors.mp hit
    have e : Y.factorization p = X.factorization p + V.factorization p := by
      rw [hV,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    let k := min (Y.factorization p-X.factorization p) 2
    have dk : p^k ∣ s-2 := by
      have dv := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (show k≤V.factorization p by
        unfold k;omega)
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv 2)).mpr
      rw [Excess.form lt hV (by omega) gap]
      exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow p (min_le_right _ _)).trans
        (pow_dvd_pow_of_dvd dx _)) _
    have l := local_counts (pr.factorization_pos_of_dvd xp.ne' dx)
      (show X.factorization p≤Y.factorization p by omega)
      ((pr.pow_dvd_iff_le_factorization sp.ne').mp dk)
    have nn := log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p)
    dsimp only at l ⊢
    rcases l with ⟨a,b,c,d⟩
    have scale {j k : ℕ} (h : j≤k) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α:=ℝ)).mpr h) nn
    have aa := scale a
    have bb := scale b
    have cc := scale c
    have dd := scale d
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat,add_mul,mul_assoc,ite_mul,one_mul,zero_mul] at aa bb cc dd
    exact ⟨aa,bb,cc,dd⟩
  have a := sum_le_sum fun p hp => (loc p hp).1
  have b := sum_le_sum fun p hp => (loc p hp).2.1
  have c := sum_le_sum fun p hp => (loc p hp).2.2.1
  have d := sum_le_sum fun p hp => (loc p hp).2.2.2
  have l := (log_budget sp X).trans (log_le_log
    (by exact_mod_cast sp) (show (↑(s-2:ℕ):ℝ)≤s by exact_mod_cast Nat.sub_le s 2))
  have sn := log_singlePart Y
  rw [←supp] at sn
  simp only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X,←sn,
    ←log_layer X Y 1 2,←log_layer X Y 2 2] at a b c d
  change 4*log (rad X) ≤ 2*log X+2*log (singlePart Y)+log s+log (matchedLayer X Y 1 2) ∧ _
  have z : allRepeated 2 Y =
      ∑ p∈X.primeFactors, (min (Y.factorization p-1) 2:ℕ)*log p := by
    rw [supp];rfl
  rw [←z] at b d
  exact ⟨a.trans (add_le_add (add_le_add le_rfl l) le_rfl),b,
    c.trans (add_le_add (add_le_add le_rfl l) le_rfl),d⟩

end ErdosWoods.Three.Mixed
