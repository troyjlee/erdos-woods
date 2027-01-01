import Match.MixedBounds

/-! # Charging the whole selected factor against the simple layer -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Mixed
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Finset Real
open ConcentratedSupport
open private log_budget from Match.HighCost

variable {x y s : ℕ}

private theorem inequalities {u v g a : ℕ} (up : 0<u) (uv : u≤v)
    (full : a=if 10*u≤v then u else 0) (paid : 2*a≤g)
    (step : u<v → 1≤g) :
    let f := if v=1 then 1 else 0
    2+a ≤ u+f+g ∧
    5+6*a ≤ 2*u+3*f+2*g+min (v-1) 5 ∧
    9+12*a ≤ 4*u+5*f+4*g+min (v-1) 9 := by
  dsimp
  split_ifs at * <;> omega

theorem selected_costs (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    let X := x+1
    let Y := y+1
    let P := log (highPart X Y)
    let S := log (singlePart Y)
    let r := log (rad X)
    2*r+P ≤ log X+S+log s ∧
    5*r+6*P ≤ 2*log X+3*S+2*log s+allRepeated 5 Y ∧
    9*r+12*P ≤ 4*log X+5*S+4*log s+allRepeated 9 Y := by
  obtain ⟨t,lo,gt,pay,_⟩ := high_data lt same div
  have hx := (gap_floor lt same div gap).1
  have eq := Nat.eq_of_mul_eq_mul_left (show 0<x*(x+1)*(x+2) by positivity) (gt.symm.trans gap)
  subst t
  let X := x+1
  let Y := y+1
  let P := highPart X Y
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have pp : 0<P := highPart_pos _ _
  have sp : 0<s-2 := by omega
  have supp : X.primeFactors = Y.primeFactors := same 1 (by decide)
  obtain ⟨V,hV⟩ := (show X∣Y from div 1 (by decide))
  have vp := Nat.pos_of_mul_pos_left (hV ▸ yp : 0<X*V)
  have loc (p : ℕ) (hit : p ∈ X.primeFactors) :
      let f := if Y.factorization p=1 then log p else 0
      let U := (X.factorization p:ℝ)*log p
      let H := (P.factorization p:ℝ)*log p
      let G := ((s-2).factorization p:ℝ)*log p
      2*log p+H ≤ U+f+G ∧
      5*log p+6*H ≤ 2*U+3*f+2*G+(min (Y.factorization p-1) 5:ℕ)*log p ∧
      9*log p+12*H ≤ 4*U+5*f+4*G+(min (Y.factorization p-1) 9:ℕ)*log p := by
    obtain ⟨pr,dx,_⟩ := Nat.mem_primeFactors.mp hit
    have e : Y.factorization p = X.factorization p + V.factorization p := by
      rw [hV,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    have paid := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 pp.ne') sp.ne').mpr pay p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at paid
    have step (h : X.factorization p < Y.factorization p) : 1≤(s-2).factorization p := by
      apply pr.factorization_pos_of_dvd sp.ne'
      have dv := Nat.dvd_of_factorization_pos (by omega : V.factorization p≠0)
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv 2)).mpr
      rw [Excess.form lt hV (by omega) gap]
      exact dvd_mul_of_dvd_right (dvd_pow dx (by decide : 2≠0)) _
    have l := inequalities (pr.factorization_pos_of_dvd xp.ne' dx) (by omega)
      (highPart_factorization X Y p) paid step
    have nn := log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p)
    dsimp only at l ⊢
    rcases l with ⟨a,b,c⟩
    have scale {j k : ℕ} (h : j≤k) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α:=ℝ)).mpr h) nn
    have aa := scale a
    have bb := scale b
    have cc := scale c
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat,add_mul,mul_assoc,ite_mul,one_mul,zero_mul] at aa bb cc
    exact ⟨aa,bb,cc⟩
  have a := sum_le_sum fun p hp => (loc p hp).1
  have b := sum_le_sum fun p hp => (loc p hp).2.1
  have c := sum_le_sum fun p hp => (loc p hp).2.2
  have l := (log_budget sp X).trans (log_le_log (by exact_mod_cast sp)
    (show (↑(s-2:ℕ):ℝ)≤s by exact_mod_cast Nat.sub_le s 2))
  have sn := log_singlePart Y
  rw [←supp] at sn
  have se : log P = ∑ p∈X.primeFactors, (P.factorization p:ℝ)*log p := by
    rw [log_sum pp]
    apply sum_subset (Nat.primeFactors_mono (highPart_dvd X Y) xp.ne')
    intro p _ miss
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at miss
    simp [P,miss]
  have z (k : ℕ) : allRepeated k Y =
      ∑ p∈X.primeFactors, (min (Y.factorization p-1) k:ℕ)*log p := by rw [supp];rfl
  simp only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X,←sn,←se,←z] at a b c
  exact ⟨a.trans (add_le_add le_rfl l),
    b.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num))) le_rfl),
    c.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num))) le_rfl)⟩

end ErdosWoods.Three.Mixed
