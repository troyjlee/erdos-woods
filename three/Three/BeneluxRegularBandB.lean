import Three.BeneluxRegularGap

/-! # Short-index square gap certificates -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta


private def Q9 (t : ℤ) :=
  65536*t^9+32768*t^8+548864*t^7+249856*t^6
   +1508864*t^5+593664*t^4+1499584*t^3+453280*t^2
   +382150*t^1+56475
private def P9 (t : ℤ) :=
  1*t^18+1*t^17+17*t^16+16*t^15
   +120*t^14+105*t^13+455*t^12+364*t^11
   +1001*t^10+715*t^9+1287*t^8+792*t^7
   +924*t^6+462*t^5+330*t^4+120*t^3
   +45*t^2+9*t^1+1

private theorem test9 : gapCheck Q9 65536 (1) 16 512 2493 := by decide +kernel

theorem at9 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 9).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P9 t) (z:=z)
    (by decide) (by decide) (by decide) _ test9 low even
  · unfold Q9;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q9 P9;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q9 P9;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 9).2]
    unfold P9
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q9;gcongr


private def Q10 (t : ℤ) :=
  262144*t^10+131072*t^9+2457600*t^8+1130496*t^7
   +7968768*t^6+3243008*t^5+10362624*t^4+3450496*t^3
   +4571672*t^2+1007852*t^1+298245
private def P10 (t : ℤ) :=
  1*t^20+1*t^19+19*t^18+18*t^17
   +153*t^16+136*t^15+680*t^14+560*t^13
   +1820*t^12+1365*t^11+3003*t^10+2002*t^9
   +3003*t^8+1716*t^7+1716*t^6+792*t^5
   +495*t^4+165*t^3+55*t^2+10*t^1
   +1

private theorem test10 : gapCheck Q10 262144 (1) 128 512 12788 := by decide +kernel

theorem at10 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 10).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P10 t) (z:=z)
    (by decide) (by decide) (by decide) _ test10 low even
  · unfold Q10;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q10 P10;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q10 P10;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 10).2]
    unfold P10
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q10;gcongr


private def Q11 (t : ℤ) :=
  524288*t^11+262144*t^10+5439488*t^9+2523136*t^8
   +20328448*t^7+8484864*t^6+32796160*t^5+11650304*t^4
   +21140016*t^3+5641944*t^2+3653690*t^1+464587
private def P11 (t : ℤ) :=
  1*t^22+1*t^21+21*t^20+20*t^19
   +190*t^18+171*t^17+969*t^16+816*t^15
   +3060*t^14+2380*t^13+6188*t^12+4368*t^11
   +8008*t^10+5005*t^9+6435*t^8+3432*t^7
   +3003*t^6+1287*t^5+715*t^4+220*t^3
   +66*t^2+11*t^1+1

private theorem test11 : gapCheck Q11 524288 (-1) 256 512 40627 := by decide +kernel

theorem at11 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 11).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P11 t) (z:=z)
    (by decide) (by decide) (by decide) _ test11 low even
  · unfold Q11;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q11 P11;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q11 P11;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 11).2]
    unfold P11
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q11;gcongr


private def Q12 (t : ℤ) :=
  4194304*t^12+2097152*t^11+47710208*t^10+22282240*t^9
   +201949184*t^8+85966848*t^7+389869568*t^6+145090560*t^5
   +334922112*t^4+100343488*t^3+102376272*t^2+19842328*t^1
   +4630615
private def P12 (t : ℤ) :=
  1*t^24+1*t^23+23*t^22+22*t^21
   +231*t^20+210*t^19+1330*t^18+1140*t^17
   +4845*t^16+3876*t^15+11628*t^14+8568*t^13
   +18564*t^12+12376*t^11+19448*t^10+11440*t^9
   +12870*t^8+6435*t^7+5005*t^6+2002*t^5
   +1001*t^4+286*t^3+78*t^2+12*t^1
   +1

private theorem test12 : gapCheck Q12 4194304 (1) 64 512 2988 := by decide +kernel

theorem at12 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 12).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P12 t) (z:=z)
    (by decide) (by decide) (by decide) _ test12 low even
  · unfold Q12;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q12 P12;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q12 P12;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 12).2]
    unfold P12
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q12;gcongr

end ErdosWoods.Three.Benelux.Regular
