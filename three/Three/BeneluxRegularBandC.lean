import Three.BeneluxRegularGap

/-! # Short-index square gap certificates -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta


private def Q13 (t : ℤ) :=
  8388608*t^13+4194304*t^12+103809024*t^11+48758784*t^10
   +490930176*t^9+212303872*t^8+1104994304*t^7+425938944*t^6
   +1194582784*t^5+387091840*t^4+542992800*t^3+129955760*t^2
   +67720270*t^1+7435355
private def P13 (t : ℤ) :=
  1*t^26+1*t^25+25*t^24+24*t^23
   +276*t^22+253*t^21+1771*t^20+1540*t^19
   +7315*t^18+5985*t^17+20349*t^16+15504*t^15
   +38760*t^14+27132*t^13+50388*t^12+31824*t^11
   +43758*t^10+24310*t^9+24310*t^8+11440*t^7
   +8008*t^6+3003*t^5+1365*t^4+364*t^3
   +91*t^2+13*t^1+1

private theorem test13 : gapCheck Q13 8388608 (1) 512 512 187377 := by decide +kernel

theorem at13 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 13).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P13 t) (z:=z)
    (by decide) (by decide) (by decide) _ test13 low even
  · unfold Q13;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q13 P13;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q13 P13;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 13).2]
    unfold P13
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q13;gcongr


private def Q14 (t : ℤ) :=
  33554432*t^14+16777216*t^13+448790528*t^12+211812352*t^11
   +2345402368*t^10+1027473408*t^9+6035570688*t^8+2391490560*t^7
   +7897287680*t^6+2709091840*t^5+4851348096*t^4+1322570944*t^3
   +1089891256*t^2+188480044*t^1+37370791
private def P14 (t : ℤ) :=
  1*t^28+1*t^27+27*t^26+26*t^25
   +325*t^24+300*t^23+2300*t^22+2024*t^21
   +10626*t^20+8855*t^19+33649*t^18+26334*t^17
   +74613*t^16+54264*t^15+116280*t^14+77520*t^13
   +125970*t^12+75582*t^11+92378*t^10+48620*t^9
   +43758*t^8+19448*t^7+12376*t^6+4368*t^5
   +1820*t^4+455*t^3+105*t^2+14*t^1
   +1

private theorem test14 : gapCheckWith (fun t => t==22300) Q14 33554432 (1) 2048 512 983486 := by decide +kernel

theorem at14 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 14).1=z^2) : False := by
  have skip : ¬(t==22300) := by
    intro e
    have h := congrArg (fun n => Nat.sqrt n ^ 2) sq
    rw [show (z^2).sqrt=z by simp,←sq,beq_iff_eq.mp e] at h
    exact (by decide +kernel : ((pair 22300 1 14).1.sqrt)^2 ≠ (pair 22300 1 14).1) h
  apply gap_reject_with _ _ _ _ _ _ _ (P:=P14 t) (z:=z)
    (by decide) (by decide) (by decide) _ test14 low even skip
  · unfold Q14;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q14 P14;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q14 P14;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 14).2]
    unfold P14
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q14;gcongr

end ErdosWoods.Three.Benelux.Regular
