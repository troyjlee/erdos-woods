import Three.BeneluxRegularGap

/-! # Short-index square gap certificates -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta


private def Q15 (t : ℤ) :=
  67108864*t^15+33554432*t^14+964689920*t^13+457179136*t^12
   +5521276928*t^11+2445017088*t^10+15998582784*t^9+6481412096*t^8
   +24634529792*t^7+8825695232*t^6+19259358464*t^5+5741876608*t^4
   +6523724912*t^3+1416606168*t^2+616503742*t^1+60466325
private def P15 (t : ℤ) :=
  1*t^30+1*t^29+29*t^28+28*t^27
   +378*t^26+351*t^25+2925*t^24+2600*t^23
   +14950*t^22+12650*t^21+53130*t^20+42504*t^19
   +134596*t^18+100947*t^17+245157*t^16+170544*t^15
   +319770*t^14+203490*t^13+293930*t^12+167960*t^11
   +184756*t^10+92378*t^9+75582*t^8+31824*t^7
   +18564*t^6+6188*t^5+2380*t^4+560*t^3
   +120*t^2+15*t^1+1

private theorem test15 : gapCheck Q15 67108864 (-1) 4096 512 3293856 := by decide +kernel

theorem at15 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 15).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P15 t) (z:=z)
    (by decide) (by decide) (by decide) _ test15 low even
  · unfold Q15;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q15 P15;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q15 P15;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 15).2]
    unfold P15
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q15;gcongr


private def Q16 (t : ℤ) :=
  2147483648*t^16+1073741824*t^15+33017561088*t^14+15703474176*t^13
   +205403455488*t^12+91796537344*t^11+662060400640*t^10+273163485184*t^9
   +1174581477376*t^8+435477643264*t^7+1121725882368*t^6+357121929216*t^5
   +519245475328*t^4+129975937792*t^3+89481160128*t^2+13997645216*t^1
   +2345903075
private def P16 (t : ℤ) :=
  1*t^32+1*t^31+31*t^30+30*t^29
   +435*t^28+406*t^27+3654*t^26+3276*t^25
   +20475*t^24+17550*t^23+80730*t^22+65780*t^21
   +230230*t^20+177100*t^19+480700*t^18+346104*t^17
   +735471*t^16+490314*t^15+817190*t^14+497420*t^13
   +646646*t^12+352716*t^11+352716*t^10+167960*t^9
   +125970*t^8+50388*t^7+27132*t^6+8568*t^5
   +3060*t^4+680*t^3+136*t^2+16*t^1
   +1

private theorem test16 : gapCheck Q16 2147483648 (1) 2048 512 1404798 := by decide +kernel

theorem at16 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 16).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P16 t) (z:=z)
    (by decide) (by decide) (by decide) _ test16 low even
  · unfold Q16;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q16 P16;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q16 P16;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 16).2]
    unfold P16
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q16;gcongr

end ErdosWoods.Three.Benelux.Regular
