import Three.BeneluxRegularGap

/-! # Short-index square gap certificates -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta


private def Q3 (t : ℤ) :=
  16*t^3+8*t^2+38*t^1+13
private def P3 (t : ℤ) :=
  1*t^6+1*t^5+5*t^4+4*t^3
   +6*t^2+3*t^1+1

private theorem test3 : gapCheck Q3 16 (-1) 1 512 8 := by decide +kernel

theorem at3 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 3).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P3 t) (z:=z)
    (by decide) (by decide) (by decide) _ test3 low even
  · unfold Q3;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q3 P3;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q3 P3;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 3).2]
    unfold P3
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q3;gcongr


private def Q4 (t : ℤ) :=
  128*t^4+64*t^3+432*t^2+168*t^1
   +147
private def P4 (t : ℤ) :=
  1*t^8+1*t^7+7*t^6+6*t^5
   +15*t^4+10*t^3+10*t^2+4*t^1
   +1

private theorem test4 : gapCheck Q4 128 (-1) 1 512 2 := by decide +kernel

theorem at4 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 4).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P4 t) (z:=z)
    (by decide) (by decide) (by decide) _ test4 low even
  · unfold Q4;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q4 P4;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q4 P4;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 4).2]
    unfold P4
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q4;gcongr


private def Q5 (t : ℤ) :=
  256*t^5+128*t^4+1120*t^3+464*t^2
   +902*t^1+207
private def P5 (t : ℤ) :=
  1*t^10+1*t^9+9*t^8+8*t^7
   +28*t^6+21*t^5+35*t^4+20*t^3
   +15*t^2+5*t^1+1

private theorem test5 : gapCheck Q5 256 (1) 1 512 20 := by decide +kernel

theorem at5 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 5).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P5 t) (z:=z)
    (by decide) (by decide) (by decide) _ test5 low even
  · unfold Q5;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q5 P5;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q5 P5;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 5).2]
    unfold P5
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q5;gcongr


private def Q6 (t : ℤ) :=
  1024*t^6+512*t^5+5504*t^4+2368*t^3
   +7064*t^2+2172*t^1+1215
private def P6 (t : ℤ) :=
  1*t^12+1*t^11+11*t^10+10*t^9
   +45*t^8+36*t^7+84*t^6+56*t^5
   +70*t^4+35*t^3+21*t^2+6*t^1
   +1

private theorem test6 : gapCheck Q6 1024 (1) 1 512 110 := by decide +kernel

theorem at6 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 6).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P6 t) (z:=z)
    (by decide) (by decide) (by decide) _ test6 low even
  · unfold Q6;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q6 P6;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q6 P6;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 6).2]
    unfold P6
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q6;gcongr


private def Q7 (t : ℤ) :=
  2048*t^7+1024*t^6+13056*t^5+5760*t^4
   +23088*t^3+8056*t^2+9646*t^1+1765
private def P7 (t : ℤ) :=
  1*t^14+1*t^13+13*t^12+12*t^11
   +66*t^10+55*t^9+165*t^8+120*t^7
   +210*t^6+126*t^5+126*t^4+56*t^3
   +28*t^2+7*t^1+1

private theorem test7 : gapCheck Q7 2048 (-1) 1 512 309 := by decide +kernel

theorem at7 {t z : ℕ} (low : 512≤t) (even : t%2=0)
    (sq : (pair t 1 7).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P7 t) (z:=z)
    (by decide) (by decide) (by decide) _ test7 low even
  · unfold Q7;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    rw [r];unfold Q7 P7;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+512 := ⟨t-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q7 P7;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 7).2]
    unfold P7
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q7;gcongr


private def Q8 (t : ℤ) :=
  32768*t^8+16384*t^7+241664*t^6+108544*t^5
   +545536*t^4+204672*t^3+380384*t^2+97744*t^1
   +36739
private def P8 (t : ℤ) :=
  1*t^16+1*t^15+15*t^14+14*t^13
   +91*t^12+78*t^11+286*t^10+220*t^9
   +495*t^8+330*t^7+462*t^6+252*t^5
   +210*t^4+84*t^3+36*t^2+8*t^1
   +1

private theorem test8 : gapCheck Q8 32768 (-1) 1 4096 6 := by decide +kernel

theorem at8 {t z : ℕ} (low : 4096≤t) (even : t%2=0)
    (sq : (pair t 1 8).1=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=P8 t) (z:=z)
    (by decide) (by decide) (by decide) _ test8 low even
  · unfold Q8;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+4096 := ⟨t-4096,by omega,by omega⟩
    rw [r];unfold Q8 P8;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+4096 := ⟨t-4096,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q8 P8;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t 1 8).2]
    unfold P8
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold Q8;gcongr


private def QM8 (t : ℤ) :=
  32768*t^8-16384*t^7+241664*t^6-108544*t^5
   +545536*t^4-204672*t^3+380384*t^2-97744*t^1
   +36739
private def PM8 (t : ℤ) :=
  1*t^16-1*t^15+15*t^14-14*t^13
   +91*t^12-78*t^11+286*t^10-220*t^9
   +495*t^8-330*t^7+462*t^6-252*t^5
   +210*t^4-84*t^3+36*t^2-8*t^1
   +1

private theorem testM8 : gapCheck QM8 32768 (1) 1 4096 7 := by decide +kernel

theorem atM8 {t z : ℕ} (low : 4096≤t) (even : t%2=0)
    {a : ℕ} (e : a+1=t) (sq : (pair t a 8).2=z^2) : False := by
  apply gap_reject _ _ _ _ _ _ (P:=PM8 t) (z:=z)
    (by decide) (by decide) (by decide) _ testM8 low even
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+4096 := ⟨t-4096,by omega,by omega⟩
    rw [r];unfold QM8;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+4096 := ⟨t-4096,by omega,by omega⟩
    rw [r];unfold QM8 PM8;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+4096 := ⟨t-4096,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold QM8 PM8;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula t a 8).1]
    subst t;push_cast;unfold PM8
    simp only [U,Nat.cast_one]
    ring
  intro x y eq;unfold QM8;gcongr

end ErdosWoods.Three.Benelux.Regular
