import Three.BeneluxRegularGap

/-! # The gap at index eleven for odd parameters -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta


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

private theorem test : gapCheck (fun v => Q11 (v+1)) 524288 (-1) 256 512 36000 := by
  decide +kernel

private theorem small : ∀ i : Fin 256,
    let m := (pair (2*i.val+1) 1 11).1
    m.sqrt^2 ≠ m := by decide +kernel

theorem eleven_odd {t R : ℕ} (odd : t%2=1) (sq : (pair t 1 11).1=R^2) : False := by
  by_cases v : t≤512
  · have h := small ⟨t/2,by omega⟩
    dsimp only at h
    rw [show 2*(t/2)+1=t by omega,sq] at h
    exact h (by simp)
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℕ, 512≤x ∧ t=x+1 := ⟨t-1,by omega,by omega⟩
  apply gap_reject _ _ _ _ _ _ (P:=P11 ((x:ℤ)+1)) (z:=R)
    (by decide) (by decide) (by decide) _ test hx (by omega)
  · unfold Q11;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (x:ℤ)=u+512 := ⟨x-512,by omega,by omega⟩
    rw [r];unfold Q11 P11;ring_nf;positivity
  · obtain ⟨u,h,r⟩ : ∃ u : ℤ, 0≤u ∧ (x:ℤ)=u+512 := ⟨x-512,by omega,by omega⟩
    apply sub_pos.mp
    rw [r];unfold Q11 P11;ring_nf;positivity
  · rw [←Nat.cast_pow,←sq,(pair_formula (x+1) 1 11).2]
    unfold P11
    simp only [U,Nat.cast_one,Nat.cast_add]
    ring
  intro x y eq;unfold Q11;gcongr

#print axioms eleven_odd
end ErdosWoods.Three.Benelux.Regular
