import Three.BeneluxRegularQuartic
import Three.BeneluxRegularEvenIndex
import Three.BeneluxRegularSmall
import Three.BeneluxRegularBandA
import Three.BeneluxRegularBandB
import Three.BeneluxRegularBandC
import Three.BeneluxRegularBandD

/-! # A uniform lower bound on the even-parameter recurrence -/
set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Regular

private theorem first_long {R S t k : ℕ} (te : t%2=0) (tp : 512≤t)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) (sp : 1<S)
    (cop : R.Coprime S) (b : pair t 1 k=(R^2,S^2)) : 17≤k := by
  by_contra! h
  have g := (eleventh sp (by omega) cop eq).2.1
  have kp : 3≤k := by
    by_contra! q
    have w := congrArg Prod.fst b
    interval_cases k <;> simp only [pair] at w
    · nlinarith only [w,g,Nat.one_le_pow 6 t (by omega)]
    · nlinarith only [w,g,Nat.pow_le_pow_right (by omega : 0<t) (by decide : 3≤6),
        Nat.mul_le_mul_left (t^2) tp,Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤2),
        (by omega : 0<t)]
    nlinarith only [w,g,Nat.pow_le_pow_right (by omega : 0<t) (by decide : 5≤6),
        Nat.mul_le_mul_left (t^4) tp,Nat.pow_le_pow_right (by omega : 0<t) (by decide : 3≤4),
        Nat.pow_le_pow_right (by omega : 0<t) (by decide : 2≤4),
        Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤4), (by omega : 0<t)]
  have u := congrArg Prod.fst b
  interval_cases k
  · exact at3 tp te u
  · exact at4 tp te u
  · exact at5 tp te u
  · exact at6 tp te u
  · exact at7 tp te u
  · exact at8 (eight_high (by omega) te (.inl rfl) b) te u
  · exact at9 tp te u
  · exact at10 tp te u
  · exact at11 tp te u
  · exact at12 tp te u
  · exact at13 tp te u
  · exact at14 tp te u
  · exact at15 tp te u
  exact at16 tp te u

theorem even_orbit {R S t : ℕ} (tp : 0<t) (te : t%2=0) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    ∃ a k : ℕ, 1≤a ∧ pair t a k=(R^2,S^2) ∧ 17≤k ∧ 2^297≤t^(2*(k-1)+1) ∧
      (a=1 ∨ (a+1=t ∧ t%8=2 ∧ 4∣k ∧ 20≤k ∧ (∀ d : ℕ, d∣2*k+1 → d%8=1 ∨ d%8=7))) := by
  obtain ⟨a,k,ad,b⟩ := reduce (by positivity) (by positivity) tp (cop.pow 2 2) eq
  have kp : 0<k := by
    by_contra! h
    have w := congrArg Prod.snd b
    simp only [show k=0 by omega,pair] at w
    nlinarith
  have sec (e : a+1=t) : t%8=2 ∧ 4∣k ∧ 20≤k ∧ (∀ d : ℕ, d∣2*k+1 → d%8=1 ∨ d%8=7) := by
    obtain ⟨v,o,c,q⟩ := second_even e te eq b
    refine ⟨v,o,?_,c⟩
    rcases q with z|z|z
    · omega
    · subst k
      exact (atM8 (eight_high tp te ad b) te e (congrArg Prod.snd b)).elim
    exact z
  refine ⟨a,k,by omega,b,?_⟩
  have last := ad.imp_right fun e => And.intro e (sec e)
  by_cases h : t<512
  · obtain ⟨p,q⟩ := short_height tp te h ad b kp
    exact ⟨p,q,last⟩
  have p : 17≤k := by
    rcases ad with rfl|e
    · exact first_long te (by omega) eq sp cop b
    have := sec e; omega
  exact ⟨p,(show (2:ℕ)^297≤512^33 by decide).trans
    ((Nat.pow_le_pow_left (by omega : 512≤t) 33).trans (Nat.pow_le_pow_right tp (by omega))),last⟩

#print axioms even_orbit
end ErdosWoods.Three.Benelux.Regular
