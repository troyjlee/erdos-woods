import Three.Arithmetic.Old
import P.M26061

/-!
# Extracting a geometric lift before normalizing the comparison

We initially retain the published uniform bound for t in project 11.
The precision Q and the local scale m enter independently here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w357961.w903466
open w403962.w816080 (w444176 w374670 w900112 w193822 w062109 w826137
  w564372 v235887)

variable {A : v746865} {d : v622112 A}


open w357961.w075803 E.w969710
open w403962.w816080 (w062365 w942212)

def LiftExists (n Q : ℕ) (J : ℝ) : Prop :=
  ∃ (A : v746865) (d : v622112 A) (K : w444176 d n), K.w141924 ∧ K.Q = Q ∧ K.J = J

theorem lift_of_pre {n b C Q : ℕ} {t : ℝ} {S : w403962.w361980 d n}
    (h : w062365 S b C J t Q) : LiftExists n Q J :=
  ⟨A,d,w942212 S b J t Q,⟨h.w322204,h.w566949,h.w445529,h.w824416⟩,rfl,rfl⟩

theorem pre_two {Q : ℕ} {t : ℝ} (hq : 100 ≤ Q) (ht : (Q:ℝ)^200 ≤ t)
    (pow : t^(v533259 2 * 530) ≤ J)
    (log : 5*(2*Real.log J + 4)^2 ≤ Real.sqrt t) :
    LiftExists 2 Q J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  have hT : 10^6*((w403962.w847092 2000 2:ℝ)+1)^3 ≤ t := by
    have q : (100:ℝ) ≤ Q := by exact_mod_cast hq
    refine le_trans ?_ ((pow_le_pow_left₀ (by norm_num) q 200).trans ht)
    norm_num [w403962.w847092]
  have pos : 0 < (2:ℕ) := by decide
  have h := w479996 hT pow (w859533 pos hT pow log)
  have hq' : 2 ≤ Q := by omega
  obtain ⟨bounds,size⟩ := w403962.w816080.w595403 h hq hq' ht
  obtain ⟨S,num,params,sizes⟩ := w213048 @w323943 d
    (w403962.w233010.w619976.w196616 d) 2 J t _ pos hT pow log bounds size
  exact lift_of_pre (S:=S) ⟨num,params,hq,pos,hq',ht,sizes⟩

theorem uniform_lift (hu : 1 ≤ u) (high : w257939 2 u ≤ J) :
    LiftExists 2 (rate u) J := by
  have hq : 100 ≤ rate u := Nat.le_mul_of_pos_right _ (pow_pos hu _)
  have q : (100:ℝ) ≤ rate u := by exact_mod_cast hq
  have lim : (((rate u:ℝ)^200) * 3^(100*2^2))^(v533259 2*530) ≤ J := by
    simpa only [rate,w257939,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using high
  obtain ⟨t,ht,pow,log⟩ :=
    w724269 2 ((rate u:ℝ)^200) J (by decide) (one_le_pow₀ (by linarith)) lim
  exact pre_two hq ht pow log

theorem compare (h : LiftExists T.n (rate u) J)
    (hk : Bounded T s k) (ha : OriginBound T a₀)
    (hm : 1 ≤ m) (hu : k ≤ u) (pay : k^5*m ≤ u^6) (budget : (rate u)^12 ≤ D) :
    Volume.Comparison T a₀ (.ofOld s) m D J := by
  obtain ⟨A,d,K,hK,hr,rfl⟩ := h
  exact from_lift K hK hk ha hm hu pay hr (by rwa [hr])

#print axioms uniform_lift
#print axioms compare
end ErdosWoods.Three.Arithmetic
