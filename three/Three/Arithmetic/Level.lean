import Three.Arithmetic.Prelift
import Three.Residue.Sizes

/-!
# From the two residue intervals to the first lift

Specialize the prime construction of Project 11, P.M77876, to b = 190
and C = 1141. Here we still impose the stronger sufficient condition
t^2200 ≤ J, and use the original height tolerance for every weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.E.w790156
open w357961.w903466 w357961.w075803 w357961.w075803.w700974
open w403962.w816080 (w062365 w799146 w595403)
variable {A : v746865} {d : v622112 A} {J t : ℝ} {Q : ℕ}


/-- The residue theorem is an explicit, separate input to this step. -/
def Approximation : Prop :=
  ∀ {A : v746865} (d : v622112 A), d.w339979 2000 →
    ∀ {J t : ℝ}, Residue.Sizes J t → Residue.Result d J t

theorem coarse_parameters (r : Residue.Sizes J t) (room : t^2200 ≤ J) :
    w403962.w799988 2 190 1141 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) r.huge
  refine ⟨r.logJ,(show (20:ℝ) ≤ t by linarith).trans r.tJ,by decide,
    ⟨?_,?_,?_⟩,r.height,room⟩
  · push_cast; linarith
  · push_cast; linarith
  · exact ht.trans (le_self_pow₀ r.one (by decide))

theorem sizes_to_level (hc : d.w339979 2000) (r : Residue.Sizes J t)
    (room : t^2200 ≤ J) (input : Residue.Result d J t)
    (hq : 100 ≤ Q) (prec : (Q:ℝ)^200 ≤ t) :
    ∃ S : w403962.w361980 d 2, w062365 S 190 1141 J t Q := by
  have basic := coarse_parameters r room
  have ht : 20 ≤ t := le_trans (by norm_num) r.huge
  have hq' : 2 ≤ Q := by omega
  obtain ⟨bounds,count⟩ := w595403 basic hq hq' prec
  have small : 3*w790156.v066965 t < 1-1/2 := by
    have h : w790156.v066965 t ≤ (20:ℝ)⁻¹^2 :=
      pow_le_pow_left₀ (by have := r.pos; positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  have hJ : 2 ≤ J := le_trans (by linarith) r.tJ
  have power := (pow_le_pow_right₀ r.one (by decide : 190 ≤ 1141)).trans r.height
  obtain ⟨ζ,ζ',localLift,exactLift⟩ := w381021 (θ:=1/2) le_rfl (by norm_num) (by decide : 3 ≤ 190)
    (by linarith : 3 ≤ t) small power hJ input
  obtain ⟨S,num,sizes,e,_⟩ := w178017.w225716 (w403962.w017515 w403962.w071703)
    (w178017.w511461 w178017.w997364) (w178017.w810696 w403962.w829716)
    w178017.w619912 w178017.w533961.w093682
    ⟨190,1141,2000,J,t,hc,basic,ζ,ζ',localLift,exactLift⟩ (w799146 J t Q) bounds count
  refine ⟨S,num,?_,hq,by decide,hq',prec,sizes⟩
  change S.w888671 = 2000 at e
  rw [e]; exact basic

theorem coarse_lift (approx : Approximation) (r : Residue.Sizes J t)
    (room : t^2200 ≤ J) (hq : 100 ≤ Q) (prec : (Q:ℝ)^200 ≤ t) :
    LiftExists 2 Q J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  have hc := w403962.w233010.w619976.w196616 d
  obtain ⟨S,h⟩ := sizes_to_level hc r room (approx d hc r) hq prec
  exact lift_of_pre h

#print axioms coarse_lift
end ErdosWoods.Three.Arithmetic
