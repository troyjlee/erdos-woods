import OrdersSweepSums

/-!
# Removing the known unit coefficient from a supplied difference
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}
variable {r z : W.Val (fun _ => 𝓞 K)}


theorem invert (hm : m.Coprime v.resPrime.val) :
    ∃ d : 𝓞 K, ∀ i, T.global i d * T.global i m = 1 := by
  have h : IsCoprime (m:𝓞 K) ((v.resPrime.val^b.n : ℕ) : 𝓞 K) := by
    simpa only [map_natCast] using (hm.pow_right b.n).isCoprime.map (Int.castRingHom (𝓞 K))
  obtain ⟨d,e,hd⟩ := h
  refine ⟨d,fun i => ?_⟩
  have hn : T.global i ((v.resPrime.val^b.n : ℕ) : 𝓞 K) = 0 := by
    unfold Frame.global
    rw [RingHom.comp_apply,modO_eq_zero.mpr dvd_rfl,map_zero]
  simpa only [map_add,map_mul,map_one,hn,mul_zero,add_zero] using congrArg (T.global i) hd

set_option maxHeartbeats 260000 in
theorem cancel {A : BProbe L.series I T.X}
    (hm : m.Coprime v.resPrime.val) (hs : A.Stable)
    (hx : W.Supplies (.full I) A (T.push W r))
    (hy : W.Supplies (.full I) A (T.push W (r + (m:𝓞 K) • z))) :
    W.Supplies (.full I) A (T.push W z) := by
  obtain ⟨d,hd⟩ := invert (T:=T) hm
  have H : T.push W z = (fun i ω => T.global i d *
      ((T.push W (r + (m:𝓞 K) • z) - T.push W r) i ω)) := by
    rw [map_add, add_sub_cancel_left, T.push_smul]
    exact funext fun i => funext fun ω => by rw [← mul_assoc,hd i,one_mul]
  have hDiff : W.Supplies (.full I) A (T.push W (r + (m:𝓞 K) • z) - T.push W r) :=
    World.supplies_full.mpr ((World.supplies_full.mp hy).sub (World.supplies_full.mp hx))
  rw [H]
  exact hDiff.mul_const hs (fun i => T.global i d)

theorem tap_jet {s : Jets.Slot v.resPrime K} {g : Strip b} (hd : g.Ceil h)
    (hr : W.Typed I r) (hr₀ : W.At 0 r) (hr' : W.At (up h) r) :
    W.Supplies (.full I) (T.jet I s j g) (T.push W r) :=
  Frame.supply_exact (T.ceil_jet _ _ _ hd) (World.hasTapMod_of_at hr hr₀ hr' (by simp))

theorem auxiliary {Y : Type} [AddCommGroup Y] (red : 𝓞 K →+ Y)
    (hm : Function.Injective (fun y : Y => m • y))
    (hr : W.At (up t) (fun i w => red (r i w)))
    (hz : W.At (up h) (r + (m:𝓞 K) • z)) (ht : t ≤ h) :
    W.At (up t) (fun i w => red (z i w)) := by
  have hw : W.At (up t) (r + (m:𝓞 K) • z) := hz.cool (by simpa using ht)
  refine (hw.pair hr).of_factors (Eventually.of_forall fun i w w' eq => ?_)
  have he := congrArg red (congrArg Prod.fst eq)
  have hg : red (r i w) = red (r i w') := congrArg Prod.snd eq
  apply hm
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,←nsmul_eq_mul,map_add,
    map_nsmul,hg] at he
  exact add_left_cancel he

#print axioms cancel
#print axioms auxiliary
end ErdosWoods.Comparison.Orders.Tree.Sweep
