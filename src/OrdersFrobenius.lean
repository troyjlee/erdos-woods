import OrdersScaled
import OrdersFrames
import OAI.NumberTheory.Beal.JetBounds.Frobenius

/-!
# Frobenius transport for a mark of arbitrary order

The second-order transmission in `JetBounds.Frobenius` has a
higher-order version because the source is killed by the corresponding
power of its slot parameter. We use the general kernel lemma and pay
one threshold for each order.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]

theorem twist_layer (T : Frame L.series P b) (hu : v.abv (discr K) = 1)
    (hb : 1 ≤ b.shifts) (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : 2*j ≤ b.n)
    {g : Strip b} (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Jets.Slot v.resPrime K := (1,emb v (twist v τ))
  let r : Jets.Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta r) = threshold v.resPrime 1 := by
    have hn : ‖P.ev s (P.eta r)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w,hn,cp_norm_p,log_inv,neg_neg]
    rfl
  have hne : P.ev s (P.eta r ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s,r]))
  change T.jet I s 1 g ≤ T.jet I r j g
  rw [Jet.kernel T I (s:=r) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le I s 1 g, ?_⟩
  rw [T.one_scalar I (s:=s) hb hne,P.w_pow,hw,Strip.tilt_eq_bot low,Frame.jet_bot]

def Sends (L : ScaledModel v κ) (W : World L.series) (c : Cut) (τ : Gal(K/ℚ))
    (D : Band) (j : ℕ) (t : ℝ) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∀ {P : Prism v.resPrime K} {b : Budget v.resPrime} (T : Frame L.series P b),
    Ready T → 1 ≤ b.shifts → 2*j ≤ b.n →
    ∀ g : Strip b, g.Wants (freq v κ 0) D t →
    W.Supplies c (T.jet c.J (0,emb v τ) j g) (T.push W x)

variable [Profiles]

theorem delivers {x : W.Val (fun _ => 𝓞 K)} {j : ℕ} {a : ℝ} {f : ℝ → ℝ}
    {τ : Gal(K/ℚ)} (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Profile.Window 0 f) (ha : 0 ≤ a) (ht : a ≤ t)
    (height : ∀ z, 0 < z → z * (f z - a) ≤ κ * (j * log v.resPrime.val))
    (range : ∀ z, 0 < z → f (v.resPrime.val * z) ≤ D.up a t z)
    (hx : Sends L W c τ D j t x) (hc : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f ((twist v τ)⁻¹ • x) := by
  obtain ⟨Q,hQ⟩ := Jet.arithmetic_prism v
  have hw := hf.dilate (freq_pos (v:=v) (m:=1) hk)
  obtain ⟨M,hM⟩ := hw.bdd
  obtain ⟨_,u,hp,hu',hband⟩ := hw.band.compactRange
  obtain ⟨b,T,hT,hE,hs,hj⟩ := available hQ L hk (u*M) 1 (2*j)
  let g := Strip.clip b _ hw
  have hg (z : ℝ) (hz : 0 < z) : g z = f (freq v κ 1 * z) := by
    refine Strip.clip_of_low hz ?_
    by_cases he : f (freq v κ 1 * z) = 0
    · rw [he,mul_zero]; exact b.pos.le
    exact (mul_le_mul (hband ⟨hz,he⟩).2 (hM _ hz) (hw.le hz) (hp.trans hu').le).trans hE
  let B := D.scale _ (inv_pos.mpr hk)
  have mem (z : ℝ) : z ∈ B ↔ κ*z ∈ D := by
    rw [Band.mem_scale,div_inv_eq_mul,mul_comm]
  have hg' (z : ℝ) (hz : 0 < z) : g z ≤ D.up a t (κ*z) := by
    rw [hg _ hz,←freq_step,freq_zero]
    exact range _ (mul_pos hk hz)
  have demand : (g.cut B).Wants (freq v κ 0) D t := by
    rw [freq_zero]
    refine ⟨fun z hz => ?_, fun z _ hf' => g.cut_on B (mt (mem z).mp hf')⟩
    by_cases hz' : z ∈ B
    · rw [g.cut_of_mem hz']
      exact (hg' z hz).trans_eq (by rw [D.up_of_mem _ _ ((mem z).mp hz'),max_eq_right ht])
    rw [g.cut_on B hz']
    exact ha.trans ht
  have hgcut : (g.cut B).cool a = g.cool a := by
    refine Strip.ext_pos fun z hz => ?_
    rw [Strip.cool_apply _ ha,Strip.cool_apply _ ha]
    by_cases hz' : z ∈ B
    · rw [g.cut_of_mem hz']
    have hu'' := hg' z hz
    rw [D.up_of_notMem _ _ (mt (mem z).mpr hz')] at hu''
    rw [max_eq_left (sub_nonpos.mpr hu''),g.cut_on B hz',max_eq_left (sub_nonpos.mpr ha)]
  rw [hT.realizesProfile_iff hs _ hf hg]
  refine ⟨hc.typed,hc.floor,supply_of_cool ha hc (hx T hT hs hj _ demand) ?_⟩
  rw [T.jet_cool _ _ _ _ ha,T.jet_cool _ _ _ _ ha,hgcut]
  refine twist_layer T hu hs _ _ hj ?_
  intro z hz
  rw [g.cool_apply ha,mul_max_of_nonneg _ _ hz.le,mul_zero]
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (threshold_pos ..).le) ?_
  rw [hg _ hz,threshold,pow_one,←mul_div_assoc]
  exact step_threshold hk (height _ (mul_pos (freq_pos hk) hz))

#print axioms twist_layer
#print axioms delivers
end ErdosWoods.Comparison.Orders.Discount
