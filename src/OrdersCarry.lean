import OrdersPrefixPanels

/-!
# Passing a fixed low marker through an arbitrary prefix

At a slot with parameter η write t for a Teichmüller representative
of a nonzero multiplier q. Modulo η^j the element t^j is congruent
to t^j - (t-q)^j, which is a multiple of q. Thus a large marker after
multiplication by q still contains an ordinary small marker. This
one-sided comparison avoids an extra simultaneous analysis of graph
rows in the large aperture.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}
variable {q : P.R} {f : Strip b}

theorem carry (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hq : P.ev s q ≠ 0)
    (he : f ≤ g.tilt (j * P.w s q)) :
    T.jet I s j f ≤ T.C.star q (T.jet I s j g) := by
  let t := P.teich s.1 (P.ev s q)
  have ht : P.ev s t = P.ev s q := P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hte (m : ℕ) : P.isTeich (t^m) := by
    induction m with
    | zero => simpa using P.teich_one
    | succ k ih => rw [pow_succ]; exact P.teich_mul ih (P.isTeich_teich ..)
  have hpow := hte j
  have hne : t^j ≠ 0 := by
    intro hz
    have hp : P.ev s (t^j) ≠ 0 := by rw [map_pow,ht]; exact pow_ne_zero _ hq
    exact hp (by rw [hz,map_zero])
  have hw : P.w s (t^j) = j * P.w s q := by
    rw [Prism.w, map_pow, ht, norm_pow, Real.log_pow, Prism.w]
    ring
  have hd : P.eta s ∣ t-q := (P.ker s (t-q)).mp (by rw [map_sub,ht,sub_self])
  have hq' : q ∣ t^j - (t-q)^j :=
    (dvd_of_eq (sub_sub_cancel t q).symm).trans (sub_dvd_pow_sub_pow ..)
  refine le_trans (T.jet_mono I s j he) ?_
  rw [← hw, ← T.jet_teich I s j hpow hne,
    congr T I hs hj (show P.eta s ^ j ∣ t^j - (t^j - (t-q)^j) by
      rw [sub_sub_cancel]; exact pow_dvd_pow_of_dvd hd j)]
  exact T.C.star_anti (T.stable_jet I _ _ _) hq'

theorem aperture {H U : ℝ} (hf : f.Flat D U) (hg : g.Flat D H)
    (hw : 0 ≤ c) (hu : U ≤ H) (hc : c ≤ D.lo * (H-U)) :
    f ≤ g.tilt c := by
  refine Strip.le_of_pos fun r hr => ?_
  by_cases h : r ∈ D
  · rw [hf.of_mem h,Strip.tilt_apply _ hw hr,hg.of_mem h]
    refine le_max_of_le_right (le_sub_comm.mpr ?_)
    exact (div_le_iff₀' hr).mpr (hc.trans (mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hu)))
  · rw [hf.onBand h]
    exact (g.tilt c).nonneg r

theorem killed (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) {e : ℕ}
    (hl : g.Low (e * threshold p s.1)) :
    T.C.star ((p.val ^ (e*j) : ℕ) : P.R) (T.jet I s j g) = ⊥ := by
  let a := (p.val : P.R)
  let t := P.teich s.1 p.val
  have hk := T.C.kill_down (T.jet_le I s j g) (T.kill_teich_p_pow I _ _ hl)
  have h : P.eta s ∣ a - t := (P.xi_def s.1) ▸ P.eta_dvd_xi s
  have he : P.eta s ^ j ∣ (a^e - t^e)^j :=
    pow_dvd_pow_of_dvd (h.trans (sub_dvd_pow_sub_pow ..)) _
  have hm : t^e ∣ (a^e)^j - (a^e - t^e)^j :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd hk hm)]
  exact T.C.kill_dvd (kill T I hs hj g) he

#print axioms carry
#print axioms killed
end ErdosWoods.Comparison.Orders.Jet
