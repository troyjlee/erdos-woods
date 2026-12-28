import Three.Volume.Identity
import Three.Volume.Residual
import P.M02305

/-!
# Calibrating the two polynomial tests

Adapted from P.M57609 and P.M77216 in Project 11. Both proofs below
use F · (k+1) · 5B ≤ σ directly, instead of replacing 5B by F.
The analytic inputs concern an arbitrary box and a lower mass v.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 w478944 w704127 w957165 w756867 w935253)
open w357961.w560388.w846893 (v973332 v129527 w664217 v411299 w240864 w084218 w502878 ev)
open private w816255 w376082 w592518 w417832 w344028 w315453 w139220 from P.M77216

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

structure Tests (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (e σ v : ℝ) (P : w478944)
    {Ω : w322504.{0} (w646443 p)} (X : v868193 p Ω (w957165 dep) (σ^2)) (r : ℝ := 2) : Prop where
  upper : ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ w240864 p dep (w646443 p) 1 ((1+e)*P.N),
      (∀ u ∈ w :: ws, F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) u) (w502878 T) (x*P.N)) →
        ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) →
    w919496.rel (w185648 X.tow207321 P (.t z T' x'))
      ((w213154 w ws T (x+x'+gap dep e T T')).eval (w185648 X.tow207321 P)) ≤ 5 * Fintype.card (v973332 dep) / σ
  lower : ∀ z T (x : ℝ) (K : w689164 (w667447 ι (ι → ℤ))),
    T.Nonempty → (r-1)*e ≤ x → (T = Finset.univ ∨ 199/100*e ≤ x) → K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1-e)*P.N) ≤
      w451021 p dep P.N ((1-e)*P.N) (K.map (loosen dep e) ⊓ .atom (.t z Finset.univ (r*e))) →
    v - (w756867 K + 1) * (5 * Fintype.card (v973332 dep) / σ) ≤
      w919496.rel (w185648 X.tow207321 P (.t z T x)) (K.eval (w185648 X.tow207321 P))

structure Good (dep : ι → ℕ) (s : Scale) (e σ v : ℝ) (P : w478944) (r : ℝ := 2) : Prop where
  area : P.A = s.base.A*σ
  width : P.N = s.base.N*σ
  edge : P.Δ = s.δ*P.N
  pos : 0 ≤ P.R+P.Δ
  degree : Fintype.card (v973332 dep) * (P.R+P.Δ+2) < σ^3
  run : ∀ p : ℕ, [Fact p.Prime] → σ^3 ≤ p → ∀ {Ω : w322504.{0} (w646443 p)}
    (Y : v868193 p Ω (w957165 dep) (σ^2)), Exact Y → ∀ (π : _) (E : (ι → ℤ) → v129527 (w646443 p) dep),
    v411299 p dep (w646443 p) π E → w128386 Y.tow207321 P (1/(4*σ)) E →
      Tests p dep e σ v P Y r

/-- At a larger comparison scale a smaller part of the Gaussian budget
is sufficient to absorb the additive error from the lower test. -/
theorem calibrateWith {r δ : ℝ} (hr : r ≤ 2) (hd : 0 ≤ δ) (hd' : δ ≤ 1) {n k m : ℕ} {s : Scale} {F v e : ℝ}
    (ne : Nonempty ι) (depth : ∀ l, 0 < dep l ∧ dep l ≤ n)
    (hk : 0<k) (he0 : 0 < e) (small : e ≤ 1/30000) (hF0 : 0≤F)
    (volume : 1 + δ ≤ F*v) (hm : (5:ℝ) ≤ m)
    (price : F*(k+1)*5*Fintype.card (v973332 dep) ≤ δ * (m:ℝ))
    (good : ∀ σ : ℝ, m ≤ σ → ∃ P, Good dep s e σ v P r) :
    StrictLaw dep n s e k F m r := by
  have cells : w714895 := w662427
  have towers : w221881 := w825460 w298438 w150068
  have unit : w895858 := w965133
  have shift : Shifted := shifted
  intro p _ _ W ζ σ X V y ex uniform hσ hp
  obtain ⟨P,hP⟩ := good σ hσ
  let b := (Fintype.card (v973332 dep):ℝ)
  have paid : F*(k+1)*5*b ≤ δ * σ := price.trans (mul_le_mul_of_nonneg_left hσ hd)
  have hσ' : F*(k+1)*5*b ≤ σ :=
    paid.trans (mul_le_of_le_one_left ((Nat.cast_nonneg _).trans hσ) hd')
  have large := hm.trans hσ
  have positive : 0<σ := by linarith
  have parts : Nonempty (G.w036615 dep) := ⟨⟨(ne.some,0),(depth ne.some).1⟩⟩
  have size := hP.degree
  have size_p : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) large 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at size_p
  have degrees : ∀ l, dep l ≤ n := fun l => (depth l).2
  have lt : ∀ β : v973332 dep, w957165 dep β < n := fun β => lt_of_lt_of_le β.2 (depth β.1.1).2
  obtain ⟨grid⟩ := ex.blocks (w957165 dep) X lt uniform
  let d : w704127 ζ (σ ^ 2) (w957165 dep) X := ⟨ex, lt, uniform, grid⟩
  obtain ⟨Y, hY, accurate⟩ := exact_chart d
  obtain ⟨rank, goodD⟩ := d.w717544 hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (goodD.and (towers p (v973332 dep) (w957165 dep) W.M (σ ^ 2) Y.tow207321 P rank (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, basis, hdist, hcell⟩ := cells p ι dep
  have width := hP.pos
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.tow207321 P D (1 / (4 * σ)) width (size.trans_le hp) M
  obtain ⟨upper,lower⟩ := hP.run p hp Y accurate π basis hdist Z
  have hPN := hP.width
  have posN : 0 < P.N := by rw [hPN]; exact mul_pos s.base.w161285 positive
  have readout := realize_eq d Y hY parts hP.area hP.width hP.edge y
  refine ⟨fun _ _ => mul_nonneg hF0 (w919496.w858848 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w668624 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w449074 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [readout, readout, w315453]
    have key := upper (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - gap dep e T T') ((1 - e) * a' - e) hT hTT' (fun Q hQ vanishes => ?_)
    · rw [show (1 - e) * (c' - a') - gap dep e T T' + ((1 - e) * a' - e) + gap dep e T T' = (1 - e) * c' - e by ring] at key
      calc F * w919496.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ positive (by positivity)]

          linarith only [hσ',mul_nonneg hF0 (show 0 ≤ 5*b by positivity)]
    · have hQ' : Q ∈ w240864 p dep (w646443 p) 1 ((1 + 3 * e) * ((1 - e) * (s.base.N * σ))) := by
        refine w376082 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le posN.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine w592518 (θ := ((1 - e) * (c' - a') - gap dep e T T') * P.N) ?_ ?_
        · rw [← hPN]
          unfold fee gap
          split_ifs <;> linarith only [mul_nonneg (mul_nonneg he0.le posN.le)
            (by linarith : 0 ≤ 1 - 10001 * e), mul_nonneg (sq_nonneg e) posN.le]
        · rw [G.w762771.w053617 degrees]
          refine vanishes _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← w417832 degrees] at h0
      exact h0
  · intro z T a' K Q hT ha' hsplit hK hwK hQ hA
    rw [readout, readout]
    have hx : (r-1)*e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - (r + 1/10000) * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 20001 * e),
        mul_le_mul_of_nonneg_right hr (sq_nonneg e)]
    have hpart : T = Finset.univ ∨ 199/100*e ≤ (1 - e) * a' - e := by
      refine hsplit.imp_right fun h => ?_
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (sub_nonneg.mpr h),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 300 * e)]
    have key := lower (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (w300223 e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx hpart
      (w139220 e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (w300223 e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (w756867 K' : ℝ) ≤ k := by
        rw [hK', w935253, w935253]
        exact_mod_cast hwK
      have discard : F * ((w756867 K' + 1) * (5 * b / σ)) ≤ δ := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_iff₀ positive]
        have h1 := mul_le_mul_of_nonneg_right
          (add_le_add_left hw 1) (show 0 ≤ 5*b by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0,paid]
      calc (1 : ℝ) ≤ F * v - F * ((w756867 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (v - (w756867 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * w919496.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (w646443 p) dep (w664217 p (w646443 p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [w417832 degrees]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (r * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (w816255 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 posN) (show 0 < 1 - 20001 * e by linarith),
          mul_le_mul_of_nonneg_right hr (mul_nonneg (sq_nonneg e) posN.le)]) hH)
      have hFH := shift p ι V dep (s.base.N * σ) e (by rw [←hPN];exact posN.le) y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.w764462.w350706 (depth l).2 _).symm) ⟨Q * H, h⟩ hmem
      change Q * H ∈ w451021 p dep (s.base.N*σ) ((1-e)*(s.base.N*σ)) _ at hFH
      rw [← hPN] at hFH
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (w344028 _ _ _ hFH)⟩

theorem calibrate {n k m : ℕ} {s : Scale} {F v e : ℝ}
    (ne : Nonempty ι) (depth : ∀ l, 0 < dep l ∧ dep l ≤ n)
    (hk : 0<k) (he0 : 0 < e) (small : e ≤ 1/30000) (hF0 : 0≤F)
    (volume : 2 ≤ F*v) (hm : (5:ℝ) ≤ m)
    (price : F*(k+1)*5*Fintype.card (v973332 dep) ≤ (m:ℝ))
    (good : ∀ σ : ℝ, m ≤ σ → ∃ P, Good dep s e σ v P) :
    StrictLaw dep n s e k F m := by
  exact calibrateWith (r:=2) (δ := 1) le_rfl zero_le_one le_rfl ne depth hk he0 small hF0
    (by norm_num; exact volume) hm (by simpa using price) good

end ErdosWoods.Three.Volume
