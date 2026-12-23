import Three.Residue.FlatSplit
import P.M11478

/-! # Exact high branch of the three-direction split of P.M11478 -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w439130.E.w999802 w357961 w357961.w080701 w357961.w080701.w849039 w903466
open scoped NNReal BigOperators

open w224931
open private w439130.E.w999802.w224931.w372104 from P.M11478

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} {η l : ℝ}

theorem flat_high_split (h : w080701.w478944 p η l) (L : w057328 D η l) {j : ℕ} (hp : 7 ≤ p)
    {Δ : Type} (A₁ A₂ : w131897 → ZMod (p ^ (j + 1)))
    (Z : w131897 → Δ) (c : Fin 3 → W.M.F) (hE : w369767 (v908891 A₁ A₂)) (hi : Indep (v908891 A₁ A₂) Z) (hc : ∀ v, v050344 Z (c v)) :
    dist (w136360 (w938979 η l) fun v => w351979 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂) ⊞₂ w136360 (w938979 η l) c) ^ 2 ≤
        0 := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.w079641]
  obtain ⟨S, hS, hA, hx⟩ := w551233.w676691 h hG hG' (x := w419586 (L.G j)) (Or.inl rfl)
  obtain ⟨w252960, w866324⟩ := w551233.w726644 h hG hq hS hA hx hE
  set x := w351979 L j A₁ A₂ with w099048
  set X := w501155 (fun E => l.toNNReal • w419586 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, w074350 v < p := fun v => by fin_cases v <;> simp [w074350] <;> omega
  have w269368 : ∀ v : Fin 3, X (w502244.v272779 p (w074350 v)) = x v := fun v => by
    exact w439130.E.w999802.w224931.w372104 (fun E => l.toNNReal • w419586 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => w502244.v272779 p (w074350 v)) c fun _ => 0
  have ext : ∀ v, c' (w502244.v272779 p (w074350 v)) = c v :=
    (w502244.w224038 (w502244.w595728 hp)).extend_apply c _
  have w042391 : w502244.v272779 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [w502244.v272779]
  have hx₁ : w512847 p (fun v => (w074350 v : ℤ)) x 6 = v812354 p (w070878 p) X (6 : ZMod p) := by
    rw [w502244.w024930 w269368, w502244.w161903, w042391]
  have hc₁ : w512847 p (fun v => (w074350 v : ℤ)) c 6 = v812354 p (w070878 p) c' (6 : ZMod p) := by
    rw [w502244.w024930 ext, w502244.w161903, w042391]
  have hy : ∀ v ∈ w070878 p, v050344 Z (c' v) := fun v w573381 => by
    rw [← w502244.w161903] at w573381
    obtain ⟨i, rfl⟩ : ∃ i, w502244.v272779 p (w074350 i) = v := by simpa [w502244.v259673] using w573381
    exact (ext i).symm ▸ hc i
  have box := hx.w487303 h hG hE (w070878 p) hi c' hy (6 : ZMod p)
  have hsum : w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      w512847 p (fun v => (w074350 v : ℤ)) x 6 ⊞₂ w512847 p (fun v => (w074350 v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, w502244.w024930 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [w269368, ext]),
      w502244.w161903, w042391]
  set u₁ := w512847 p (fun v => (w074350 v : ℤ)) x 6
  set w188269 := w512847 p (fun v => (w074350 v : ℤ)) c 6
  have w823843 := (w250976.1 hE).2.1
  have w605166 : v050344 A₂ ((L.G j).up (j + 1) A₂) := (O.w823148 h hG).w228972.eqv.v062926 w823843
  have fx : ∀ v, v050344 (v908891 A₁ A₂) (x v) := fun v => w849039.w005887
    (w849039.w979112 (((O.v752160 h hG).w228972.eqv.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (w849039.w979112 (w605166.mono fun _ _ e => congrArg Prod.snd e) _)
  have w705803 : v036057 W (w938979 η l) u₁ = L.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine w866324.trans ?_
    have e := w439130.E.w999802.w224931.w372104 (L.q j) (fun E => w452652 η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← w042391]
    exact e
  obtain ⟨w977210, -, iL⟩ := w250976.1 (w926828 hE 6)
  have w664063 : w521195 u₁ := by rw [hx₁]; exact w252960
  have w470812 : w521195 (v036057 W (w938979 η l) u₁) := by
    rw [w705803]
    exact (w025576 iL (hq.w228972.w252960 _ w977210) (hq.w228972.eqv.v062926 w977210) (w849039.w979112 w605166 _)).2
      (((O.w823148 h hG).w228972.w252960 _ w823843).smul _)
  have key := independent_thin hE hi (w118409 (w085346 hp) fx 6) (w118409 (w085346 hp) hc 6) (w938979 η l) w664063 w470812
  rw [w705803] at key
  change dist (v036057 W (w938979 η l) (w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum, key, dist_self]; norm_num

end

theorem flat_high : ExactHigh := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, w485326⟩ := w224931.w050165 h L j hρ
  rw [hl] at nm w485326
  refine ⟨⟨⟨(O.v752160 h hG).w228972, hG.w228972, hq.w228972⟩, ⟨by simpa using (O.v752160 h hG).le, w224931.w963061 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, w485326⟩
  have e := flat_high_split h L hN.w023496
    A₁ A₂ Z c hE hi hc
  simpa only [w224931.w351979, hl] using e

end ErdosWoods.Three.Residue
