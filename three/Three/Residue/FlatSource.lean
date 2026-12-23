import Three.Residue.FlatSplit
import P.M14952
import P.M59184

/-! # Transfer a translation to the reduced source with unit cost, following P.M14952 -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w439130.E.w999802 w357961 w357961.w080701 w357961.w080701.w849039 w903466
open scoped NNReal BigOperators

open private w439130.E.w999802.w191481 w439130.E.w999802.w154686 from P.M14952

theorem flat_source : ExactSource := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y q hN hj hS hY hq hm hH
  have w512847 : Loc Z := hS.loc
  obtain ⟨E, w087680, w680519⟩ := w264918 (ZMod (p ^ j)) w512847
  obtain ⟨U, w425992, iU⟩ := w264918 (ZMod (p ^ j) × ZMod (p ^ j)) (w087680.1.v908891 w512847)
  obtain ⟨A, B, rfl⟩ : ∃ A B : w131897 → ZMod (p ^ j), U = v908891 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨w871664, w918499, w773620⟩ := w250976.1 w425992
  obtain ⟨w259060, w050207⟩ := w181844.shift w871664 w773620 (w181844.w656511 B)
  obtain ⟨w370630, w833858⟩ := iU.v084743 w680519
  have w882957 : Indep (v908891 A B) Z := iU.mono (w181844.w656511 _) (w181844.w240671 E Z)
  obtain ⟨w532672, w768789⟩ := w181844.shift (f := A) w087680 w833858 (by w539688)
  have w972264 : Indep (v908891 A B) (v908891 Z fun ω => E ω + A ω) :=
    (w768789.v084743 w882957).2.mono (w181844.w656511 _) (by w539688)
  have w222113 : Indep (v908891 A B) (v908891 Z E) := iU.mono (w181844.w656511 _) (by w539688)
  have w680867 : Indep (fun ω => E ω + A ω) Z := w768789.mono (w181844.w656511 _) (w181844.w240671 _ _)
  have w238383 : w369767 (v908891 E A) :=
    w250976.2 ⟨w087680, w871664, (iU.mono (w181844.w918754 A B) (w181844.w918754 E Z)).symm⟩
  set w351761 := q B ⊞₂ l • w851296 W (fun ω => A ω + B ω)
  have fx : v050344 (v908891 A B) w351761 :=
    w005887 ((hq.eqv.v062926 w918499).mono (w181844.w240671 _ _)) (w979112 ((w866599 w259060.1).mono (by w539688)) l)
  have w733626 : w521195 w351761 :=
    (w025576 w050207.symm (hq.w252960 B w918499) (hq.eqv.v062926 w918499) (w979112 (w866599 w259060.1) l)).2 ((w386961 w259060.1).smul l)
  have w470490 : v551651 W l q A = w831599 A w351761 := w295944 hq.eqv l w425992
  have key : ∀ {E' : w131897 → ZMod (p ^ j)}, w369767 E' → Indep E' Z → Indep (v908891 A B) (v908891 Z E') →
      (w831599 (v908891 A E') (w351761 ⊞₂ (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))))) = v551651 W l q A ⊞₂ Y E' := by
    intro E' u' i' h'
    have w249025 : w704569 (v156606 (x ∘ Z) (w136914 E')) (v908891 Z E') := by w539688
    have hy : v050344 (v908891 Z E') (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) :=
      w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w866599 ((w512847.v908891 u'.1).w966344 w249025)).mono w249025) l)
    have ye : Y E' = w831599 E' (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) := by
      rw [hY.2 E' u' i', w936722, w542026 (fun ω ω' e => by simp [w136914, e]) (w181844.w894535 E')]
    have := independent_projection h' (w181844.w918754 A B) (w181844.w240671 Z E') fx hy w733626
      (by rw [← w470490]; exact hm.w252960 A w871664)
    rwa [← w470490, ← ye] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have w898539 : ∀ ω, |(S ((v908891 (v908891 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := w181844.w413338 (fun ω => A ω + B ω) ω
    have h₂ := w181844.w413338 E ω
    have h₃ := w181844.w413338 (fun ω => E ω + A ω) ω
    have h₄ := w181844.w675263 (fun ω => A ω + B ω) ω
    have h₅ := w181844.w675263 E ω
    have h₆ := w181844.w675263 (fun ω => E ω + A ω) ω
    have e : (S ((v908891 (v908891 A B) E) ω) : ℝ) = w136914 (fun ω => A ω + B ω) ω + w136914 E ω - w136914 (fun ω => E ω + A ω) ω := by
      simp [S, v908891, w136914]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : w398963 (p ^ j) (S ∘ (v908891 (v908891 A B) E)) = B := funext fun ω => by
    simp only [w398963, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨w674759, w315688⟩, w113447⟩ := hH (v908891 (v908891 A B) E) S w370630 w898539 (by rw [hrs]; exact w918499)
  rw [hrs] at w113447
  have w853079 : ∀ {Γ' : Type} {V : w131897 → Γ'}, w704569 V (v908891 (v908891 A B) E) → w205776 g V = V := fun hV => w999899 w674759 hV
  have w129223 : w205776 g A = A := w853079 (by w539688)
  have w889255 : w205776 g B = B := w853079 (by w539688)
  have w269027 : w205776 g E = E := w853079 (by w539688)
  have w984881 : Indep (x ∘ Z) (v908891 (v908891 A B) E) := w370630.symm.mono (fun ω ω' e => by simp [e]) (w181844.w656511 _)
  obtain ⟨u₁, i₁⟩ := w181844.w447101 (V := w136914 fun ω => E ω + A ω) hS.w405995 w984881 (by w539688)
  obtain ⟨u₃, i₃⟩ :=
    w181844.w447101 (V := fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) hS.w405995 w984881 (by w539688)
  have hC : w704569 (fun ω => A ω + B ω) (v908891 (v908891 A B) E) := by w539688
  have w504388 : w369767 (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω))) :=
    w250976.2 ⟨w259060, u₁, (i₁.mono (w181844.w656511 _) hC).symm⟩
  have w272550 : w369767 (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω)) :=
    w250976.2 ⟨w259060, u₃, (i₃.mono (w181844.w656511 _) hC).symm⟩
  have hg₁ : w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω))) =
      v908891 (fun ω => A ω + B ω) (v156606 (w205776 g (x ∘ Z)) (w136914 fun ω => E ω + A ω)) := by
    show v908891 (fun ω => w205776 g A ω + w205776 g B ω) (v156606 (w205776 g (x ∘ Z)) (w136914 fun ω => w205776 g E ω + w205776 g A ω)) = _
    rw [w129223, w889255, w269027]
  have w278090 : (l : ℝ) * dist (w851296 W (w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))))
      (w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine w439130.E.w999802.w191481 hN hj hS.size.2.2 (w504388.w205776 g) w272550 ?_
    rw [hg₁]
    refine (w181844.w344807 fun ω w713276 e => w713276 (Prod.ext rfl ?_)).trans w315688
    show w205776 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [v156606, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω =
      v156606 (x ∘ Z) (w136914 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [v156606, S, v908891, w136914]
    push_cast
    ring
  have w772004 : w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω)) =
      w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 E))) := by
    refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : v156606 (x ∘ Z) (w136914 E) ω = v156606 (x ∘ Z) (w136914 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show v156606 (x ∘ Z) (fun ω => S (v908891 (v908891 A B) E ω) + w136914 (fun ω => E ω + A ω) ω) ω =
          v156606 (x ∘ Z) (fun ω => S (v908891 (v908891 A B) E ω) + w136914 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω =
          v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have w942977 : g • ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • w851296 W (w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) := by
    rw [w497732, w497732, (hq.eqv.v062926 w918499) g w889255, smul_comm, w700113 g w504388.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 E)))) ≤ d + 1 := by
    rw [w942977, ← w772004]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [w661912 (q B), w661912 (q B)]
      exact w113447
    · rw [w903466.v039638]
      exact w278090
  have k₁ := key w532672 w680867 w972264
  have k₂ := key w087680 w680519 w222113
  rw [w439130.E.w999802.w154686 hq l w425992 w972264 (by w539688) (hS.fix.mono (w181844.w918754 _ _)),
    w542026 (Z' := v908891 A E) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [w439130.E.w999802.w154686 hq l w425992 w222113 (by w539688) (hS.fix.mono (w181844.w918754 _ _))] at k₂
  have w649682 := w348128 (v908891 A E)
    ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) g (w853079 (by w539688))
  rw [w622988, w853079 (by w539688)] at w649682
  have mid := (w207485 (v908891 A E) _ _).trans move
  rw [w649682] at mid
  refine w208704 hY.1 (w325495 hq.eqv l) w238383 ?_
  rw [w661912 (Y _), w661912 (Y E)]
  rw [← k₁, ← k₂]
  exact mid

end ErdosWoods.Three.Residue
