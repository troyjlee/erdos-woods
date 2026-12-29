import P.M70643
import P.M71915

/-!
A pair of nearby residues can be made independent of the source by a
single common translation. Projecting both source values onto the joint
residue then gives a uniform distance bound, independent of all previous
rounding errors.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open scoped NNReal BigOperators
open w439130.E.w999802 w357961.w080701.w849039 w971726

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {j : ℕ}

def Quiet (J : ℝ) (Y : w583508 W j) : Prop :=
  ∀ E F, w369767 E → w369767 F → v780494 (fun ω => E ω ≠ F ω) ≤ 2 * J⁻¹ ^ 3 →
    dist (Y E) (Y F) ≤ 1

set_option maxHeartbeats 800000 in
theorem quiet_source [W.IsDense] {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J m : ℝ}
    {Δ : Type} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : w583508 W j}
    (wc : w544833) (hN : w626514 p n l θ R t J) (hS : v214822 Z x a j m J)
    (hY : w462865 Z x a l Y) : Quiet J Y := by
  intro E F hE hF hEF
  obtain ⟨g,-,hi⟩ := wc (T := fun _ : w131897 => ()) (v724198.w873154 hS.loc).symm
    (hE.1.v908891 hF.1)
  have hh : Indep (v908891 (w205776 g E) (w205776 g F)) Z :=
    v724198.w838602 hi fun _ _ e => congrArg Prod.fst e
  have hd : v780494 (fun ω => w205776 g E ω ≠ w205776 g F ω) ≤ 2 * J⁻¹ ^ 3 :=
    (w428642 g (v724198.w863886 hE.1 hF.1 fun e f => e ≠ f)).trans_le hEF
  rw [← _root_.dist_smul g, hY.1 g E hE, hY.1 g F hF]
  have hE' := hE.w205776 g
  have hF' := hF.w205776 g
  generalize w205776 g E = A at *
  generalize w205776 g F = B at *
  have iX : Indep (x ∘ Z) (v908891 A B) := w181844.w838602 hh.symm fun _ _ e => congrArg x e
  obtain ⟨uA,-⟩ := w181844.w447101 (V := w136914 A) hS.w405995 iX (by w539688)
  obtain ⟨uB,-⟩ := w181844.w447101 (V := w136914 B) hS.w405995 iX (by w539688)
  have hprob : v780494 (fun ω => v156606 (x ∘ Z) (w136914 A) ω ≠
      v156606 (x ∘ Z) (w136914 B) ω) ≤ 2 * J⁻¹ ^ 3 := by
    refine le_trans ?_ hd
    unfold v780494; exact MeasureTheory.measureReal_mono (fun ω (h : _ ≠ _) (e : A ω = B ω) => h (by simp [v156606,w136914,e]))
  have f₁ : v050344 (v908891 Z A) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 A))) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w401404.v062926 uA).mono (by w539688)) l)
  have f₂ : v050344 (v908891 Z B) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 B))) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w401404.v062926 uB).mono (by w539688)) l)
  have p₁ := w507686 hh.symm (w181844.w918754 _ _) f₁
  have p₂ := w507686 hh.symm (w181844.w240671 _ _) f₂
  rw [w542026 (w181844.w894535 A) (by w539688)] at p₁
  rw [w542026 (w181844.w894535 B) (by w539688)] at p₂
  rw [hY.2 _ hE' (w181844.w838602 hh (w181844.w918754 _ _)),
    hY.2 _ hF' (w181844.w838602 hh (w181844.w240671 _ _)),w936722,w936722,←p₁,←p₂]
  exact (w207485 _ _ _).trans ((w933315 _ _ _ _).trans (by
    rw [dist_self, zero_add]
    exact w135819.w821104 hN hS.size.2.2 uA uB hprob))

/-- A single projection works for the global approximation and
simultaneously stays within unit distance of every local lift. -/
theorem quiet_project {s : Sc} (wc : w682060) (hJ : 1 ≤ s.J)
    {n : ℕ} {lam η : ℝ} (S : w379801 W n lam η) {m : ℕ}
    [NeZero m] {X : w131897 → ZMod m} (hX : w369767 X) {i : ℕ} (hi : i ≤ n)
    {x : w583508 S.W i} (hx : Eqv x) (hq : Quiet s.J x)
    {E₀ : w131897 → ZMod (p ^ n)} (h₀ : w648824 s E₀ (w136914 X)) (r : W.M.F) (e : ℝ) :
    ∃ a : S.W.M.F, v050344 X a ∧
      ((∀ E, w648824 s E (w136914 X) → dist r (S.v133105 (x.up n E)) ≤ e) → dist r (S.v133105 a) ≤ e) ∧
      (∀ E, w648824 s E (w136914 X) → dist a (x.up n E) ≤ 2 * (1/2:ℝ)) := by
  have ex : Eqv fun F : w131897 → ZMod (p ^ n) => x (v040221 p i ∘ F) := hx.comp (w884073 hi)
  refine ⟨w831599 X (x.up n E₀), w348128 _ _, fun H => ?_, fun E hE => ?_⟩
  · refine wc S hX.1 h₀.1.1 (ex.v062926 h₀.1) fun g hg => ?_
    rw [ex g E₀ h₀.1]
    exact H _ (w019939 h₀ hX.1 (w789936 X) hg)
  rw [dist_comm, ← w379801.w739804 S]
  refine wc S hX.1 h₀.1.1 (ex.v062926 h₀.1) fun g hg => ?_
  rw [ex g E₀ h₀.1, w379801.w739804]
  have hF := w019939 h₀ hX.1 (w789936 X) hg
  have hw : s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 :=
    pow_le_pow_of_le_one (inv_nonneg.2 (zero_le_one.trans hJ)) (inv_le_one_of_one_le₀ hJ) (by norm_num)
  refine le_trans (hq _ _ (hE.1.comp (w884073 hi)) (hF.1.comp (w884073 hi)) ?_) (by norm_num)
  refine (w181844.w268309 hE.2 hF.2 fun ω h₁ h₂ => ?_).trans (by linarith)
  push Not at h₁ h₂ ⊢
  exact congrArg (v040221 p i) (h₁.trans h₂.symm)

end ErdosWoods.Three.Residue
