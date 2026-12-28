import Three.Residue.Fibre
import Three.Residue.Intervals
import Three.Residue.Precision

/-!
# The long interval step

This is Project 11's fibre argument (M19989), with 32t as the
range at the last projection and at most λ⁴t³³ as the extra cost.
The actual interval induction uses the target precision 2δ.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open v645675 w439130.E.w969710
open w439130.E.w999802 (w875686)
namespace Window
variable [v080436] {s : Sc} (win : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include win

include hA

theorem extend (𝒮 : w181769.w889322 A 2 10 s)
    (w204204 : ∀ p, w875686 (𝒮 p)) : Extend d 𝒮 := by
  intro j z ε₁ ε₂ D₁ D₂ hj hz hzJ hε₁ hε₂ w731726 w027689 h₁ h₂
  unfold cutoff at hz h₁
  have hΔ : 20 ≤ s.w637976 2 10 := win.base.1
  have w513829 : 16 ≤ s.J := by linarith only [win.big,win.size.tJ]
  have hti := win.almost
  have ep := win.epsilon
  have htp := win.pos
  have t1 := win.one
  have w764235 : 16 ≤ v594492 s := by linarith only [win.big]
  obtain ⟨hQ, -, w463900⟩ := w401774 (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.w950745 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => w917709 _ j
  have zero : ∀ p, (𝒮 p).T.w950745 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [v298554.w950745, w213991]
  set k := shortCount (v594492 s) + 2 with hk
  have w686601 := w355114 (J := s.J) (z := z / 2 + s.w637976 2 10) (by linarith) (by linarith) 0
  have sY := w355114 (J := s.J) (z := z - Real.log (w288375 z)) (by linarith) (by linarith) 1
  obtain ⟨w041028, hg, w745764⟩ := win.incidence z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have w794563 : (k : ℝ) ≤ s.lam := win.steps
  choose g hg using fun v : Fin k => hg (v272779 k v) (by
    simpa [v272779] using (Nat.cast_le.2 v.2.le).trans w794563)
  choose E' w745764 using w745764
  choose E₁ E₂ w405995 w305471 hu using fun p => win.two_inputs p (𝒮 p).W ((𝒮 p).T.w950745 j 1) ((𝒮 p).T.G j) _ _
    (w288375 z) (E' p) (w678998 _ hj m₁) (zero p ▸ w678998 _ hj m₀) (w294548 _ hj m₁)
    (win.law z _ (by linarith) w041028) (w745764 p).1 (w745764 p).2.1 (w745764 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ w686601
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : w439130.w181769.v232698 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, w686601.v807956, sY.v807956, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    w405995, fun p v => w389734 (by linarith) (w405995 p) (w305471 p) (hg v)⟩
  obtain ⟨w, w775088, w418967⟩ := win.fibre hA (Q := w288375 z) U w204204 hj hQ (by linarith) hε₁ hε₂ w731726 w027689
  have w574061 : (v594492 s)⁻¹ ^ 4 ≤ 1 / 16 := by
    have : (v594492 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (v594492 s)⁻¹ ^ 4 ≤ (v594492 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have w634972 := win.tiny 1
  have high : overhead s ≤ s.lam * s.J := by
    exact win.coverage (win.ord.trans (le_self_pow₀ win.one (by decide)))
  have active := win.affordable (i:=1) (z:=Real.log (w288375 z)) zero_le_one one_le_two
    (Real.log_natCast_nonneg _) (by linarith only [w463900,hzJ,win.size.Jpos]) high
  rw [mul_one] at active
  have hd : shortTolerance (v594492 s) ≤ accuracy s := by
    have p := win.pos
    have z : 0 < cycles s := zero_lt_one.trans_le win.cycle_one
    unfold shortTolerance accuracy
    rw [inv_pow,div_eq_mul_inv,← mul_inv]
    exact inv_anti₀ (by positivity) (by
      rw [mul_comm (v594492 s ^ 4)]
      exact mul_le_mul_of_nonneg_right win.cycle_bound (by positivity))
  have ht := win.tol
  have hfin := win.recover hA 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * (2 * accuracy s)) _ _ w _
    hj m₁ (by linarith) w041028 w775088 ?_ w418967 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    exact w181769.w603088 hfin le_rfl (by linarith only [Window.reserve_grid (s:=s)])
  · linarith only [active,w731726,w027689,sq_nonneg s.J]
  · have : w485201 s 4 = (v594492 s)⁻¹ ^ 4 := rfl
    linarith only [this,hε₁,hε₂,w574061,ht]

end Window
end ErdosWoods.Three.Residue
