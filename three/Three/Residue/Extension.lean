import Three.Residue.Fibre
import Three.Residue.Intervals
import Three.Residue.Precision

/-!
# The long interval step

This is Project 11's fibre argument (M19989), with 32t as the
range at the last projection.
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
  intro j z ε₁ ε₂ D₁ D₂ hj hz hzJ hε w731726 w027689 h₁ h₂
  unfold cutoff at hz h₁
  have hΔ : 20 ≤ s.w637976 2 10 := win.base.1
  have w513829 : 16 ≤ s.J := by linarith only [win.big,win.size.tJ]
  have hti := win.step_almost
  have ep := win.step_pos
  have htp := win.pos
  have t1 := win.one
  have w764235 : 32 ≤ v594492 s := by linarith only [win.big]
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
  obtain ⟨w, w775088, w418967⟩ := win.fibre hA (Q := w288375 z) U w204204 hj hQ (by linarith) hε w731726 w027689
  have w574061 : (v594492 s)⁻¹ ^ 4 ≤ 1 / 32 := by
    have : (v594492 s)⁻¹ ≤ 32⁻¹ := by gcongr
    calc (v594492 s)⁻¹ ^ 4 ≤ (v594492 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 32 := by linarith
  have w634972 := win.tiny 1
  have high : overhead s ≤ s.lam * s.J := by
    exact win.coverage (win.ord.trans (le_self_pow₀ win.one (by decide)))
  have active := win.affordable (i:=1) (z:=Real.log (w288375 z)) zero_le_one one_le_two
    (Real.log_natCast_nonneg _) (by linarith only [w463900,hzJ,win.size.Jpos]) high
  rw [mul_one] at active
  have hd : shortTolerance (v594492 s) ≤ stepAccuracy s := by
    have p := win.pos
    have z : 0 < cycles s := zero_lt_one.trans_le win.cycle_one
    have bound : 54200 * cycles s ^ 2 ≤ √(v594492 s) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc
        _ = 54200 ^ 2 * cycles s ^ 4 := by ring
        _ ≤ 2 * 10 ^ 144 * cycles s ^ 72 := by
          have cp := win.cycle_one
          gcongr <;> norm_num
        _ ≤ _ := win.size.window
    set x := v594492 s
    have a : x⁻¹ ^ 6 ≤ x⁻¹ ^ 4 / √x := by
      have hs : √x ≤ x ^ 2 := Real.sqrt_le_iff.2
        ⟨sq_nonneg x,by rw [← pow_mul]; exact le_self_pow₀ win.one (by norm_num)⟩
      rw [show 6 = 4+2 by decide,pow_add,inv_pow x 2,div_eq_mul_inv]
      gcongr
    refine le_trans (b:=271 * (x⁻¹ ^ 4 / √x)) ?_ ?_
    · unfold shortTolerance
      linarith only [a]
    unfold stepAccuracy
    change 271 * (x⁻¹ ^ 4 / √x) ≤ (200 * cycles s ^ 2 * x ^ 4)⁻¹
    have xs := Real.sqrt_pos.2 p
    rw [inv_pow]
    field_simp
    linarith only [bound]
  have ht := win.step_le.trans win.tol
  have hfin := win.recover hA 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * (2 * stepAccuracy s)) _ _ w _
    hj m₁ (by linarith) w041028 w775088 ?_ w418967 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    exact w181769.w603088 hfin le_rfl (by linarith only [Window.reserve_grid (s:=s)])
  · linarith only [active,w731726,w027689,sq_nonneg s.J]
  · have : w485201 s 4 = (v594492 s)⁻¹ ^ 4 := rfl
    linarith only [this,hε,w574061,ht]

end Window
end ErdosWoods.Three.Residue
