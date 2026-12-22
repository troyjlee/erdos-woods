import OrdersExpansion
import OrdersMarkers

/-! # The log length of the two outer margins is their total charge -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Profile Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
  {A : Env X} {v : FinPlace K} {κ ε t : ℝ} {L : ScaledModel v κ}
  {I : Sector} {τ : Gal(K/ℚ)} {x : X → 𝓞 K}

theorem join_leaf [Profiles] (L : ScaledModel v κ)
    (τ : Gal(K/ℚ)) (hx : A.Typed I x) {D D₁ D₂ : Band}
    (h : ∀ r ∈ D, r ∈ D₁ ∨ r ∈ D₂) :
    (Jet.leaf τ hx D t).read L ≤
      (Jet.leaf τ hx D₁ t).read L ⊔ (Jet.leaf τ hx D₂ t).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [World.sees_sup] at hz
  obtain ⟨h₁,h₂⟩ := hz
  simp only [Jet.leaf,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,
    Win.sees_read,Band.lid_zero] at h₁ h₂ ⊢
  have hr₁ := (D₁.window_up 0 t).toRadial
  have hr₂ := (D₂.window_up 0 t).toRadial
  refine ⟨h₁.1,(h₁.2.sup h₂.2 hr₁ hr₂).mono (hr₁.sup hr₂)
    (D.window_up ..).toRadial fun r hr => ?_⟩
  by_cases h₀ : r ∈ D
  · rw [D.up_of_mem _ _ h₀]
    rcases h _ h₀ with h₃|h₃
    · rw [D₁.up_of_mem _ _ h₃]; exact le_max_left ..
    rw [D₂.up_of_mem _ _ h₃]; exact le_max_right ..
  rw [D.up_of_notMem _ _ h₀]
  exact le_max_of_le_left (hr₁.le hr)

theorem fringe [Profiles] [L.WindowLaws] (τ : Gal(K/ℚ)) (hx : A.Typed I x)
    (D : Band) (he : 0 ≤ ε) (ht : 0 ≤ t) :
    ((Jet.leaf τ hx (pad D ε he) t).read L).UB ((Jet.leaf τ hx D t).read L)
      (Asymptotic.const L.U (I.mass * (2*ε*t))) := by
  rcases he.eq_or_lt with he₀|he₀
  · subst ε
    have hD : pad D 0 le_rfl = D := by ext <;> simp [pad]
    rw [hD,mul_zero,zero_mul,mul_zero,map_zero]
    exact Read.ub_refl _
  let M := pad D ε he
  have h₁ : M.lo < D.lo :=
    mul_lt_of_lt_one_left D.pos (exp_lt_one_iff.mpr (neg_lt_zero.mpr he₀))
  have h₂ : D.hi < M.hi :=
    lt_mul_of_one_lt_left D.hi_pos (one_lt_exp_iff.mpr he₀)
  let P : Band := ⟨M.lo,D.lo,M.pos,h₁⟩
  let Q : Band := ⟨D.hi,M.hi,D.hi_pos,h₂⟩
  let J : Band := ⟨D.lo,M.hi,D.pos,D.lt.trans h₂⟩
  have ha : ∀ r ∈ M, r ∈ J ∨ r ∈ P := fun r hr => by
    rcases le_or_gt D.lo r with h|h
    · exact .inl ⟨h,hr.2⟩
    exact .inr ⟨hr.1,h⟩
  have hb : ∀ r ∈ J, r ∈ D ∨ r ∈ Q := fun r hr => by
    rcases lt_or_ge r D.hi with h|h
    · exact .inl ⟨hr.1,h⟩
    exact .inr ⟨h,hr.2⟩

  have hi (U : Band) : ((Jet.leaf τ hx U t).read L).UB ⊥
      (Asymptotic.const L.U (I.mass * (U.len * t))) := by
    let w := Win.marker I ((fun r => τ⁻¹ • r) ∘ x) (hx.post _)
    rw [Jet.leaf,Test.read_win,Win.slope_one (w:=w) rfl]
    simpa only [zero_mul,add_zero,w,Win.marker,Cut.full] using w.read_ub_bot L (D:=U) ht le_rfl
  have h := ((hi Q).sup (hi P)).sup_left ((Jet.leaf τ hx D t).read L)
  have h₀ : I.mass * (Q.len*t) + I.mass * (P.len*t) = I.mass * (2*ε*t) := by
    have hlen : Q.len+P.len = 2*ε := by
      have hm : M.len = D.len + 2*ε := pad_len D ε he
      rw [Band.len_eq,Band.len_eq] at hm ⊢
      dsimp only [P,Q]
      linarith
    rw [← mul_add,← add_mul,hlen]
  rw [←map_add,h₀,sup_bot_eq,sup_bot_eq,←sup_assoc] at h
  exact h.mono ((join_leaf L τ hx ha).trans (sup_le_sup (join_leaf L τ hx hb) le_rfl)) le_rfl

#print axioms fringe
end ErdosWoods.Comparison.Orders.Tree
