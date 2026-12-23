import Three.WeightsLift.Bounds
import Three.Levels.Supply
import P.M17789

/-!
# The three initial rows

We use the split weight allowance at each of the three calls in
P.M17789. Only the representation and the coarse height restriction
are needed in this construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.WeightsLift
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0}

open private w469701 from P.M17789

theorem rows (hN : K.w919035) (supply : Levels.Supply K)
    (hs : w554842 K dep τ) (h22 : Fintype.card (w036615 dep) ≤ 22) :
    Nonempty (w348423 K dep τ) := by
  obtain ⟨bound₀,boundp,boundΘ⟩ := weights hN hs h22
  obtain ⟨w496742, I₁, -, w106164⟩ := w792135 (∅ : Finset v642603) (w719274 K dep ∘ Sum.inl)
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w792135 I₁ (w719274 K dep ∘ Sum.inr)
  have w146002 := w637118 w496742 (w719274 K dep ∘ Sum.inl) 0 0 w694143
      (fun _ _ => 0)
    (w719274 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1
    (w469701 w106164) (fun _ => le_rfl) (by simp [v780494])
  have w651147 : w265253 (Sum.elim w496742 w694143) (w719274 K dep) 0 := by
    convert w146002 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have w040040 := w386967 _ _ _ w651147 ⟨_, w779453 hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := supply (Sum.elim w496742 w694143 ∘ Sum.inl)
    (w719274 K dep ∘ Sum.inl) (w575901 K dep τ)
    (fun x => ⟨(w006251 hN _).1,
      w636257 _ _ _ (w386967 _ _ _ w651147 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (w525460 hN hs).2.1 bound₀
  obtain ⟨yp, w181829, hyp, -⟩ := supply (Sum.elim w496742 w694143) (w719274 K dep)
    (w717301 K dep τ)
        (fun x => ⟨(w006251 hN x).1, w636257 _ _ _ w651147 x⟩)
    (w525460 hN hs).1 boundp
  choose Θ hΘ using fun ω => supply (Sum.elim w496742 w694143 ∘ w766202 K dep τ)
    (w719274 K dep ∘ w766202 K dep τ) (w520435 K dep τ ω)
    (fun x => ⟨(w006251 hN _).1, w636257 _ _ _ w040040 x⟩)
    (w525460 hN hs).2.2 (boundΘ ω)
  have hw : ∀ x : w028244 K dep × Fin 2, x.1 ∉ Set.range Sum.inl →
      w507064 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim w496742 w694143
    y₀ := y₀
    yp := yp
    Θ := Θ
    w821279 := hdisj
    w279447 := fun x => w106164.1 x
    w993046 := fun x => w805796.1 x
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := hy₀.v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2.1
    w801304 := fun ω => (hΘ ω).2.1.v290810 hN (w779453 hs)
      (w361908 ω).1 (w361908 ω).2 }⟩

end ErdosWoods.Three.WeightsLift
