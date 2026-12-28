import Three.Residue.Terminal
import Three.Residue.Successor
import Three.Residue.Recover
import Three.Residue.Intervals

/-!
# Completion of the initial interval

Assemble the two-level tower, then transfer from the standard
integer law to any representative of the same distribution.
Compare Project 11, P.M90697.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
open w439130.E.w969710
open w357961.w560388

namespace Window
variable [v080436] {A : v746865} {d : v622112 A} {s : Sc}
  (h : Window s) (hA : d.w339979 2000) (𝒮 : w181769.w889322 A 2 10 s)
  (good : ∀ p, w875686 (𝒮 p))
include h hA good

theorem short_grid {j : ℕ} (hj : j ≤ 2) (V : w131897 → ℤ) (hV : w323743 s 2 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 (ex 2 j)) :
    ∃ y, IsRat d y (v594492 s + 1) (narrow s + extra s j) ∧
      w181769.w076961 𝒮 (initialAcc s j) (initialAcc s j) y (fun p => (𝒮 p).T.G j) V := by
  let _ : TowerRow := ⟨j⟩
  have low : ∀ p, ∃ (D : v873289 (𝒮 p).W) (L : w057328 D (v066965 s) s.w900349),
      ∀ i, (𝒮 p).T.G i = (L.G i).up 2 :=
    fun p => by rw [h.smul_scale]; exact good p
  choose D L link using low
  let T : Towers 𝒮 := ⟨D,L,fun p => (w481693 (h.numeric p).2.2.1).some,link⟩
  have all : ∀ k j, k ≤ j → j ≤ 2 → Lifted d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => h.start hA T j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact h.successor hA T k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact h.terminal hA T j hj rfl (all j j le_rfl hj) V hV sz

theorem first : First d 𝒮 := by
  intro j hj z hz hz'
  unfold cutoff at hz hz'
  have hΔ : 20 ≤ s.w637976 2 10 := h.base.1
  have w513829 : 1 ≤ s.J := by linarith only [h.large]
  have hbase := h.base.2.2
  have hL := w355114 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.v929462 2 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) w513829])) (one_le_pow₀ w513829)) hbase
  have sz : Real.exp z ≤ s.v115716 2 10 (ex 2 j) := by
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.w637976 2 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.v929462 2 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.w637976, Real.exp_log (by linarith)]
      _ ≤ (s.v929462 2 10 : ℝ) ^ ex 2 j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y,hy,hl⟩ := h.short_grid hA 𝒮 good hj _ (h.law z _ hz hL)
    fun ω => (w592819 (by linarith) 0 ω).trans sz
  refine h.transfer hA 𝒮 (fun p => ⟨((𝒮 p).T.w907751 j hj).eqv, (𝒮 p).T.w515524 j hj⟩)
    hz hL (hy.mono le_rfl (add_le_add (le_mul_of_one_le_left h.narrow_pos.le (by norm_num : (1:ℝ) ≤ 4)) le_rfl)) hl
    (le_add_of_nonneg_right h.epsilon.le) ?_
  exact add_le_add le_rfl (by linarith only [h.almost,h.epsilon])

end Window
end ErdosWoods.Three.Residue
