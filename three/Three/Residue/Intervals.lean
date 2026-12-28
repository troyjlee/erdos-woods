import Three.Residue.IntervalScale
import P.M92557

/-!
# The two interval constructions

`First` is approximation through thirty times the cutoff and
`Extend` is one application of the fibre construction. The iteration
in `enlarge` follows Project 11's LeastSymDistinct (P.M92557).
Here one enlargement spends λ³t⁵⁵ beyond the principal cost, and
the full iteration spends at most λJ. The final distance allowance
is t⁻⁵ on each of the two residue levels.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open private w439130.E.w969710.w595755 w439130.E.w969710.v050269
  w439130.E.w969710.w162328 from P.M92557

variable [v080436] {A : v746865} {s : Sc}
    (d : v622112 A) (B : w181769.w889322 A 2 10 s)

abbrev Approx (j : ℕ) := w181769.w978549 d B (fun p => (B p).T.G j)

def First : Prop := ∀ j ≤ 2, ∀ z : ℝ, cutoff s ≤ z → z ≤ 30 * cutoff s →
    Approx d B j z (initialAcc s j + accuracy s) (reserve s + extra s j)

def Extend : Prop := ∀ {j : ℕ} (z ε₁ ε₂ D₁ D₂ : ℝ), j < 2 →
    30 * cutoff s ≤ z → z ≤ 2 * s.J → ε₁ + ε₂ ≤ 10 * w485201 s 4 →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Approx d B (j + 1) (z / 2 + cutoff s) ε₁ D₁ →
    Approx d B j (z - Real.log (w288375 z)) ε₂ D₂ →
    Approx d B (j + 1) z (ε₁ + ε₂ + 4 * (2 * stepAccuracy s))
      (D₁ + D₂ + slopeCost s * Real.log (w288375 z) + toll s)

def Enlarged : Prop := ∀ j ≤ 2, ∀ z : ℝ, 10 * cutoff s ≤ z → z ≤ 2 * s.J →
    Approx d B j z (rowError s j)
      (slopeCost s * j * z + ((2 * cycles s ^ j - 1) * reserve s + extra s j))

private theorem zero (hc : d.w339979 2000) (h : Window s) (z e D : ℝ)
    (he : 0 ≤ e) (hD : 0 ≤ D) : Approx d B 0 z e D := by
  intro L _
  refine ⟨0, (IsRat.v665726 hc).mono (by linarith only [h.pos]) (by simpa using hD),
    w953472.v586705 he fun p E hE => ?_⟩
  beta_reduce
  rw [(B p).T.w006941 E hE.1, w379801.w272226]
  exact ((w194888 p.1 0).2.trans w986523).trans_le he

theorem enlarge (hc : d.w339979 2000) (h : Window s)
    (first : First d B) (extend : Extend d B) : Enlarged d B := by
  have hJ : 1 ≤ s.J := h.one.trans h.size.tJ
  have hΔ := h.base.1
  have hσ := h.increment
  have σ₀ := h.cost.1
  set L := reserve s
  have hL : 0 ≤ L := mul_nonneg (by norm_num) h.narrow_pos.le
  set R := cycles s
  have hR : 1 ≤ R := h.cycle_one
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have hN : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3
      by linarith only [Real.log_nonneg hJ])
    unfold R cycles
    linarith
  intro j
  induction j with
  | zero =>
    intro _ z _ _
    apply zero d B hc h
    · simp [rowError]
    · simpa [extra] using hL
  | succ j ih =>
    set u := initialAcc s (j+1) + accuracy s
    intro hj z hz₁ hz₂
    have hx : 1 ≤ R ^ j := one_le_pow₀ hR
    have hj' : (j : ℝ) + 1 ≤ 2 := by exact_mod_cast hj
    let P : ℕ → ℝ → ℝ → Prop := fun r _ w => Approx d B (j + 1) w
      (u + r * (rowError s j + 8 * stepAccuracy s))
      (slopeCost s * ((j : ℝ) + 1) * w + (L + extra s (j+1)) + r * ((2 * R ^ j - 1) * L + L))
    have hE : ∀ r : ℕ, r ≤ N → u + r * (rowError s j + 8 * stepAccuracy s) ≤
        rowError s (j + 1) := fun r hr =>
      h.row_step hj ((Nat.cast_le.2 hr).trans (hN.trans (sub_le_self _ (by norm_num))))
    have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤
        (2 * R ^ (j + 1) - 1) * L := fun r hr => by
      rw [pow_succ, mul_comm _ R]
      exact w439130.E.w969710.v050269 hx hL ((Nat.cast_le.2 hr).trans hN)
    have base : ∀ (r : ℕ) (w : ℝ), 10 * cutoff s ≤ w → w ≤ 30 * cutoff s → P r 1 w :=
        fun r w h₁ h₂ => by
      refine w181769.w603088 (first (j + 1) hj w (by linarith) h₂) ?_ ?_
      · have : 0 ≤ (r : ℝ) * (rowError s j + 8 * stepAccuracy s) :=
          mul_nonneg r.cast_nonneg (add_nonneg (h.row_nonneg j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) h.step_pos.le))
        linarith
      · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) :=
          mul_nonneg r.cast_nonneg (by nlinarith)
        have : 0 ≤ slopeCost s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
        linarith
    have step : ∀ r < N, ∀ (α w : ℝ), 30 * cutoff s ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
        P r α (w / 2 + cutoff s) → P (r + 1) (α - 0) w := by
      intro r hr α w h₁ h₂ _ _ H
      obtain ⟨-, q₁, q₂⟩ := v645675.w401774 (show 0 ≤ w by linarith)
      have H₂ := ih (by omega) (w - Real.log (w288375 w)) (by linarith) (by linarith)
      have e₁ := hE (r+1) hr
      rw [Nat.cast_add,Nat.cast_one] at e₁
      have d₁ := hH r hr.le
      have p₁ := h.error hj
      have stepPositive := h.step_pos
      have g₁ := h.height hj
      have g₀ := h.height (show j ≤ 2 by omega)
      have ez : extra s j = 0 := ite_eq_right (by omega)
      rw [ez, add_zero] at H₂ g₀
      have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
      have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
      have a₁ := h.affordable (i:=(j:ℝ)+1) (z:=w/2 + cutoff s)
        (y:= (L + extra s (j+1)) + r*((2*R^j-1)*L+L)) (by positivity) hj'
        (by linarith) (by linarith) (by linarith)
      have a₂ := h.affordable (i:=j) (z:=w - Real.log (w288375 w))
        (y:= (2*R^j-1)*L) (by positivity) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have D := extend (j := j) w (u + r * (rowError s j + 8 * stepAccuracy s))
        (rowError s j)
        (slopeCost s * ((j : ℝ) + 1) * (w / 2 + cutoff s) + (L + extra s (j+1)) + r * ((2 * R ^ j - 1) * L + L))
        (slopeCost s * j * (w - Real.log (w288375 w)) + (2 * R ^ j - 1) * L)
        (by omega) h₁ h₂ (by linarith only [e₁,p₁,stepPositive]) (by linarith) a₂ H H₂
      refine w181769.w603088 D (le_of_eq (by push_cast; ring)) ?_
      have weight := mul_le_mul_of_nonneg_left
        (v645675.w673677 (Δ := cutoff s) j.cast_nonneg hj' (by linarith) q₁ q₂) σ₀
      push_cast
      linear_combination weight + hσ
    obtain ⟨α, -, -, HP⟩ := v645675.w282843 (P := P) (Z := 2 * s.J) (h := 0)
      (N := N) (by linarith) le_rfl base step N le_rfl z hz₁ hz₂
      (hz₂.trans (w439130.E.w969710.w162328 hJ (by linarith)))
    refine w181769.w603088 HP (hE N le_rfl) ?_
    push_cast
    linarith [hH N le_rfl]

end ErdosWoods.Three.Residue
