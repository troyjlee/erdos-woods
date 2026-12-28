import Three.Decoupled.Orbit

/-!
# Symmetrization with one comparison of the centered norms

Compare the original doublings with independent doublings via `Paired`.
Only the independent orbit contributes to the leading functional estimate.
The discrepancy is measured at the leaves just once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

private theorem paired_gain (hR : w982958.w357733) {A : v746865} {d : v622112 A} {n : ℕ}
    (S : w361980 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a' μ : ℝ)
    (hΦ : w175935 S I Φ a a' μ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hμ : 0 ≤ μ)
    (j : ℕ) (y z : A.M.F) (ρ : ℕ) (D e m : ℝ)
    (fy : A.w152852 y) (ly : w904492.w327685 y ρ) (dy : d.D y ≤ D)
    (fz : A.w152852 z) (lz : w904492.w327685 z ρ) (dz : d.D z ≤ D)
    (hρ : 2 ^ j * ρ ≤ S.w128037)
    (hvol : 2 ^ j * (D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2) ≤ S.w710886)
    (hp : Paired S I y z e m) (hm : m + 2 * j * S.w068945 < S.w473136.card) :
    Φ y ≤ a / Real.sqrt 2 ^ j * w225675 z.w219048 + j * a' * w225675 y.w219048 +
      2 * a * (e + S.w675907) + μ := by
  have c0 : 0 ≤ S.w888671 := S.w872210.nonneg
  have hc : 0 ≤ 2 * S.w888671 * (S.w128037 : ℝ) ^ 2 := by positivity
  have hε : 0 ≤ S.w675907 := Real.sqrt_nonneg _
  induction j generalizing y z ρ D e m with
  | zero =>
    simp only [pow_zero, one_mul] at hρ hvol
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hm
    have le := hΦ.le y ⟨fy, ly.mono hρ, by linarith⟩
    have bound := mul_le_mul_of_nonneg_left (hp.bound hm) ha
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith only [le, bound, hμ, mul_nonneg ha hε]
  | succ j ih =>
    obtain ⟨hρ₁,hρ₂⟩ : ρ ≤ S.w128037 ∧ 2 ^ j * (2 * ρ) ≤ S.w128037 :=
      ⟨(Nat.le_mul_of_pos_left ρ (by positivity)).trans hρ, by rwa [← mul_assoc, ← pow_succ]⟩
    rw [pow_succ] at hvol
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have hD0 := (d.w285291 fy).trans dy
    have lowD : D ≤ S.w710886 := by nlinarith
    have yl : S.w623600 y := ⟨fy, ly.mono hρ₁, dy.trans lowD⟩
    have zl : S.w623600 z := ⟨fz, lz.mono hρ₁, dz.trans lowD⟩
    obtain ⟨g,k,hg,hk,paired⟩ := hp.double hR yl zl
    have fgy : A.w152852 (g • y) := fy.v481252 g
    have fkz : A.w152852 (k • z) := fz.v481252 k
    have lgy : w904492.w327685 (g • y) ρ := w352097.w028290 ly g
    have lkz : w904492.w327685 (k • z) ρ := w352097.w028290 lz k
    have dgy : d.D (g • y) ≤ D := (d.w316874 g fy).le.trans dy
    have dkz : d.D (k • z) ≤ D := (d.w316874 k fz).le.trans dz
    have hb := hΦ.box y (g • y) yl ⟨fgy,lgy.mono hρ₁,dgy.trans lowD⟩
    have hi := hΦ.inv g y hg yl
    have vy := w352097.w977116 d c0 S.w872210.box S.w366885 fy fgy (ly.mono hρ₁) (lgy.mono hρ₁)
    have vz := w352097.w977116 d c0 S.w872210.box S.w366885 fz fkz (lz.mono hρ₁) (lkz.mono hρ₁)
    have H := ih (y ⊞₂ g • y) (z ⊞₂ k • z) (2 * ρ)
      (2 * D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2) (2 * e + S.w675907)
      (m + 2 * S.w068945) (fy.box fgy) (by rw [two_mul]; exact ly.box lgy)
      (by linarith only [vy,dy,dgy]) (fz.box fkz) (by rw [two_mul]; exact lz.box lkz)
      (by linarith only [vz,dz,dkz]) hρ₂ (by linarith only [hvol]) paired (by push_cast at hm; linarith)
    have de : a / √2 ^ j * √2 = 2 * (a / √2 ^ (j + 1)) := by
      rw [pow_succ]; field_simp; rw [Real.sq_sqrt zero_le_two]
    rw [hk, ← mul_assoc, de] at H
    have hY : w225675 (y ⊞₂ g • y).w219048 ≤ 2 * w225675 y.w219048 := by
      refine (sq_le_sq₀ (w603083 _) (mul_nonneg zero_le_two (w603083 _))).mp ?_
      rw [orbit_sq]; nlinarith [sq_nonneg (dist y (g • y))]
    rw [Nat.cast_succ]
    linarith only [H, hb, hi, mul_le_mul_of_nonneg_left hY (mul_nonneg (Nat.cast_nonneg j) ha'),
      mul_nonneg ha' (w603083 y.w219048)]

theorem geometric (hR : w982958.w357733) :
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    w175935 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.w068945 → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.w152852 y → w904492.w327685 y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.w128037 →
      2 ^ j * (D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2) ≤ S.w710886 → w672840 S I y
          e m → 0 ≤ e →
      m + 2 * j * S.w068945 < S.w473136.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + j * a') * w225675 y.w219048 + 2 * a * (e + S.w675907) + μ := by
  intro A d n S I Φ a a' μ hΦ ha ha' hμ _ j y ρ D e m fy ly dy hρ hvol hp _ hm
  rw [add_mul]
  exact paired_gain hR S I Φ a a' μ hΦ ha ha' hμ j y y ρ D e m fy ly dy fy ly dy hρ hvol
    (paired_self hp) hm

end w403962.v288354
