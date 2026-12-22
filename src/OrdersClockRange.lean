import OrdersLevelScales
import OrdersPlacement

/-! # Range of the compact periods and of their shared folding prime -/
set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Palette
variable {K : Type} [Field K] [NumberField K] {D k : ℕ}
    {ι : Type} [Fintype ι] {s : Shape} {M : Mesh ι} {A : Pattern K s k ι}


def tolerance (G : ℕ) : ℝ := 1/(G:ℝ)^1000

theorem space_bound (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (s : Shape) :
    ∀ᶠ G : ℕ in atTop, Palette.space K ι s G (G^2) G ≤ 2*depth G := by
  let C : ℝ := 1 + Fintype.card s.Leaf * (finrank ℚ K * (Fintype.card ι + 1/log 2))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 ≤ C := by unfold C;positivity
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with G hG h
  have hg : (2:ℝ) ≤ G := by exact_mod_cast hG
  have hg' : (1:ℝ) ≤ G := by linarith
  have h₁ : (1:ℝ) ≤ G^2 := one_le_pow₀ hg'
  have h₁' : (G:ℝ) ≤ G^2 := by simpa using power_le hg' (by decide : 1 ≤ 2)
  unfold Palette.space depth
  rw [Nat.cast_pow]
  calc
    _ ≤ (2*(G:ℝ)) * (G * (C*(G:ℝ)^2)) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity) (by positivity)
      unfold C
      rw [add_mul,one_mul,mul_assoc,mul_assoc,add_mul,div_mul_eq_mul_div,one_mul]
      gcongr
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₁
    _ ≤ (2*(G:ℝ)) * (G * (G*(G:ℝ)^2)) := by gcongr
    _ = 2*(G:ℝ)^5 := by ring
    _ ≤ _ := by gcongr;norm_num

theorem tolerance_le (hg : 1 ≤ G) : tolerance G ≤ 1 := by
  rw [tolerance]
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by exact_mod_cast hg : (1:ℝ) ≤ G)) |>.trans (by norm_num)

structure Tile (V : Palette D M A (tolerance G)) : Prop where
  mesh : V.Clear G
  small : ∀ i, V.clock.level i ≤ G
  low : 2*depth G ≤ V.clock.peak
  high : V.clock.peak ≤ 24*finrank ℚ K*depth G
  display : ∀ g : ℝ, Nonempty (V.Display G (G^2) G g)

theorem place [IsGalois ℚ K] (A : Pattern K s k ι) (hD : 0 < D)
    (hM : InBounds M) (ha : ∀ a b (x : ℝ), x ∈ M.band a → x ∈ M.band b → a = b) :
    ∀ᶠ G : ℕ in atTop, ∃ V : Palette (D*2) M A (tolerance G), Tile V := by
  obtain ⟨C,hC,h⟩ := Palette.place M A hD
  have ht : Tendsto (fun G : ℕ => 1000*log G) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually h,space_bound K ι s,slow (C*1000),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M.high),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (24*(finrank ℚ K:ℝ))),eventually_ge_atTop 1] with G hG hs hl hh he hg
  have hx : (1:ℝ) ≤ G := by exact_mod_cast hg
  have hx' : (0:ℝ) < G := zero_lt_one.trans_le hx
  have h' : C*(1000*log G) ≤ G := by rw [←mul_assoc]; exact hl
  have h₁ : C*(1000*log G) ≤ 2*depth G := h'.trans (by
    unfold depth;linarith [power_le hx (by decide : 1 ≤ 6)])
  have h₂ : Palette.space K ι s G (G^2) (C*(1000*log G)) ≤ 2*depth G := by
    have hc := log_nonneg hx
    have h2 : 0 < log 2 := log_pos (by norm_num)
    refine le_trans ?_ hs
    unfold Palette.space
    gcongr
  have h₃ : 12*finrank ℚ K*(2*depth G) ≤ exp (1000*log G) := by
    rw [show 1000*log G = (↑(1000:ℕ):ℝ)*log G by norm_num,exp_nat_mul,exp_log hx']
    rw [show 12*finrank ℚ K*(2*depth G) = 24*finrank ℚ K*depth G by ring]
    exact absorb hx (by decide) he
  have htol : exp (-(1000*log G)) = tolerance G := by
    unfold tolerance
    rw [exp_neg,show 1000*log G = (↑(1000:ℕ):ℝ)*log G by norm_num,
      exp_nat_mul,exp_log hx',←one_div]
  have ho := hG 2 Nat.prime_two G (G^2) 0 (2*depth G) h₁ h₂ h₃
  rw [htol] at ho
  obtain ⟨V,hV,h₄,h₅,_⟩ := ho
  have hw (i : Fin (k+1)) : V.clock.level i ≤ G := (hV i).trans h'
  exact ⟨V,⟨hM,ha,hw _,hh⟩,hw,h₄,by linarith only [h₅],
    V.display (tolerance_le hg) hx'.le (hw _) (hs.trans h₄)⟩

#print axioms place
end ErdosWoods.Comparison.Orders.Tree.Tuning
