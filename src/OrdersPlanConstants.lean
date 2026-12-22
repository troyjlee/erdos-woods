import OrdersLevelPlan

/-! # The fixed costs are dominated on a final segment -/
set_option maxRecDepth 10000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

variable (S : Setup K D s m B ε)


theorem late (x : ℝ) : ∀ᶠ G : ℕ in atTop, x ≤ G :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)

theorem late_all {J : Type} [Finite J] (x : J → ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ j, x j ≤ G := Filter.eventually_all.mpr (fun _ => late _)

structure Enough (G : ℕ) : Prop where
  strong : (12:ℝ) ≤ G
  ranks : (finrank ℚ K:ℝ) ≤ G
  digits : (Fintype.card (K →+* ℂ):ℝ) ≤ G
  two : (2:ℝ)^m ≤ G
  three : (3:ℝ)^m ≤ G
  seven : (7:ℝ)^m ≤ G
  order : (m:ℝ) ≤ G
  low : ∀ i, (S.low.m i:ℝ) ≤ G
  logs : ∀ i, log (Nat.card (Res (site S.low S.v i))) ≤ G
  places : (Fintype.card (Option S.low.ι):ℝ) ≤ G
  width : (G:ℝ)^99 ≤ S.base G ∧ S.base G ≤ (G:ℝ)^104
  size : 2^m*(2*S.size) ≤ G
  gates : (Circuit.gates s:ℝ) ≤ G
  leaves : (Fintype.card s.Leaf:ℝ) ≤ G
  height : (3:ℝ)^s.height ≤ G
  pad : 2*(s.height:ℝ) ≤ G
  pitchBound : (s.height:ℝ)^2 ≤ G

theorem enough : ∀ᶠ G : ℕ in atTop, Enough S G := by
  filter_upwards [late 12,late (finrank ℚ K),late (Fintype.card (K →+* ℂ)),
    late (2^m),late (3^m),late (7^m),late m,
    late_all (fun i => S.low.m i),late_all (fun i => log (Nat.card (Res (site S.low S.v i)))),
    late (Fintype.card (Option S.low.ι)),S.base_bounds,
    eventually_ge_atTop (2^m*(2*S.size)),late (Circuit.gates s),late (Fintype.card s.Leaf),
    late (3^s.height),late (2*(s.height:ℝ)),late ((s.height:ℝ)^2)]
    with G hg hK hd h₂ h₃ h₇ hm hi hl hp hw hs ht he hh hh' hh''
  exact ⟨hg,hK,hd,h₂,h₃,h₇,hm,hi,hl,hp,hw,hs,ht,he,hh,hh',hh''⟩

variable {S}
set_option exponentiation.threshold 750 in
theorem Enough.batch_bounds (h : Enough S G) :
    G^720 ≤ S.batch G ∧ S.batch G ≤ G^721 := by
  constructor
  · have := S.size_pos
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · exact (Nat.mul_le_mul_left _ h.size).trans_eq (pow_succ G 720).symm

theorem Enough.direction (h : Enough S G) :
    ∃ I, Nonempty (Direction (pitch G) s I) := by
  have hg : (10:ℝ) ≤ G := (by norm_num : (10:ℝ) ≤ 12).trans h.strong
  refine Direction.exists_direction (pitch_small hg) s ?_
  have hg₀ : (0:ℝ)<G := by linarith
  unfold pitch
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  have hp := power_le (by linarith : (1:ℝ) ≤ G) (by decide : 1 ≤ 1600)
  exact h.pitchBound.trans (by simpa using hp)

theorem Enough.trim (h : Enough S G) {a : ℕ} (ha : a ≤ G^100) :
    0 ≤ Family.width (v:=S.v) (m:=m) (D:=D) a ∧
      Family.width (v:=S.v) (m:=m) (D:=D) a ≤ (G:ℝ)^104 := by
  have ht : Family.width (v:=S.v) (m:=m) (D:=D) a = width₀ S.v m D 0 +
      whole m D a := by
    simp [Family.width,width₀,whole]
  have hl : 0 ≤ log D := log_nonneg (by exact_mod_cast S.low.gt.le)
  refine ⟨ht.symm ▸ add_nonneg (width₀_nonneg _ S.low.gt) (whole_nonneg S.low.gt),?_⟩
  refine le_trans ?_ h.width.2
  unfold Setup.base width₀ whole Family.width
  rw [Nat.cast_mul]
  gcongr

#print axioms enough
end ErdosWoods.Comparison.Orders.Tree.Tuning
