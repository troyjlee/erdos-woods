import OrdersPlanConstants

/-! # Existence of a program with all the calibration bounds -/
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


theorem Setup.create [IsGalois ℚ K] {V : Palette D M A (tolerance G)}
    (hG : G = l^8) (hl : (12:ℝ) ≤ l) (h : Enough S G)
    (hV : Tile V) (hi : (Fintype.card ι:ℝ) ≤ G) (hk : 2*((k:ℝ)+1) ≤ G)
    (ht : whole m D l ≤ G) (he : (G:ℝ)^5700 ≤ exp (l/4))
    (hx : ∀ b : ℕ, 0 < b → b ≤ G^721 →
      Family.initialCost (s:=s) (b:=b) S.β S.R S.C S.c l +
        Palette.Instructions.excess G s k (tolerance G) ≤ margin l)
    (h₂ : 1/log 2 ≤ G) :
    Nonempty (Program S M A G l) := by
  have hg := h.strong
  have hg₀ : 0 < G := by exact_mod_cast (by linarith : (0:ℝ) < G)
  have hb := h.batch_bounds
  have hb₀ : (G:ℝ)^720 ≤ S.batch G := by exact_mod_cast hb.1
  have hb₁ : (S.batch G:ℝ) ≤ G^721 := by exact_mod_cast hb.2
  obtain ⟨F,hF⟩ := S.good (G^720) (by positivity)
  obtain ⟨I,⟨q⟩⟩ := h.direction
  have hi' := hV.count (by linarith) h.leaves h.ranks hi h₂
  have hw := hx (S.batch G) F.hb hb.2
  have hk' : (k:ℝ) ≤ G := by linarith
  have hc := hV.runs (by linarith) hk'
  refine ⟨hG,hl,hg,h.ranks,he,h.width.1,h.width.2,ht,hb₀,hb₁,F,hF,V,hV,I,q,
    pad (by linarith) h.pad,slack_atom (by linarith) hk,hi',hc,hw,
    display_error (by linarith) h.leaves h.ranks hk' hi',
    time_lower (by linarith) h.height,?_,?_,?_,?_⟩
  · intro a ha ha'
    exact deck_budget S.R F ha (by linarith) hb₁ (by exact_mod_cast ha') h.two
      h.low h.order h.three
  · intro a ha
    exact lag_error hg h.two h.order (h.trim ha).2 (h.trim ha).1 h.ranks
  · intro a ha ha'
    exact loss_small _ hg (deck_room S.R F ha (by linarith) hb₁
      (by exact_mod_cast ha') h.two h.low) h.seven h.logs h.places hb₀ I
  intro a ha
  have hs : margin l ≤ (G:ℝ) := by
    rw [hG,Nat.cast_pow]
    exact power_le (by linarith) (by decide)
  have hu : 0 ≤ Palette.Instructions.excess G s k (tolerance G) := by
    unfold Palette.Instructions.excess tolerance;positivity
  exact tail_small S.R S.β (by linarith) hb₁ h.digits h.gates (by positivity) he
    ((le_add_of_nonneg_right hu).trans (hw.trans hs)) (h.trim ha).2 h.leaves

theorem programs [IsGalois ℚ K] (S : Setup K (D*2) s m B ε)
    (A : Pattern K s k ι) (hM : Palette.InBounds M)
    (ha : ∀ a b (x : ℝ), x ∈ M.band a → x ∈ M.band b → a = b) :
    ∀ᶠ l : ℕ in atTop, Nonempty (Program S M A (l^8) l) := by
  have hd : 0 < D := by have := S.low.gt;omega
  filter_upwards [late 12,levels.eventually (enough S),levels.eventually (place A hd hM ha),
    levels.eventually (late (Fintype.card ι)),levels.eventually (late (2*((k:ℝ)+1))),
    whole_limit m (D*2),large 5700,init_margin S.β S.R s k S.C S.c,
    levels.eventually (late (1/log 2))] with l hl h ⟨V,hV⟩ hι hk ht he hc h₂
  exact S.create rfl hl h hV hι hk ht (by simpa only [Nat.cast_pow] using he) hc h₂

#print axioms programs
end ErdosWoods.Comparison.Orders.Tree.Tuning
