import OrdersBlockTaps

/-! # Removing all earlier coordinates below a separating height -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]


/-- Read an integral functional in the literal residue alphabet. -/
def exposure (s : Jets.Slot p K) (j : ℕ) (v : r → 𝓞 K) (g : Strip b) :=
  (read T I s j (P.of ∘ v) g).pull (literals T r)

theorem exposure_zero (s : Jets.Slot p K) (j : ℕ) (g : Strip b) :
    exposure T I s j (0 : r → 𝓞 K) g = ⊥ := by
  rw [exposure,show P.of ∘ (0 : r → 𝓞 K) = 0 from funext fun _ => map_zero _,
    read_zero,pull_bot]

omit [LinearOrder β] in
theorem exposure_decompose (s : Jets.Slot p K) (j : ℕ) (v : Column N → 𝓞 K) (g : Strip b) :
    exposure T I s j v g ≤ Finset.univ.sup (fun h : β =>
      (exposure T I s j (fun a => v ⟨h,a⟩) g).pull
        (project N h (fun _ => ModO K (p.val^b.n)))) := by
  simp only [exposure,read,arithmetic_row]
  rw [form_project (m:=p.val^b.n) v]
  refine (pull_sum_le _ _ _).trans (Finset.sup_mono_fun ?_)
  intro h _
  exact (pull_pull ((T.jet I s j g).pull T.lit)
    (fun _ => form (p.val^b.n) (fun a => v ⟨h,a⟩))
    (project N h (fun _ => ModO K (p.val^b.n)))).symm.le

variable {A : Matrix r r (𝓞 K)} {B : Matrix r r P.R} [DecidableEq r]

theorem exposure_available (h : B * A.map P.of = 1)
    (d : r → ℝ) (he : ∀ k, g.Ceil (d k)) (s : Jets.Slot p K) (j : ℕ)
    (v : r → 𝓞 K) :
    exposure T I s j v g ≤ listen I r (p.val^b.n) A d := by
  refine le_trans ?_ (beneath T I A (fun _ => g) d he)
  apply pull_mono
  have hk := pull_mono (act T.C (A.map P.of)) (ambient_pull T I B g)
  rw [act_mul T.C,h,act_one T.C] at hk
  exact (read_le T I s j _ g).trans hk

variable (A' : (h : β) → Matrix (Rows (N h)) (Rows (N h)) (𝓞 K))
variable {B' : (h : β) → Matrix (Rows (N h)) (Rows (N h)) P.R}

/-- Strip separation permits lifting a row from its leading restriction:
the earlier coordinates are already covered by the taps, and the later
coordinates do not occur. -/
theorem exposure_leading (s : Jets.Slot p K) (j : ℕ) (h : β) (v : Column N → 𝓞 K)
    (hl : ∀ a, h < a.1 → v a = 0)
    (d : Column N → ℝ) (hd : ∀ a : Column N, a.1 < h → g.Ceil (d a))
    (hi : ∀ k, B' k * (A' k).map P.of = 1) :
    exposure T I s j v g ≤
      (exposure T I s j (fun a => v ⟨h,a⟩) g).pull
        (project N h (fun _ => ModO K (p.val^b.n))) ⊔
      listen I (Column N) (p.val^b.n) (Matrix.blockDiagonal' A') d := by
  refine (exposure_decompose T I s j v g).trans (Finset.sup_le fun k _ => ?_)
  rcases lt_trichotomy k h with hk|rfl|hk
  · apply le_sup_of_le_right
    refine le_trans (pull_mono _ ?_) (listen_project I A' d k)
    exact exposure_available T I (hi k) _ (fun a => hd ⟨k,a⟩ hk) _ _ _
  · exact le_sup_left
  · have hz : (fun a => v ⟨k,a⟩) = (0 : Rows (N k) → 𝓞 K) :=
      funext fun a => hl ⟨k,a⟩ hk
    rw [hz,exposure_zero,pull_bot]
    exact bot_le

#print axioms exposure_leading
end ErdosWoods.Comparison.Orders.Jet
