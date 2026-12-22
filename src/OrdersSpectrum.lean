import OrdersPlaybackInterpolation
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

/-!
# Independent residue-field calculations at all finite factors

A single gradient parameter b results in a decrement b/N at a
factor of length N. At the midpoint the increments from the
independent field computations add without loss.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]


structure Spectrum (L : Series u) (I : Sector) (H : ℝ) (V : Type) where
  n : V → ℕ
  F : V → Type
  [field : ∀ v, Field (F v)]
  [finite : ∀ v, Finite (F v)]
  group : ∀ v, Batch L I (n v) (F v)
  walk : ∀ v, Batch.Walk H (group v)

attribute [instance] Spectrum.field Spectrum.finite

namespace Spectrum
variable (P : Spectrum L I H V)

abbrev Inputs := ∀ v, (P.group v).X
abbrev env : Env P.Inputs := Env.pi fun v => (P.group v).env

def tune (c d b : ℝ) : Reading L P.env :=
  Read.pi fun v => (P.walk v).tune c d (b / P.n v)

def play (c d b t : ℝ) : Reading L P.env :=
  Read.pi fun v => Batch.play (P.walk v) c d (b / P.n v) t

def rate : ℝ := ∑ v, Batch.Walk.rate I (P.F v) (P.n v)
def slope : ℝ := ∑ v, (P.walk v).tilt / P.n v
def debit (t : ℝ) : Asymptotic u := ∑ v, (P.group v).charge t

theorem play_cost (hh : 0 ≤ H) (hc : 0 ≤ c) :
    (P.play c c 0 t).cost =
      (P.tune c 0 0).cost + Asymptotic.const u (c*P.rate) + P.debit t := by
  simp only [play,tune,rate,debit,Read.pi_cost,zero_div,Batch.play_cost _ hh hc,
    Finset.sum_add_distrib,Finset.mul_sum,map_sum]

theorem tune_cost (hh : 0 ≤ H+c) (hd : 0 ≤ d) (hb : b ≤ d) :
    (P.tune c d b).cost =
      (P.tune c 0 0).cost + Asymptotic.const u (d*P.rate - b*P.slope) := by
  have h (v : V) : b/P.n v * P.n v ≤ d := by
    rcases eq_or_ne (P.n v) 0 with eq|ne
    · simpa [eq] using hd
    · rwa [div_mul_cancel₀ _ (by exact_mod_cast ne : (P.n v:ℝ) ≠ 0)]
  simp only [tune,Read.pi_cost,rate,slope,Finset.mul_sum,zero_div,map_sub,map_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [(P.walk v).cost hh hd (h v),map_sub,div_mul_eq_mul_div,← mul_div_assoc]

theorem tune_interp (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (P.tune c d₀ b₀) (P.tune c d₂ b₂) (P.tune c d₁ b₁) := by
  refine Read.interp_finset_sup fun v _ =>
    Read.Interp.comap ((P.walk v).interp hd ?_) (Eventually.of_forall fun _ _ _ _ h => h v)
  rw [← add_div,hb,mul_div_assoc]

theorem play_interp (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (P.play c d₀ b₀ t) (P.play c d₂ b₂ t) (P.play c d₁ b₁ t) := by
  refine Read.interp_finset_sup fun v _ =>
    Read.Interp.comap (Batch.play_interp (P.walk v) hd ?_) (Eventually.of_forall fun _ _ _ _ h => h v)
  rw [← add_div,hb,mul_div_assoc]

#print axioms play_cost
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
