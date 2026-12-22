import OrdersExtendPrice

/-! # A common basal comparison at every position and every candidate -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α] [IsGalois ℚ K] {ρ : ℝ}

omit [IsGalois ℚ K] [Nonempty α] in
theorem depth_le (hH : 0 ≤ H) (hz : z + n*H ≤ u) (i : Fin n → α) :
    D.depth h z i ≤ u := by
  apply le_trans _ hz
  apply add_le_add le_rfl
  simpa only [Tensor.depth,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] using
    sum_le_sum (s:=univ) fun a _ => (D.legal h hH a (i a)).2

def Baseline (t N u w z E : ℝ) (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H) :=
  ∀ (D : Instructions M A (V.clock.site none).resPrime symbol penalty H B n c)
    (p : Fin n) (b : Fin c) (ℓ : ℕ), (∃ i, ℓ ∣ q^i) →
    D.deviation p.val β A₀ x hh Z G t N u w z ℓ ≤
      (D.push p b (Face.identity hb hH)).deviation (p.val+1) β A₀ x hh Z G t N u w z ℓ + E

theorem baseline_eventually
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hN : t ≤ N) (hρ : 0 < ρ)
    (hsmall : SmallSteps (c:=c) V β A₀ x N r)
    (w z : ℝ) (hb : ∀ i, |column M A symbol penalty i| ≤ B)
    (hH : 0 ≤ H) (hz : z + n*H ≤ u) :
    ∀ᶠ g : ℝ in atTop, ∀ {U : ℝ} (Z : V.Display n c U g) (G : System K),
      Baseline V β A₀ x hh Z G t N u w z ((r+ρ)/(Fintype.card m*I.mass)) hb hH := by
  filter_upwards [eventually_all.mpr fun pick : Fin n → Fin c =>
    eventually_all.mpr fun p => eventually_all.mpr fun b =>
      extend_price (symbol:=symbol) V β A₀ x hh pick p b hd hw hu ht hN hρ hsmall] with g hg
  intro U Z G D p b ℓ hℓ
  have hp : D.op p.val p = 1 := by simp [op]
  have hcost := hg D.pick p b Z (Tensor.box_split p (D.op p.val) hp)
    (D.depth_le p.val hH hz) hℓ G
  obtain ⟨hm,hd,hg⟩ := D.next_identity p b hb hH
  have hT : timeline symbol (D.push p b (Face.identity hb hH)).pick (p.val+1) =
      Appended symbol D.pick p b :=
    funext fun i => D.next_train p b _ i
  simp only [deviation,discrepancy,price,matrix,depth,rate,hm,hd,hg,hT]
  rw [normalized,normalized]
  have hc : 0 < (Fintype.card (Fin n → α):ℝ) := by exact_mod_cast Fintype.card_pos
  have hu' : 0 < (Fintype.card m:ℝ)*I.mass :=
    mul_pos (by exact_mod_cast Fintype.card_pos) I.mass_pos
  have hmass := I.mass_pos
  unfold depth at hcost
  field_simp
  linarith only [hcost]

#print axioms baseline_eventually
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
