import SpectralReadAt

/-!
# Read the selected coordinate of the tensor in the shared context
-/

set_option autoImplicit false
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
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

omit [Nonempty α] in
theorem chart_matrix :
    ((D.push p b F).matrix (p.val+1)).submatrix (chart p α) (chart p α) =
      D.runMatrix p F.op := by
  apply Matrix.ext
  intro i j
  change Tensor.box ((D.push p b F).op (p.val+1))
    (Tensor.peel p (fun _ => α) (i.2,i.1))
    (Tensor.peel p (fun _ => α) (j.2,j.1)) = F.op i.2 j.2 * D.context p i.1 j.1
  have he : (fun l : {l // l ≠ p} => (D.push p b F).op (p.val+1) l) =
      (fun l : {l // l ≠ p} => D.op p.val l) :=
    funext fun l => (D.other p b F _ l.property).1.symm
  rw [Tensor.box_peel,he]
  simp only [context,op,push,Function.update_self,lt_add_one,ite_true]

omit [Nonempty α] in
theorem chart_depth (z : ℝ) :
    (fun i => (D.push p b F).depth (p.val+1) z (chart p α i)) = D.runDepth p z F.depth := by
  funext i
  change z + Tensor.depth ((D.push p b F).step (p.val+1))
    (Tensor.peel p (fun _ => α) (i.2,i.1)) = _
  have he : (fun l : {l // l ≠ p} => (D.push p b F).step (p.val+1) l) =
      (fun l : {l // l ≠ p} => D.step p.val l) :=
    funext fun l => (D.other p b F _ l.property).2.1.symm
  rw [Tensor.depth_peel,he,next_step]
  simp only [runDepth,initial,Tensor.profile]
  ring

omit [Nonempty α] [Nonempty m] in
theorem chart_price (t N u z : ℝ) (ℓ : ℕ) :
    (D.push p b F).cost (p.val+1) V β A₀ x hh Z G t N u z ℓ =
      D.observed p b V β A₀ x hh Z G id t N u z ℓ F.op F.depth /
        (Fintype.card m * I.mass * Fintype.card (Fin n → α)) - finrank ℚ K * (u*log ℓ) := by
  have hc : timeline symbol (D.push p b F).pick (p.val+1) = Appended symbol D.pick p b :=
    funext (D.next_train p b F)
  unfold cost price normalized
  rw [hc,V.press_submatrix β A₀ x _ hh Z G t N u ℓ _ _ (D.chart_matrix p b F),
    D.chart_depth]
  rfl


omit [Nonempty m] [DecidableEq α] in
theorem chart_sub (v v' hd : ℝ) :
    Fintype.card α * (v / (Fintype.card m * I.mass * Fintype.card (Fin n → α)) - hd -
      (v' / (Fintype.card m * I.mass * Fintype.card (Fin n → α)) - hd)) =
        (v - v') / (Fintype.card m * I.mass * Fintype.card (slices p α)) := by
  have hα : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←Fintype.card_congr (chart p α),Fintype.card_prod,Nat.cast_mul,sub_sub_sub_cancel_right,
    ←sub_div,←mul_assoc,←div_div]
  exact mul_div_cancel₀ _ hα

omit [Nonempty m] in
theorem chart_difference (t N u z : ℝ) (ℓ : ℕ) :
    Fintype.card α * D.difference p b F V β A₀ x hh Z G hb hH t N u z ℓ =
      D.readAt p b V β A₀ x hh Z G id t N u z ℓ F.op F.depth := by
  rw [difference,chart_price,chart_price,chart_sub (p:=p)]
  rfl

omit [Nonempty m] in
theorem chart_shift (t N u z a : ℝ) (ℓ : ℕ) :
    let J₀ := D.push p b (Face.identity hb hH)
    Fintype.card α * (J₀.cost (p.val+1) V β A₀ x hh Z G t N u (z+a) ℓ -
      J₀.cost (p.val+1) V β A₀ x hh Z G t N u z ℓ) =
      D.readAt p b V β A₀ x hh Z G id t N u z ℓ 1 (fun _ => a) := by
  dsimp only
  have he : D.runDepth p (z+a) (0 : α → ℝ) = D.runDepth p z (fun _ : α => a) := by
    funext i
    simp only [runDepth,initial,Tensor.profile,Pi.zero_apply]
    ring
  rw [chart_price,chart_price,chart_sub (p:=p)]
  simp only [readAt,changeAt,observed,
    show (Face.identity (P:=P) hb hH).depth = (0 : α → ℝ) from rfl,he]
  rfl

#print axioms chart_difference
#print axioms chart_shift

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
