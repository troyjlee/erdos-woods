import OrdersPlaybackShift

/-!
# Affine cost of the varying input taps

The discrepancy readings at internal nodes contribute a fixed term.
Only the temperatures at the independent coordinates affect variations.
-/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

variable {W : World L} {H c d b α β γ : ℝ}
namespace Batch
variable {P : Batch L I n F}


namespace Walk

def tilt : {I : Sector} → {n : ℕ} → {P : Batch L I n F} → Walk H P → ℝ
  | I,n,_,.leaf _ _ => ∑ i : Fin n, (i.val:ℝ)*I.mass*Real.log (Nat.card F)
  | _,_,_,.fork l r => 2*(l.tilt+r.tilt)

def rate (I : Sector) (F : Type) (n : ℕ) : ℝ := I.mass*n*Real.log (Nat.card F)

theorem leaf_cost (hd : 0 ≤ d) (hb : b*n ≤ d) :
    ((leaf (F:=F) (L:=L) (H:=H) I n).tune c d b).cost =
      Asymptotic.const u (d*rate I F n - b*(leaf (F:=F) (L:=L) (H:=H) I n).tilt) := by
  let J (_ : Fin n) (_ : ι) := Env.atom I F
  let R (j : Fin n) : Read L (J j) := Read.tap (up (d-b*j)) (fun _ => id)
  have he : Env.atom I (Fin n → F) = Env.pi (fun _ : Fin n => Env.atom I F) :=
    Env.ext fun _ _ _ =>
      ⟨fun h i ht => congrFun (h ht) i,fun h ht => funext fun i => h i ht⟩
  have hcost := Read.cost_pi R
  have proj (j : Fin n) :
      ((R j).comap (fun _ x => x j) :
        Reading L (Env.pi (fun _ : Fin n => Env.atom I F))) =
        Read.tap (up (d-b*j)) (fun _ x => x j) := by
    apply Read.comap_tap
    exact Eventually.of_forall fun _ _ _ _ h => h j
  simp only [proj] at hcost
  have hprice (j : Fin n) : 0 ≤ d-b*j := by
    rcases le_total b 0 with hb'|hb'
    · linarith [mul_nonpos_of_nonpos_of_nonneg hb' (Nat.cast_nonneg (α:=ℝ) j.val)]
    · linarith [mul_le_mul_of_nonneg_left
        (show (j.val:ℝ) ≤ n by exact_mod_cast j.isLt.le) hb']
  change (Finset.univ.sup fun j : Fin n => Read.tap (up (d-b*j))
    (fun _ x => x j) : Reading L (Env.atom I (Fin n → F))).cost = _
  rw [he]
  refine hcost.trans ?_
  simp only [R,J,Read.cost_tap_atom,Asymptotic.mk_const,Cone.temp_up,Sector.width_const,
    max_eq_left (hprice _),← map_sum]
  congr 1
  rw [tilt,Finset.mul_sum]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,rate,mul_assoc]
  ring_nf

theorem pair_cost {P₁ : Batch L a.left n F} {P₂ : Batch L a.right n F}
    (l : Walk H P₁) (r : Walk H P₂) (hh : 0 ≤ H+c) :
    ((fork l r).tune c d b).cost =
      (l.tune c d (2*b)).cost + (r.tune c d (2*b)).cost +
      Asymptotic.const u (a.mid.mass*(H+c)*Real.log (Nat.card (Fin (2*n) → F))) := by
  rw [tune]
  exact (Fragment.base_cost a.mid_le (arms P₁ P₂).typed_polynomial hh _).trans
    (congrArg (· + _) (Read.cost_prod _ _))

theorem cost (T : Walk H P) (hh : 0 ≤ H+c) (hd : 0 ≤ d) (hb : b*n ≤ d) :
    (T.tune c d b).cost = (T.tune c 0 0).cost +
      Asymptotic.const u (d*rate I F n - b*T.tilt) := by
  induction T generalizing b with
  | leaf =>
    rw [leaf_cost hd hb,leaf_cost le_rfl (by simp)]
    simp
  | @fork a n P Q l r il ir =>
    have ht : 2*b*n ≤ d := by push_cast at hb; linarith
    rw [pair_cost _ _ hh, pair_cost _ _ hh, mul_zero, il ht, ir ht]
    have he : d*rate a.mid F (2*n) - b*(fork l r).tilt =
        (d*rate a.left F n - 2*b*l.tilt) + (d*rate a.right F n - 2*b*r.tilt) := by
      rw [tilt]
      simp only [rate,a.mass_left,a.mass_right,a.mass_mid]
      push_cast
      ring
    rw [he,map_add]
    abel

#print axioms cost
end Walk
end Batch
end ErdosWoods.Comparison.Orders.Tree
