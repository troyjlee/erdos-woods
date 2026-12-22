import OrdersDigitLink

/-!
# Identifying field projections under zero extension

At any fork the field calculation has the exact length allowed by
the dyadic shares. Padding to the full length for use in the mixed
product over a uniformizer ring leaves every projection unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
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

variable {N : ℕ} {v w : Signal W (Fin n → F)}
variable {x : Signal W P.X}


omit [Finite F] in
theorem vector_mix (hn : n ≤ N) (j : ℕ) :
    Digit.mixed N (vector v) (vector w) j = Move.gate v w j := by
  funext i z
  let g (a b : ℕ) := if a+b=j then vector v a i z * vector w b i z else 0
  have sub := Finset.range_mono hn
  have r (a : ℕ) :
      ∑ b ∈ Finset.range n, g a b = ∑ b ∈ Finset.range N, g a b := by
    refine Finset.sum_subset sub fun b _ h => ?_
    simp only [Finset.mem_range,not_lt] at h
    simp [g,vector_hi w h]
  have l : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g a b) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g a b := by
    simp_rw [r]
    refine Finset.sum_subset sub fun a _ h => ?_
    simp only [Finset.mem_range,not_lt] at h
    simp [g,vector_hi v h]
  refine l.symm.trans ?_
  simp only [← Fin.sum_univ_eq_sum_range,g,vector_lo,Move.gate,Move.conv]

omit [Finite F] in
theorem gate_off (hj : 2*n ≤ N) : Move.gate v w N = 0 := by
  funext i z
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  exact ite_eq_right (by omega : a.val + b.val ≠ N)

def response (P : Batch L I n F) (x : Signal W P.X) :
    Signal W (Fin n → F) := fun i z => P.signal (x i z)

variable {P₁ : Batch L a.left n F} {P₂ : Batch L a.right n F}
variable {y : Signal W ((P₁.X × P₂.X) × (Fin (2*n) → F))}

def branch₁ (y : Signal W ((P₁.X × P₂.X) × (Fin (2*n) → F))) :
    Signal W (Fin n → F) := response P₁ (fun i z => (y i z).1.1)

def branch₂ (y : Signal W ((P₁.X × P₂.X) × (Fin (2*n) → F))) :
    Signal W (Fin n → F) := response P₂ (fun i z => (y i z).1.2)

theorem projects (l : Walk H P₁) (r : Walk H P₂)
    (hy : W.Sees ((Walk.fork l r).tune c d b) y) (hn : n ≤ N) (j : ℕ) :
    Digit.Projects W a (H+c)
      (Digit.mixed N (vector (branch₁ (P₁:=P₁) (P₂:=P₂) y))
        (vector (branch₂ (P₁:=P₁) (P₂:=P₂) y)) j)
      (vector (fun i z => (y i z).2) j) := by
  rw [vector_mix hn]
  rcases lt_or_ge j (2*n) with hj|hj
  · have q := ((Walk.pair_sees l r hy.assigns).mp hy).2.2
    have hv := World.assigns_atom.mp (World.assigns_prod.mp hy.assigns).2
    let k : Fin (2*n) := ⟨j,hj⟩
    rw [show j = k.val from rfl, vector_lo]
    exact ⟨hv.1.map (fun _ x => x k), hv.2.map (fun _ x => x k),
      (World.has_mask_pi (X:=fun _ _ => F) a.mid_le _).mp q k⟩
  · rw [vector_hi _ hj, gate_off hj]
    exact ⟨World.typed_zero,World.at_zero,by rw [sub_zero]; exact World.has_zero⟩

#print axioms projects
end Batch
end ErdosWoods.Comparison.Orders.Tree
