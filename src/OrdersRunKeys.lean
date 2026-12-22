import OrdersFieldKeys

/-!
# From a projected ring product to digit attestation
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

variable {W : World L} {s : Shape} {η H c B₀ z : ℝ} {k m : ℕ}
variable {q : Direction η s I} {ht : s.height ≤ m}

namespace Batch
variable {D : Type} [CommRing D] [Finite D] {N : ℕ} {p : Digit D F N}
variable {b : ℝ}
variable {w : Signal W (raw L F H k m q ht).X}

theorem warmed (h₀ : 0 ≤ b) (pay : B₀ ≤ b) (hd : b*size k m ≤ z)
    (h : W.Sees ((track L F H k m q ht).tune c z b) w) (j : s.Leaf) :
    W.At (up B₀) (fun i y => source L F H k m q ht j (w i y)) := by
  induction q generalizing m b with
  | leaf I hm =>
    have aux (m : ℕ) (x : Signal W (Fin (size k m) → F))
        (hd : b * size k m ≤ z)
        (hx : W.Sees ((Walk.leaf (H:=H) I _).tune c z b) x) : W.At (up B₀) x := by
      rw [World.at_pi]
      intro i
      refine ((Walk.leaf_sees hx.assigns).mp hx i).cool ?_
      simp
      have hl : (i.val:ℝ)+1 ≤ size k m := by exact_mod_cast i.isLt
      linarith [mul_le_mul_of_nonneg_left hl h₀]
    cases m
    · exact aux 0 w hd h
    · exact aux _ w hd h
  | @fork l r a ha u v L₁ R₁ =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ m =>
      have hb : 2*b * size k m ≤ z := by rw [size] at hd; push_cast at hd; linarith
      have hv := (Walk.pair_sees (track L F H k m u (childL ht))
        (track L F H k m v (childR ht)) h.assigns).mp h
      rcases (show l.Leaf ⊕ r.Leaf from j) with j|j
      · exact L₁ (ht:=childL ht) (by positivity) (by linarith) hb hv.1 j
      · exact R₁ (ht:=childR ht) (by positivity) (by linarith) hb hv.2.1 j

def Product (W : World L) (H : ℝ) : {s : Shape} → {I : Sector} → Direction η s I →
    (s.Leaf → Signal W D) → Signal W D → Prop
  | _,_,.leaf _ _,x,y => y = x ()
  | _,_,.fork a _ l r,x,y =>
      ∃ y₁ y₂, Product W H l (fun j => x (.inl j)) y₁ ∧
        Product W H r (fun j => x (.inr j)) y₂ ∧ Digit.Projects W a H (y₁*y₂) y

variable {x : s.Leaf → Signal W D} {y : Signal W D}

theorem attests (prod : Product W (H+c) q x y)
    (warm : ∀ j, Warm W (q.sector j) B₀ (x j))
    (link : ∀ (j : s.Leaf) (a : Fin (s.keys k m j)), Warm W (q.sector j) (H+c)
      ((fun i z => p.readDigit (x j i z) a) -
      (fun i z => source L F H k m q ht j (w i z) a))) :
    (track L F H k m q ht).Attests p B₀ (H+c) w y := by
  induction q generalizing m y with
  | leaf I hm =>
    rw [Product] at prod
    subst y
    cases m
    · exact ⟨warm (),link ()⟩
    · exact ⟨warm (),link ()⟩
  | @fork l r a ha u v il ir =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ m =>
      rw [Product] at prod
      obtain ⟨z₁,z₂,h₁,h₂,h₃⟩ := prod
      exact ⟨z₁,z₂,
        il (ht:=childL ht) (w:=fun i z => (w i z).1.1) h₁ (fun j => warm (.inl j))
          (fun j => link (.inl j)),
        ir (ht:=childR ht) (w:=fun i z => (w i z).1.2) h₂ (fun j => warm (.inr j))
          (fun j => link (.inr j)),h₃⟩

#print axioms warmed
#print axioms attests
end Batch
end ErdosWoods.Comparison.Orders.Tree
