import OrdersLinkCost

/-!
# Transmission from the linked leaf words

The lower bound on all the independent digit temperatures allows
non-residue input digits to depend on every local factor at that
leaf. A single saturated tap on each difference is sufficient.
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

variable {s : Shape} {m : ℕ} {η : ℝ}
variable {q : Direction η s I} {hs : s.height ≤ m}

namespace Deck
variable (U : Deck V m)

namespace Wires
variable {U} (g : Wires U q A)

variable {w : Signal W (X × (U.pack L H q hs).Inputs)}

theorem warm_word (p : Spectrum.Range (U.pack L H q hs) c t h)
    (hd : W.Sees (g.link L H c hs) w)
    (lo : 2*c ≤ z) (ht : W.Sees ((U.pack L H q hs).tune c z z) (fun i y => (w i y).2))
    (j : s.Leaf) (v : V) :
    W.At (up p.B) (fun i y => U.seed v j (g.leaf v j (w i y).1)) := by
  have h₀ := (World.sees_pi.mp ht) v
  have hz : 0 ≤ z := by linarith [p.C]
  have h₁ := (p.min_gradient v).trans (div_le_div_of_nonneg_right lo
    (Nat.cast_nonneg (α:=ℝ) _))
  have h₂ : z/(U.n v) * (U.n v) ≤ z :=
    (div_mul_cancel₀ _ (by exact_mod_cast U.nonzero v : (U.n v:ℝ) ≠ 0)).le
  have h₃ := Batch.warmed (q:=q) (ht:=hs) (L:=L) (F:=U.F v) (k:=U.k v)
    (H:=H) (c:=c) (b:=z/U.n v) (w:=fun i y => (w i y).2 v)
    (by positivity) h₁ h₂ h₀ j
  have hp := (g.sees_link hd.assigns).mp hd v j
  have le : p.B ≤ H+c := by linarith [p.top,p.direct,p.C,p.nonneg,p.boost]
  have hs' := (hp.cool (show ∀ r, temp r (up p.B) ≤ temp r (up (H+c)) by simpa using le)).add h₃
  convert hs' using 1
  funext i y
  simp [diff,word]

theorem warm_leaf (p : Spectrum.Range (U.pack L H q hs) c t h)
    (hd : W.Sees (g.link L H c hs) w)
    (lo : 2*c ≤ z) (ht : W.Sees ((U.pack L H q hs).tune c z z) (fun i y => (w i y).2))
    (j : s.Leaf) (v : V) :
    Warm W (q.sector j) p.B (fun i y => g.leaf v j (w i y).1) := by
  have ha := (World.assigns_prod.mp hd.assigns).1
  have hb := (World.at_pi (W:=W) (X:=fun v _ => U.digits v j)
    (x:=fun i y v => U.seed v j (g.leaf v j (w i y).1))).mpr
    (g.warm_word p hd lo ht j)
  exact ⟨ha.typed (Eventually.of_forall fun _ => g.typed v j),
    ha.zero.map (fun _ => g.leaf v j),
    hb.of_factors (Eventually.of_forall fun _ _ _ e =>
      g.recover _ _ _ (fun v => congrFun e v) v)⟩

def Projected (R : Reading L A) (t : ℝ) : Prop :=
  ∀ (W : World L) (w : Signal W X), W.Sees R w → ∀ v,
    Batch.Product W t q (fun j i y => g.leaf v j (w i y)) (fun i y => g.out v (w i y))

instance small (v : V) : Finite ((g.raw L H hs).D v) := U.small v

theorem attached (p : Spectrum.Range (U.pack L H q hs) c t h) {R : Reading L A}
    (hu : 0 ≤ H+c) (hp : g.Projected R (H+c)) :
    (g.raw L H hs).Attached (g.tether R hs hu) p := by
  intro W w z lo _ hw v
  obtain ⟨ha,hb⟩ := World.sees_sup.mp hw
  obtain ⟨hc,ht⟩ := World.sees_prod.mp ha
  apply Batch.attests (L:=L) (p:=U.p v) (H:=H) (k:=U.k v) (ht:=hs) (q:=q)
    (w:=fun i y => (w i y).2 v) (hp W _ hc v)
  · exact fun j => g.warm_leaf p hb lo ht j v
  · intro j a
    have h₀ := hb.assigns
    have ht := h₀.typed (Eventually.of_forall fun _ => g.diff_typed (L:=L) (H:=H) (hs:=hs) v j)
    have hw := (g.sees_link h₀).mp hb v j
    exact ⟨ht.map (fun _ x => x a), h₀.zero.map (fun _ x => g.diff L H hs v j x a),
      hw.map (fun _ x => x a)⟩

#print axioms attached
end Wires
end Deck
end ErdosWoods.Comparison.Orders.Tree
