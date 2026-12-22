import OrdersDeck

/-!
# Exact cancellation of the digit comparison tariff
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


theorem link_bill (hu : 0 ≤ H+c) :
    (g.link L H c hs).UB ⊥ (Asymptotic.const u ((H+c)*(U.pack L H q hs).rate)) := by
  have h₁ (v : V) := Read.ub_finset_sup (d:=Finset.univ)
    fun (j : s.Leaf) _ => rise (L:=L)
      (g.diff_typed (L:=L) (H:=H) (hs:=hs) v j) hu
  have h₂ := Read.ub_finset_sup (d:=Finset.univ) fun v _ => h₁ v
  simp only [Finset.sup_bot,← map_sum] at h₂
  refine h₂.weaken (le_of_eq ?_)
  congr 1
  rw [Spectrum.rate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [q.same_mass,digits,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    Batch.Walk.rate, ← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,s.keys_sum hs]
  change I.mass * (H+c) * (↑(U.n v)*Real.log (Nat.card (U.F v))) = _
  simp only [pack]
  ring

def tether (R : Reading L A) (hs : s.height ≤ m) (hu : 0 ≤ H+c) :
    Spectrum.Tether (U.pack L H q hs) A where
  ground := R
  link := g.link L H c hs
  price := Asymptotic.const u ((H+c)*(U.pack L H q hs).rate)
  bill := g.link_bill hu

theorem decode {w : Signal W (X × (U.pack L H q hs).Inputs)}
    (hd : W.Sees (g.link L H c hs) w)
    (hb : W.At (up (H+c)) (fun i y => (w i y).2)) :
    W.Sees (g.tap L (H+c)) (fun i y => (w i y).1) := by
  refine World.sees_tap.mpr ⟨(World.assigns_prod.mp hd.assigns).1, World.at_pi.mpr fun v =>
    World.at_pi.mpr fun j => ?_⟩
  have eq := ((g.sees_link hd.assigns).mp hd v j).add (hb.map (fun _ => U.word L H q hs v j))
  convert eq using 1
  funext i y
  simp [diff]

theorem decodes {R : Reading L A} {ε : ℝ} (hu : 0 ≤ H+c)
    (hle : R.cost + Asymptotic.const u ((H+c)*(U.pack L H q hs).rate) ≤
       (R ⊔ g.tap L (H+c)).cost + Asymptotic.const u ε) :
    (g.tether R hs hu).Decodes c t (Asymptotic.const u ε) := by
  refine ⟨R ⊔ g.tap L (H+c),Read.tap (up (H+c)) (fun _ => id),hle,?_⟩
  apply Read.le_iff.mpr
  intro W w hw
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hw
  obtain ⟨hp,hd⟩ := World.sees_sup.mp h₁
  have ha := (World.sees_prod.mp hp).1
  have hb := (World.sees_tap.mp (World.sees_right.mp h₂).2).2
  exact World.sees_left.mpr ⟨hw.assigns,World.sees_sup.mpr ⟨ha,g.decode hd hb⟩⟩

#print axioms decodes
end Wires
end Deck
end ErdosWoods.Comparison.Orders.Tree
