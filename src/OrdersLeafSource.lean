import OrdersTransparentCredit

/-!
# Uniform finite alphabets for the starting packets

The high digits need not be the digits of a chosen section. The
decoding equation only specifies the low block at each leaf.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}

open Real (exp log)
variable {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
variable {h ℓ R R₁ R₂ : ℝ} {m₀ : b → b → b → 𝓞 K}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}

variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {g : s.Leaf → ℝ}

abbrev Letters (U : Deck V m) (s : Shape) :=
  ∀ v, ∀ j : s.Leaf, U.digits v j

abbrev alphabet (U : Deck V m) (q : Direction η s I) : Env (Letters U s) :=
  Env.pi fun v => Env.pi fun j : s.Leaf => Env.atom (q.sector j) (U.digits v j)

structure Code (β : Module.Basis d ℤ (𝓞 K)) (m₀ : b → b → b → 𝓞 K)
    (U : Deck V m) (s : Shape) (g : s.Leaf → ℝ) where
  φ : ∀ v, b → 𝓞 K →+ U.D v
  multiplies : ∀ v, Correct (φ v) m₀
  lift : ∀ j : s.Leaf, (∀ v, U.digits v j) → b → 𝓞 K
  decode : ∀ j z v, U.seed v j (∑ i, φ v i (lift j z i)) = z v
  size : ∀ j z, Short β (lift j z) (g j)

theorem letters_cost (q : Direction η s I) (U : Deck V m) (L : ScaledModel v κ)
    (hs : s.height ≤ m) (ht : 0 ≤ H) :
    (Shadow.total L.series (alphabet U q) H).cost =
    Asymptotic.const L.U (H*Deck.Wires.capacity U I) := by
  unfold alphabet
  rw [Shadow.total_pi]
  simp only [Shadow.total_pi]
  simp only [Shadow.total,Read.cost_tap_atom,Asymptotic.mk_const,
    temp_up,Sector.width_const,max_eq_left ht,← map_sum]
  congr 1
  rw [Deck.Wires.capacity,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [q.same_mass,Deck.digits,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,s.keys_sum hs,Deck.n]
  ring

namespace Code
variable (D : Code β m₀ U s g)

def data (j : s.Leaf) (i : b) (x : Letters U s) := D.lift j (fun v => x v j) i

omit [NumberField K] in
theorem data_typed (q : Direction η s I) (j : s.Leaf) (i : b) :
    (alphabet U q).Typed (q.sector j) (D.data j i) := by
  intro x y he
  have e : (fun v => x v j) = (fun v => y v j) := funext fun v => he v j le_rfl
  exact congrArg (fun z => D.lift j z i) e

variable {C : Circuit K b ((alphabet U q).prod B) q}
variable (hc : Prepared C D.data β m₀ R ℓ M)

include hc in
theorem decoded (j : s.Leaf) (v : V) (x : Letters U s × Y) :
    C.keys U D.φ v j x = x.1 v j := by
  unfold keys reduce
  simp only [hc.terminals,data]
  exact D.decode j (fun t => x.1 t j) v

def encoding (hc : Prepared C D.data β m₀ R ℓ M) : C.Encoding U where
  φ := D.φ
  computes v := hc.table.checks (D.multiplies v)
  reads j x y h i := by
    have he : (fun v => x.1 v j) = (fun v => y.1 v j) := funext fun v =>
      (D.decoded hc j v x).symm.trans ((h v).trans (D.decoded hc j v y))
    rw [hc.terminals,hc.terminals]
    exact congrArg (fun z => D.lift j z i) he

include hc in
theorem read_letters (L : ScaledModel v κ) (H : ℝ) :
    (D.encoding hc).wires.tap L.series H =
      (Shadow.total L.series (alphabet U q) H).left (fun _ => B) := by
  unfold Shadow.total Read.left
  rw [Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  unfold Deck.Wires.tap
  congr 1
  exact funext fun _ => funext fun x => funext fun v => funext fun j => D.decoded hc j v x

end Code
end Circuit
end ErdosWoods.Comparison.Orders.Tree
