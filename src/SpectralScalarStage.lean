import SpectralInitial

/-!
# Scalar stages and the additive price of a common tap
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Relative
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {P : Prism p K}

open ErdosWoods.Comparison.Orders.Symmetric
namespace Initial
variable (b : Initial P)

def scalar (L : List (Slot p K)) : Stage P where
  main := []
  offset := L
  matrix _ := 1
  det _ := by rw [Matrix.det_one,map_one]; exact one_ne_zero
  flag := 1
  inv := 1
  left := by rw [Matrix.map_one _ (map_zero _) (map_one _),one_mul]
  right := by rw [Matrix.map_one _ (map_zero _) (map_one _),one_mul]
  phase := b.phase
  base := b.base
  base_teich := b.teich
  base_ne := b.ne
  z _ := 1
  teich _ := P.teich_one
  nz _ := by
    intro h
    exact one_ne_zero (α:=ℂ_[p]) (by simpa only [map_one,map_zero] using congrArg (P.ev b.phase) h)
  x := 0
  hist := ⟨_,_,History.start⟩

theorem scalar_cost (L : List (Slot p K)) (c : 𝓞 K) :
    (b.scalar L).cost 0 c = interaction P L + L.length * b.price +
      (L.map (fun s => P.w s (P.of c))).sum := by
  simp [Stage.cost,Stage.mass,scalar,price,expense,rank,J,meanContact,clearance,
    volumeWeight,prefixLoss]

theorem scalar_tap (L : List (Slot p K)) (k : Rows 0) :
    P.w (b.scalar L).phase ((b.scalar L).base * monomial (b.scalar L).z k) = b.price := by
  simp [scalar,monomial,price]

end Initial

theorem Stage.tap_add (b : Stage P) {n : ℕ} (k : Rows n) :
    P.w b.phase (b.base * monomial b.z k) =
      P.w b.phase b.base + P.w b.phase (monomial b.z k) := by
  apply P.w_mul (P.teich_ne b.base_teich b.base_ne _)
  rw [monomial,map_mul,map_pow,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (P.teich_ne (b.teich _) (b.nz _) _))
    (pow_ne_zero _ (P.teich_ne (b.teich _) (b.nz _) _))

#print axioms Initial.scalar_cost
#print axioms Stage.tap_add
end ErdosWoods.Comparison.Orders.Jet
