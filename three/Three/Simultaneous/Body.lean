import Three.Simultaneous.Homogeneous

/-! # Degree and evaluation of the cleared auxiliary polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open Polynomial Orders ErdosWoods.Three.Witt
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {P : K[X][Y]} {f : K →+* R}
variable [Fact p.Prime] {s y₀ : WittVector p R}

def body (n : ℕ) (f : K →+* R) (s y : WittVector p R) (P : K[X][Y]) :=
  cleared p n f (lo s) (lo y) (top 55 s y) P

theorem body_at {F : Type*} [Field F] {z : K} (φ : R →+* F)
    (ok : CanClear p n P) (e : atX z P = 1) (nz : φ (lo s) ≠ 0)
    (ratio : φ (lo y₀) = φ (lo s)^55 * (φ.comp f) z) :
    φ (body n f s y₀ P) = φ (lo s)^n := by
  have u : φ (top 55 s y₀) = φ (lo s)^(56*p) * (φ (top 55 s y₀) / φ (lo s)^(56*p)) :=
    (mul_div_cancel₀ _ (pow_ne_zero _ nz)).symm
  rw [body,mapped ok f φ ratio u,at_constant e,mul_one]

theorem body_map {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S)
    (ok : CanClear p n P) {z : WittVector p S}
    (e : WittVector.map φ y₀ = (WittVector.map φ s)^55 * z) :
    φ (body n f s y₀ P) = φ (lo s)^n * pair (φ.comp f) (lo z) (hi z) P := by
  have u : φ (top 55 s y₀) = φ (lo s)^(56*p) * hi z := by
    rw [top_map,e,top_mul,lo_map]
  apply mapped ok f φ _ u
  rw [← lo_map,e,map_mul,map_pow,lo_map]

/-- The scales m=1 and m=100001 encode the ordinary and weighted bounds. -/
theorem body_cost {m : ℕ} (ok : CanClear p n P)
    (D : Size R) (base : ∀ z, D.le 0 (f z)) (hs : D.le m (lo s))
    (hs' : D.le (p*m) (hi s)) (hy : D.le (55*m) (lo y₀))
    (hy' : D.le (55*(p*m)) (hi y₀)) :
    D.le (n*m) (body n f s y₀ P) := by
  refine clear_degree ok D base hs hy (D.sub ?_ ?_)
  · exact D.mono (D.mul (D.pow hs p) hy') (by rw [Nat.mul_assoc];omega)
  exact D.mono (D.mul (D.mul (D.nat 55) (D.pow hy p)) hs')
    (by rw [Nat.mul_left_comm p 55,Nat.mul_assoc];omega)

theorem body_plain (ok : CanClear p n P) (D : Size R) (base : ∀ z, D.le 0 (f z))
    (hs : D.le 1 (lo s)) (hs' : D.le p (hi s)) (hy : D.le 1 (lo y₀))
    (hy' : D.le p (hi y₀)) : D.le n (body n f s y₀ P) := by
  simpa only [mul_one] using body_cost (m:=1) ok D base hs (by simpa only [mul_one] using hs')
    (D.mono hy (by omega)) (D.mono hy' (by omega))

#print axioms body_at
#print axioms body_map
#print axioms body_plain
end ErdosWoods.Three.Simultaneous
