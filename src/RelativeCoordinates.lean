import RelativeLayer
import LocalGlobal
import LocalAxes

/-!
# The relative matrix in the integral flag basis

Evaluate the entries in the dual numbers before removing the integral
scalar. In particular the determinant is a square of that same scalar,
independently of the flag and the column.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Matrix OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Descent
open ErdosWoods.Comparison.Orders.Symmetric
variable {p : Nat.Primes} {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K]
  {f : K →+* E} {P : Prism p K} {Q : Prism p E}

def coords (ι : E →+* ℂ_[p]) (C : Slot p K → Pairing (𝓞 E))
    (P : Prism p K) (F : FlagBasis (𝓞 K)) (i : Slot p K) : Pairing P.R :=
  relativeMatrix ι C P i * P.of.mapMatrix F.inverse

variable (ι : E →+* ℂ_[p]) (C : Slot p K → Pairing (𝓞 E))
  (m : Restriction f P Q) (U : Dual P) (V : Dual Q) (F : FlagBasis (𝓞 K)) (i : Slot p K)
include m U V

theorem coords_det :
    P.ev i (coords ι C P F i).det = ι ((scaled (C i)).det:E) := by
  let g := ι.comp (algebraMap (𝓞 E) E)
  have h : (P.ev i).mapMatrix (relativeMatrix ι C P i) = g.mapMatrix (scaled (C i)) := by
    ext a b
    exact ev_const U i (relative_value ι C m U V i a b)
  rw [coords,det_mul,← RingHom.map_det,F.det_inverse,map_one,mul_one,RingHom.map_det,
    h,← RingHom.map_det]
  rfl

theorem coords_dual (a b : Fin 2) :
    U.ev2 i (coords ι C P F i a b) =
      ⟨(ι (scaled (C i) a 0:E)) * i.2 (F.inverse 0 b:K) +
        ι (scaled (C i) a 1:E) * i.2 (F.inverse 1 b:K),0⟩ := by
  let g := TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]
  have H (j : Fin 2) :
      U.ev2 i (relativeMatrix ι C P i a j) = g (ι (scaled (C i) a j:E)) :=
    relative_value ι C m U V i a j
  have B (j : Fin 2) :
      U.ev2 i (P.of.mapMatrix F.inverse j b) = g (i.2 (F.inverse j b:K)) :=
    U.dualEv_const i _
  rw [coords,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,map_mul,H,B,H,B,
    ← map_mul,← map_mul,← map_add]
  rfl

omit m U V in
def extend {L : Type} [Field L] (ι : L →+* PadicAlgCl p.val) : L →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p.val) ℂ_[p]).comp ι

variable {x : Fin 2 → E} (T : IntegralPair x)

theorem coords_square (hC : C i = T.rows) :
    P.ev i (coords ι C P F i).det = (ι (T.multiplier:E))^2 := by
  rw [coords_det ι C m U V F i,hC,T.scaled_det]
  change ι ((algebraMap (𝓞 E) E) ((T.multiplier:𝓞 E)^2)) = _
  rw [map_pow,map_intCast,map_pow]

theorem coords_realized (hC : C i = T.rows)
    (ρ : E →+* PadicAlgCl p.val) (τ : K →+* PadicAlgCl p.val)
    (hi : i.2 = extend τ) {l : PadicAlgCl p.val} {X : Fin 2 → PadicAlgCl p.val}
    (hX : ∀ j, ρ (x j) = l*X j) :
    let B := F.map (τ.comp (algebraMap (𝓞 K) K))
    Realized U i (coords (extend ρ) C P F i)
      (extend ρ (T.multiplier:E) * (l:ℂ_[p])) (B.along X) (B.across X) := by
  dsimp only
  have e (u : PadicAlgCl p.val) : (u:ℂ_[p]) = algebraMap (PadicAlgCl p.val) ℂ_[p] u := rfl
  have d (u : 𝓞 K) : (u:K) = algebraMap (𝓞 K) K u := rfl
  constructor
  · rw [coords_dual _ C m U V F i,hC,hi,T.scaled_first,T.scaled_first]
    congr 1
    rw [show F.inverse 0 0 = F.d from rfl,show F.inverse 1 0 = -F.c from rfl]
    simp only [e,d,FlagBasis.along,FlagBasis.map,extend,RingHom.comp_apply,
      map_mul,hX,map_sub,map_neg]
    ring
  · rw [coords_dual _ C m U V F i,hC,hi,T.scaled_first,T.scaled_first]
    congr 1
    rw [show F.inverse 0 1 = -F.b from rfl,show F.inverse 1 1 = F.a from rfl]
    simp only [e,d,FlagBasis.across,FlagBasis.map,extend,RingHom.comp_apply,
      map_mul,hX,map_sub,map_neg]
    ring

#print axioms coords_realized
end ErdosWoods.Comparison.Orders.Relative
