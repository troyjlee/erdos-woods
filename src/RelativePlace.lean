import RelativeCoordinates
import LocalPlace

/-!
# Realization at a finite place

Orient a slot at poles, remove the common clearing integer, and express
the two coordinates in the integral basis at the nearest twelfth root
when the flag moves. The only difference between the scalar valuation
and half the original determinant valuation is the explicit pole term.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)

def frameAt : FlagBasis (𝓞 r.coeff) :=
  if 0 < rate q v.resPrime.val then r.atRoot (r.nearest_pow v)
  else FlagBasis.identity _

def localFrame (b : Bool) : FlagBasis (PadicAlgCl v.resPrime) :=
  (r.frameAt v).map ((r.branch v.embedding b).comp (algebraMap (𝓞 r.coeff) r.coeff))

theorem localFrame_pos (b : Bool) (hw : 0 < rate q v.resPrime.val) :
    r.localFrame v b = r.axes v b := by rw [localFrame,frameAt,ite_eq_left hw]; rfl

theorem localFrame_zero (b : Bool) (hw : rate q v.resPrime.val = 0) :
    r.localFrame v b = FlagBasis.identity _ := by
  simp [localFrame,frameAt,hw,FlagBasis.map,FlagBasis.identity]

def embedded (x : Slot) (j : Fin 2) := v.embedding (r.oriented v x j)
def axisA (b : Bool) (x : Slot) := (r.localFrame v b).along (r.embedded v x)
def axisB (b : Bool) (x : Slot) := (r.localFrame v b).across (r.embedded v x)
def polePart (x : Slot) := if v.resPrime.val ∣ q.b then r.U^x.a else 1

theorem branch_extend (b : Bool) :
    r.branch (extend v.embedding) b = extend (r.branch v.embedding b) := by
  apply r.coeff_ext
  rw [r.branch_apply]
  change _ = algebraMap _ _ (r.branch v.embedding b r.alpha)
  rw [r.branch_apply]
  rfl

variable {s : Size} {x : Slot}

theorem mark_embedded (hq : q.Primitive) (x : Slot) (j : Fin 2) :
    v.embedding (r.mark x j) = v.embedding (r.polePart v x) * r.embedded v x j := by
  unfold embedded polePart
  split_ifs with h
  · rw [r.oriented_eq v x hq h,← map_mul,mul_inv_cancel_left₀ (pow_ne_zero _ (r.U_ne hq))]
  rw [oriented,ite_eq_right h,map_one,one_mul]

theorem pole_exact (hq : q.Primitive) (x : Slot) :
    VExact v.resPrime.val (v.embedding (r.polePart v x))
      (-(pole q v x / log v.resPrime.val)) := by
  rw [polePart]
  split_ifs with h
  · have h₁ := r.log_pole v x hq h
    rw [map_inv₀ v.abv,log_inv,neg_inj] at h₁
    have eq := VExact.of_log (p:=v.resPrime.val)
      ((map_ne_zero v.embedding).mpr (pow_ne_zero x.a (r.U_ne hq)))
    rwa [v.norm_embedding,h₁,neg_div] at eq
  rw [pole,nat_unit v h,log_one,neg_zero,mul_zero,zero_div,neg_zero,map_one]
  exact VExact.one

variable {P : Prism v.resPrime r.coeff} {Q : Prism v.resPrime E}
  (m : Restriction r.coeff.val.toRingHom P Q) (U : Dual P) (V : Dual Q)
  (C : OAI.NumberTheory.Beal.Jets.Slot v.resPrime r.coeff → Pairing (𝓞 E))

include m V in
theorem read_coords (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (hx : x ∈ s.slots) (i : ℕ) (b : Bool)
    (hC : C (i,r.branch (extend v.embedding) b) = r.packetRows x) :
    let j := (i,r.branch (extend v.embedding) b)
    let M := coords (extend v.embedding) C P (r.frameAt v) j
    ∃ (l : ℂ_[v.resPrime]) (z : ℝ),
      Realized U j M l (r.axisA v b x) (r.axisB v b x) ∧
      VExact v.resPrime.val l (z - pole q v x / log v.resPrime.val) ∧
      VExact v.resPrime.val (P.ev j M.det) (2*z) := by
  have hn := r.mark_ne hq small hx
  rw [packetRows,dite_eq_left hn] at hC
  let T := IntegralPair.make hn
  have hm := VExact.of_log (p:=v.resPrime.val)
    ((map_ne_zero (extend v.embedding)).mpr T.multiplier_cast)
  have hr := coords_realized C m U V (r.frameAt v) _ T hC v.embedding
    (r.branch v.embedding b) (r.branch_extend v b) (r.mark_embedded v hq x)
  refine ⟨_,_,hr,hm.mul (r.pole_exact v hq x).coe,?_⟩
  rw [coords_square _ C m U V _ _ T hC]
  simpa using hm.pow 2

#print axioms read_coords
end ErdosWoods.Comparison.Orders.Radicals
