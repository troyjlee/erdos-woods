import OrdersMixedDescent

/-!
# Passing a change of inputs through a bilinear gate

Subtract the scaled old product from the new product. The two
summands have one warm input each, so the loss only depends on depth,
with no charge proportional to the number of output tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I : Sector} {a : Angle} {s t H C J γ β : ℝ}


variable {D : Type} [CommRing D] [Finite D]
variable {b : Type} [Fintype b]

def dye (W : World L) (d : D) : Signal W D := fun _ _ => d

namespace Digit
variable {x y u v : Signal W D}

theorem half_left (ht : 0 ≤ t) {α β : D}
    (h : Warm W a.left (3*t) x) (k : Warm W a.right 0 y) :
    Seen W a t (dye W α * x * y * dye W β) := by
  let f : D → D → D := fun x y => α*x*y*β
  have hh : Warm W a.left (2*t+t) x := by rwa [show 2*t+t = 3*t by ring]
  have hk : Warm W a.right (0+0) y := by simpa
  exact (hh.side (a:=a) (b:=false) (by nlinarith [mul_le_mul_of_nonneg_right a.small ht])).combine
    (hk.side (a:=a) (b:=true) (by simp))
    (by rw [max_self, add_zero]; exact le_max_left _ _) (fun _ => f)

theorem half_right (ht : 0 ≤ t) {α β : D}
    (h : Warm W a.left 0 x) (k : Warm W a.right (3*t) y) :
    Seen W a t (dye W α * x * y * dye W β) := by
  let f : D → D → D := fun x y => α*x*y*β
  have hh : Warm W a.left (0+0) x := by simpa
  have hk : Warm W a.right (2*t+t) y := by rwa [show 2*t+t = 3*t by ring]
  exact (hh.side (a:=a) (b:=false) (by simp)).combine
    (hk.side (a:=a) (b:=true) (by nlinarith [mul_le_mul_of_nonneg_right a.small ht]))
    (by rw [max_self, zero_add]; exact le_max_left _ _) (fun _ => f)

theorem product_change (ht : 0 ≤ t) {α β c : D}
    (hu : Warm W a.left 0 u) (hy : Warm W a.right 0 y)
    (hx : Warm W a.left (3*t) (x - dye W α * u))
    (hv : Warm W a.right (3*t) (y - dye W β * v)) :
    Seen W a t (dye W c*x*y - dye W (α*β) * (dye W c*u*v)) := by
  have h₁ := half_left (α:=c) (β:=1) ht hx hy
  have h₂ := half_right (α:=c) (β:=α) ht hu hv
  refine (h₁.add h₂).congr (Eventually.of_forall fun i => funext fun w => ?_)
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,dye]
  ring

def poly (M : b → b → D) (x y : b → Signal W D) :=
  ∑ p : b × b, dye W (M p.1 p.2) * x p.1 * y p.2

theorem gate_change {α β : D} {x y u v : b → Signal W D}
    {z z' : Signal W D} {M : b → b → D}
    (ht : 0 ≤ t) (hT : t ≤ H) (hC : t ≤ C)
    (hu : ∀ i, Warm W a.left 0 (u i)) (hy : ∀ i, Warm W a.right 0 (y i))
    (hx : ∀ i, Warm W a.left (3*t) (x i - dye W α * u i))
    (hv : ∀ i, Warm W a.right (3*t) (y i - dye W β * v i))
    (hp : Projects W a H (poly M x y) z)
    (hq : Projects W a C (poly M u v) z') :
    Warm W a.mid t (z - dye W (α*β) * z') := by
  have hv' : Projects W a t (poly M u v) z' := by
    refine ⟨hq.typed,hq.floor,?_⟩
    exact hq.seen.mono (Probe.mask_mono a.mid_le (by simp [hC]))
  have hu' : Projects W a t (poly M x y) z := by
    refine ⟨hp.typed,hp.floor,?_⟩
    exact hp.seen.mono (Probe.mask_mono a.mid_le (by simp [hT]))
  apply (hu'.sub (hv'.map (AddMonoidHom.mulLeft (α*β)))).move le_rfl
  change Seen W a t (poly M x y - dye W (α*β) * poly M u v)
  rw [poly,poly,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact World.has_sum fun p _ => product_change ht (hu p.1) (hy p.2) (hx p.1) (hv p.2)

#print axioms gate_change
end Digit
end ErdosWoods.Comparison.Orders.Tree
