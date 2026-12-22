import OrdersPackedDigits
import OrdersPacketPrice

/-!
# One integral multiplication table in every ramified quotient
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Digit
open scoped Classical
variable {D F : Type} [CommRing D] [Field F] {N b n : ℕ} (p : Digit D F N)

variable {O : Type} [CommRing O] {δ : O} (f : O →+* D)

def twist (δ : O) (k i j : Fin b) : O :=
  if i.val+j.val=k.val then 1 else if i.val+j.val=k.val+b then δ else 0

def atom (b : ℕ) (i : Fin b) : O →+ p.Fiber b where
  toFun x := p.constant b (f x) * p.T b ^ i.val
  map_add' x y := by simp [map_add,add_mul]
  map_zero' := by simp

theorem atomic (hf : f δ = p.pi) (x y : O) (i j : Fin b) :
    (∑ k, p.atom f b k (twist δ k i j * x * y)) =
      p.atom f b i x * p.atom f b j y := by
  rcases lt_or_ge (i.val+j.val) b with h|h
  · let k : Fin b := ⟨i.val+j.val,h⟩
    rw [Finset.sum_eq_single k]
    · simp only [twist,k,ite_true,one_mul,atom,AddMonoidHom.coe_mk,
        ZeroHom.coe_mk,map_mul,pow_add]
      ring
    · intro z _ hz
      have he : i.val+j.val ≠ z.val := fun e => hz (Fin.ext e.symm)
      have ht : i.val+j.val ≠ z.val+b := by omega
      simp [twist,he,ht]
    · simp
  · let k : Fin b := ⟨i.val+j.val-b,by omega⟩
    have ht (k : Fin b) : i.val+j.val ≠ k.val := by omega
    have he : i.val+j.val = k.val+b := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp only [twist,ite_eq_right (ht k),ite_eq_left he,atom,AddMonoidHom.coe_mk,
        ZeroHom.coe_mk,map_mul,hf]
      have hz : p.T b^i.val * p.T b^j.val = p.T b^k.val * p.constant b p.pi := by
        rw [←pow_add,he,pow_add,p.T_eq]
      rw [←p.T_eq] at hz ⊢
      calc
        _ = p.constant b (f x) * p.constant b (f y) * (p.T b^k.val*p.T b^b) := by ring
        _ = _ := by rw [←hz]; ring
    · intro z _ hz
      have hu : i.val+j.val ≠ z.val+b := by
        intro h'
        exact hz (Fin.ext (by omega))
      simp [twist,ht z,hu]
    · simp

def coefficient (hb : 0 < b) (n : ℕ) (i : Fin b) : O →+ (p.ramify hb).Cut n :=
  (p.truncateRamified hb n).toAddMonoidHom.comp (p.atom f b i)

theorem multiply_rule (hf : f δ = p.pi) (hb : 0 < b) (n : ℕ) (x y : Fin b → O) :
    (∑ i, p.coefficient f hb n i
      (∑ j : Fin b × Fin b, twist δ i j.1 j.2 * x j.1 * y j.2)) =
      (∑ i, p.coefficient f hb n i (x i)) * (∑ i, p.coefficient f hb n i (y i)) := by
  simp only [map_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (map_sum (p.truncateRamified hb n) _ _).symm.trans
    ((congrArg (p.truncateRamified hb n) (p.atomic f hf (x i) (y j) i j)).trans (map_mul _ _ _))

theorem rows (hb : 0 < b) (n : ℕ) (x : Fin b → O) :
    ∑ i, p.coefficient f hb n i (x i) =
      p.truncateRamified hb n (p.pack b (f ∘ x)) := by
  unfold pack
  rw [map_sum]
  rfl

#print axioms multiply_rule
end ErdosWoods.Comparison.Orders.Tree.Digit
