import Three.Ambient.Testing
import P.M36453

/-!
# Converting between integral and real Witt degrees

We compare the degrees on every monomial. The ordinary and local
weights are rescaled by p, the rational height weight by 38500000 p.
The external identifiers here refer to project 11 of Alpöge et al.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open w357961.w560388.w846893

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


def heights (i : Axis) : ℝ := (scaled i:ℝ) / 38500000

theorem standard_eq (p : ℕ) [Fact p.Prime] (j : Index) :
    (standard p j:ℝ) = w269440 (dep:=depth) p j * p := by
  have hp := (Fact.out : p.Prime).pos
  have pp : (p:ℝ) ≠ 0 := by positivity
  have hu := depth_le j.val.1
  have ht := j.property
  simp only [standard,w269440]
  rcases show (j.val.2 = 0 ∧ depth j.val.1 = 2) ∨
      (j.val.2 = 1 ∧ depth j.val.1 = 2) ∨ (j.val.2 = 0 ∧ depth j.val.1 = 1) by omega with
    ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [a,b]
  field_simp

def Normal (p : ℕ) (w : Index → ℕ) (ω : Axis → ℝ) (r : ℝ) : Prop :=
  ∀ j : Index, (w j:ℝ) = ω j.val.1 * w269440 (dep:=depth) p j * r

theorem plain_normal (p : ℕ) [Fact p.Prime] : Normal p (standard p) 1 p := by
  intro j
  simpa only [Pi.one_apply,one_mul] using standard_eq p j

theorem tau_normal (p : ℕ) [Fact p.Prime] :
    Normal p (tau p) heights (p * (38500000:ℝ)) := by
  intro j
  rw [tau,Nat.cast_mul,standard_eq,heights]
  ring

theorem set_normal (p : ℕ) [Fact p.Prime] (T : Finset Axis) :
    Normal p (onSet p T) (w502878 T) p := by
  intro j
  by_cases h : j.val.1 ∈ T <;> simp [onSet,h,w502878,standard_eq]

variable {w : Index → ℕ} {ω : Axis → ℝ} {r : ℝ}

omit [Fact p.Prime] in
theorem Normal.weight (hw : Normal p w ω r) (d : Index →₀ ℕ) :
    (Finsupp.weight w d:ℝ) = v957260 (dep:=depth) p ω d * r := by
  change _ = Finsupp.weight (fun j : Index => ω j.val.1 *
    w269440 (dep:=depth) p j) d * r
  simp only [Finsupp.weight_apply,Finsupp.sum,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_id,hw j,mul_assoc]

omit [Fact p.Prime] in
theorem ev_eq (a : Point p K) (P : RingAt K) :
    ev K depth a P = atPoint a P := by
  rw [ev,aeval_eq_eval]
  rfl

theorem shift_eq (a : Point p K) (P : RingAt K) :
    v159054 depth K a P = translate a P := rfl

end ErdosWoods.Three.Bridge
