import Three.BeneluxEndsCube11

/-! # The range s ≥ 500 X² -/

set_option autoImplicit false
set_option maxHeartbeats 42000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Cube
open Ten (Q)

theorem zone11_range {X s : ℤ} (hi : 65536≤X) (lo : 500*X^2≤s) :
    0 < zone11 (X^2) s ∧ zone11 (X^2) s < Q (X^2) s ^ 3 := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le lo
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hi
  refine ⟨?_,sub_pos.mp ?_⟩
  · unfold zone11;ring_nf;positivity
  · unfold zone11 Q;ring_nf;positivity

#print axioms zone11_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
