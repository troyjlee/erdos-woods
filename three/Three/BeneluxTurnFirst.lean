import Three.BeneluxTurnDivisors

/-! # The seventh remainder with small positive predecessor -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 600000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

theorem seventh_checked : rows seventh 2048 = true := by decide +kernel

#print axioms seventh_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
