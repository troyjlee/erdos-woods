import Three.BeneluxTurnDivisors

/-! # The seventh remainder with small negative successor -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 600000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

theorem dual_checked : rows dual 2048 = true := by decide +kernel

#print axioms dual_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
