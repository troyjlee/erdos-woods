import Three.BeneluxTurnDivisors

/-! # Completing the sixth remainder test above 3519 -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 600000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

theorem sixth_checked : rows sixth 149 = true := by decide +kernel

#print axioms sixth_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
