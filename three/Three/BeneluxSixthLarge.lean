import Three.BeneluxSixthCheck

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 400000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

theorem large_checked : large = true := by decide +kernel

#print axioms large_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
