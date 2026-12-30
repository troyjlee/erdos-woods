import Three.BeneluxMassScreen

/-! # Kernel checks for the sixteen endpoint base pairs -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen

theorem row3_5 : scan 3 5 67 = true := by decide +kernel
theorem row3_7 : scan 3 7 67 = true := by decide +kernel
theorem row3_11 : scan 3 11 67 = true := by decide +kernel
theorem row3_13 : scan 3 13 67 = true := by decide +kernel
theorem row3_17 : scan 3 17 67 = true := by decide +kernel
theorem row3_19 : scan 3 19 67 = true := by decide +kernel
theorem row3_23 : scan 3 23 67 = true := by decide +kernel
theorem row3_29 : scan 3 29 67 = true := by decide +kernel
theorem row3_31 : scan 3 31 67 = true := by decide +kernel
theorem row3_37 : scan 3 37 67 = true := by decide +kernel
theorem row3_41 : scan 3 41 67 = true := by decide +kernel
theorem row3_43 : scan 3 43 67 = true := by decide +kernel
theorem row3_47 : scan 3 47 67 = true := by decide +kernel
theorem row3_53 : scan 3 53 67 = true := by decide +kernel
theorem row5_7 : scan 5 7 67 = true := by decide +kernel
theorem row5_11 : scan 5 11 67 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
