import Match.DistanceTest

/-! # All odd pairs with product at most fifteen -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
namespace ErdosWoods.Three.OddDistance

theorem test_1_1 : sweep 1 1=true := by decide +kernel
theorem test_1_3 : sweep 1 3=true := by decide +kernel
theorem test_1_5 : sweep 1 5=true := by decide +kernel
theorem test_1_7 : sweep 1 7=true := by decide +kernel
theorem test_1_9 : sweep 1 9=true := by decide +kernel
theorem test_1_11 : sweep 1 11=true := by decide +kernel
theorem test_1_13 : sweep 1 13=true := by decide +kernel
theorem test_1_15 : sweep 1 15=true := by decide +kernel
theorem test_3_1 : sweep 3 1=true := by decide +kernel
theorem test_3_3 : sweep 3 3=true := by decide +kernel
theorem test_3_5 : sweep 3 5=true := by decide +kernel
theorem test_5_1 : sweep 5 1=true := by decide +kernel
theorem test_5_3 : sweep 5 3=true := by decide +kernel
theorem test_7_1 : sweep 7 1=true := by decide +kernel
theorem test_9_1 : sweep 9 1=true := by decide +kernel
theorem test_11_1 : sweep 11 1=true := by decide +kernel
theorem test_13_1 : sweep 13 1=true := by decide +kernel
theorem test_15_1 : sweep 15 1=true := by decide +kernel

end ErdosWoods.Three.OddDistance
