import Three.BeneluxSixthShort

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 650000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private theorem part0 : block mainTest 0 127 = true := by decide +kernel
private theorem part1 : block mainTest 127 127 = true := by decide +kernel
private theorem part2 : block mainTest 254 127 = true := by decide +kernel
private theorem part3 : block mainTest 381 127 = true := by decide +kernel
private theorem part4 : block mainTest 508 127 = true := by decide +kernel
private theorem part5 : block mainTest 635 127 = true := by decide +kernel
private theorem part6 : block mainTest 762 127 = true := by decide +kernel
private theorem part7 : block mainTest 889 127 = true := by decide +kernel
private theorem part8 : block mainTest 1016 127 = true := by decide +kernel
private theorem part9 : block mainTest 1143 127 = true := by decide +kernel
private theorem part10 : block mainTest 1270 127 = true := by decide +kernel
private theorem part11 : block mainTest 1397 127 = true := by decide +kernel
private theorem part12 : block mainTest 1524 127 = true := by decide +kernel
private theorem part13 : block mainTest 1651 127 = true := by decide +kernel
private theorem part14 : block mainTest 1778 127 = true := by decide +kernel
private theorem part15 : block mainTest 1905 127 = true := by decide +kernel

theorem short_checked {i : ℕ} (hi : i<2032) : mainTest i=true := by
  by_cases b0 : i<127
  · exact block_at (by omega) (by omega) part0
  by_cases b1 : i<254
  · exact block_at (by omega) (by omega) part1
  by_cases b2 : i<381
  · exact block_at (by omega) (by omega) part2
  by_cases b3 : i<508
  · exact block_at (by omega) (by omega) part3
  by_cases b4 : i<635
  · exact block_at (by omega) (by omega) part4
  by_cases b5 : i<762
  · exact block_at (by omega) (by omega) part5
  by_cases b6 : i<889
  · exact block_at (by omega) (by omega) part6
  by_cases b7 : i<1016
  · exact block_at (by omega) (by omega) part7
  by_cases b8 : i<1143
  · exact block_at (by omega) (by omega) part8
  by_cases b9 : i<1270
  · exact block_at (by omega) (by omega) part9
  by_cases b10 : i<1397
  · exact block_at (by omega) (by omega) part10
  by_cases b11 : i<1524
  · exact block_at (by omega) (by omega) part11
  by_cases b12 : i<1651
  · exact block_at (by omega) (by omega) part12
  by_cases b13 : i<1778
  · exact block_at (by omega) (by omega) part13
  by_cases b14 : i<1905
  · exact block_at (by omega) (by omega) part14
  exact block_at (by omega) (by omega) part15

#print axioms short_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
