import Three.BeneluxSeventhCheck

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 400000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Sixth

private theorem rows0 : block small 0 255 = true := by decide +kernel
private theorem rows1 : block small 255 255 = true := by decide +kernel
private theorem rows2 : block small 510 255 = true := by decide +kernel
private theorem rows3 : block small 765 255 = true := by decide +kernel
private theorem rows4 : block small 1020 255 = true := by decide +kernel
private theorem rows5 : block small 1275 255 = true := by decide +kernel
private theorem rows6 : block small 1530 255 = true := by decide +kernel
private theorem rows7 : block small 1785 255 = true := by decide +kernel
private theorem rows8 : block small 2040 255 = true := by decide +kernel
private theorem rows9 : block small 2295 255 = true := by decide +kernel
private theorem rows10 : block small 2550 255 = true := by decide +kernel
private theorem rows11 : block small 2805 255 = true := by decide +kernel
private theorem rows12 : block small 3060 255 = true := by decide +kernel
private theorem rows13 : block small 3315 255 = true := by decide +kernel
private theorem rows14 : block small 3570 255 = true := by decide +kernel
private theorem rows15 : block small 3825 255 = true := by decide +kernel

theorem small_checked {i : ℕ} (hi : i<4080) : small i = true := by
  by_cases e0 : i < 255
  · exact block_at (by omega) e0 rows0
  by_cases e1 : i < 510
  · exact block_at (by omega) e1 rows1
  by_cases e2 : i < 765
  · exact block_at (by omega) e2 rows2
  by_cases e3 : i < 1020
  · exact block_at (by omega) e3 rows3
  by_cases e4 : i < 1275
  · exact block_at (by omega) e4 rows4
  by_cases e5 : i < 1530
  · exact block_at (by omega) e5 rows5
  by_cases e6 : i < 1785
  · exact block_at (by omega) e6 rows6
  by_cases e7 : i < 2040
  · exact block_at (by omega) e7 rows7
  by_cases e8 : i < 2295
  · exact block_at (by omega) e8 rows8
  by_cases e9 : i < 2550
  · exact block_at (by omega) e9 rows9
  by_cases e10 : i < 2805
  · exact block_at (by omega) e10 rows10
  by_cases e11 : i < 3060
  · exact block_at (by omega) e11 rows11
  by_cases e12 : i < 3315
  · exact block_at (by omega) e12 rows12
  by_cases e13 : i < 3570
  · exact block_at (by omega) e13 rows13
  by_cases e14 : i < 3825
  · exact block_at (by omega) e14 rows14
  exact block_at (by omega) (by omega) rows15

#print axioms small_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
