import Three.BeneluxSeventhCheck

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 400000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Sixth

private theorem rows0 : block large 2161450 75 = true := by decide +kernel
private theorem rows1 : block large 2161525 75 = true := by decide +kernel
private theorem rows2 : block large 2161600 75 = true := by decide +kernel
private theorem rows3 : block large 2161675 75 = true := by decide +kernel
private theorem rows4 : block large 2161750 75 = true := by decide +kernel
private theorem rows5 : block large 2161825 75 = true := by decide +kernel
private theorem rows6 : block large 2161900 75 = true := by decide +kernel
private theorem rows7 : block large 2161975 75 = true := by decide +kernel
private theorem rows8 : block large 2162050 75 = true := by decide +kernel
private theorem rows9 : block large 2162125 75 = true := by decide +kernel
private theorem rows10 : block large 2162200 75 = true := by decide +kernel
private theorem rows11 : block large 2162275 75 = true := by decide +kernel
private theorem rows12 : block large 2162350 75 = true := by decide +kernel
private theorem rows13 : block large 2162425 75 = true := by decide +kernel
private theorem rows14 : block large 2162500 75 = true := by decide +kernel
private theorem rows15 : block large 2162575 75 = true := by decide +kernel
private theorem rows16 : block large 2162650 75 = true := by decide +kernel
private theorem rows17 : block large 2162725 75 = true := by decide +kernel
private theorem rows18 : block large 2162800 75 = true := by decide +kernel
private theorem rows19 : block large 2162875 75 = true := by decide +kernel
private theorem rows20 : block large 2162950 75 = true := by decide +kernel
private theorem rows21 : block large 2163025 36 = true := by decide +kernel

theorem large_checked {u : ℕ} (lo : 2161450≤u) (hi : u<2163061) : large u = true := by
  by_cases e0 : u < 2161525
  · exact block_at (by omega) e0 rows0
  by_cases e1 : u < 2161600
  · exact block_at (by omega) e1 rows1
  by_cases e2 : u < 2161675
  · exact block_at (by omega) e2 rows2
  by_cases e3 : u < 2161750
  · exact block_at (by omega) e3 rows3
  by_cases e4 : u < 2161825
  · exact block_at (by omega) e4 rows4
  by_cases e5 : u < 2161900
  · exact block_at (by omega) e5 rows5
  by_cases e6 : u < 2161975
  · exact block_at (by omega) e6 rows6
  by_cases e7 : u < 2162050
  · exact block_at (by omega) e7 rows7
  by_cases e8 : u < 2162125
  · exact block_at (by omega) e8 rows8
  by_cases e9 : u < 2162200
  · exact block_at (by omega) e9 rows9
  by_cases e10 : u < 2162275
  · exact block_at (by omega) e10 rows10
  by_cases e11 : u < 2162350
  · exact block_at (by omega) e11 rows11
  by_cases e12 : u < 2162425
  · exact block_at (by omega) e12 rows12
  by_cases e13 : u < 2162500
  · exact block_at (by omega) e13 rows13
  by_cases e14 : u < 2162575
  · exact block_at (by omega) e14 rows14
  by_cases e15 : u < 2162650
  · exact block_at (by omega) e15 rows15
  by_cases e16 : u < 2162725
  · exact block_at (by omega) e16 rows16
  by_cases e17 : u < 2162800
  · exact block_at (by omega) e17 rows17
  by_cases e18 : u < 2162875
  · exact block_at (by omega) e18 rows18
  by_cases e19 : u < 2162950
  · exact block_at (by omega) e19 rows19
  by_cases e20 : u < 2163025
  · exact block_at (by omega) e20 rows20
  exact block_at (by omega) (by omega) rows21

#print axioms large_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
