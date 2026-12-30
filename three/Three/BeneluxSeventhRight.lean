import Three.BeneluxSeventhSign

set_option autoImplicit false
set_option maxHeartbeats 600000000
set_option maxRecDepth 9500
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Sixth

private theorem rows0 : block behind 0 512 = true := by decide +kernel
private theorem rows1 : block behind 512 512 = true := by decide +kernel
private theorem rows2 : block behind 1024 512 = true := by decide +kernel
private theorem rows3 : block behind 1536 512 = true := by decide +kernel
private theorem rows4 : block behind 2048 512 = true := by decide +kernel
private theorem rows5 : block behind 2560 512 = true := by decide +kernel
private theorem rows6 : block behind 3072 512 = true := by decide +kernel
private theorem rows7 : block behind 3584 512 = true := by decide +kernel
private theorem rows8 : block behind 4096 512 = true := by decide +kernel
private theorem rows9 : block behind 4608 512 = true := by decide +kernel
private theorem rows10 : block behind 5120 512 = true := by decide +kernel
private theorem rows11 : block behind 5632 512 = true := by decide +kernel
private theorem rows12 : block behind 6144 512 = true := by decide +kernel
private theorem rows13 : block behind 6656 512 = true := by decide +kernel
private theorem rows14 : block behind 7168 512 = true := by decide +kernel
private theorem rows15 : block behind 7680 512 = true := by decide +kernel

theorem behind_all {i : ℕ} (hi : i<8192) : behind i = true := by
  by_cases e0 : i < 512
  · exact block_at (by omega) e0 rows0
  by_cases e1 : i < 1024
  · exact block_at (by omega) e1 rows1
  by_cases e2 : i < 1536
  · exact block_at (by omega) e2 rows2
  by_cases e3 : i < 2048
  · exact block_at (by omega) e3 rows3
  by_cases e4 : i < 2560
  · exact block_at (by omega) e4 rows4
  by_cases e5 : i < 3072
  · exact block_at (by omega) e5 rows5
  by_cases e6 : i < 3584
  · exact block_at (by omega) e6 rows6
  by_cases e7 : i < 4096
  · exact block_at (by omega) e7 rows7
  by_cases e8 : i < 4608
  · exact block_at (by omega) e8 rows8
  by_cases e9 : i < 5120
  · exact block_at (by omega) e9 rows9
  by_cases e10 : i < 5632
  · exact block_at (by omega) e10 rows10
  by_cases e11 : i < 6144
  · exact block_at (by omega) e11 rows11
  by_cases e12 : i < 6656
  · exact block_at (by omega) e12 rows12
  by_cases e13 : i < 7168
  · exact block_at (by omega) e13 rows13
  by_cases e14 : i < 7680
  · exact block_at (by omega) e14 rows14
  exact block_at (by omega) (by omega) rows15

#print axioms behind_all
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
