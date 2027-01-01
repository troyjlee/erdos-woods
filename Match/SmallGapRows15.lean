import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 7 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_7_131072 : Passed 7 131072 13 := ⟨by decide +kernel⟩
private theorem row_7_139264 : Passed 7 139264 13 := ⟨by decide +kernel⟩
private theorem row_7_147456 : Passed 7 147456 13 := ⟨by decide +kernel⟩
private theorem row_7_155648 : Passed 7 155648 13 := ⟨by decide +kernel⟩
private theorem row_7_163840 : Passed 7 163840 13 := ⟨by decide +kernel⟩
private theorem row_7_172032 : Passed 7 172032 13 := ⟨by decide +kernel⟩
private theorem row_7_180224 : Passed 7 180224 13 := ⟨by decide +kernel⟩
private theorem row_7_188416 : Passed 7 188416 13 := ⟨by decide +kernel⟩
private theorem row_7_196608 : Passed 7 196608 13 := ⟨by decide +kernel⟩
private theorem row_7_204800 : Passed 7 204800 13 := ⟨by decide +kernel⟩
private theorem row_7_212992 : Passed 7 212992 13 := ⟨by decide +kernel⟩
private theorem row_7_221184 : Passed 7 221184 13 := ⟨by decide +kernel⟩
private theorem row_7_229376 : Passed 7 229376 13 := ⟨by decide +kernel⟩
private theorem row_7_237568 : Passed 7 237568 13 := ⟨by decide +kernel⟩
private theorem row_7_245760 : Passed 7 245760 13 := ⟨by decide +kernel⟩
private theorem row_7_253952 : Passed 7 253952 13 := ⟨by decide +kernel⟩

theorem base_7_131072 : Passed 7 131072 17 :=
  (join (join (join (join row_7_131072 row_7_139264) (join row_7_147456 row_7_155648))
      (join (join row_7_163840 row_7_172032) (join row_7_180224 row_7_188416)))
      (join (join (join row_7_196608 row_7_204800) (join row_7_212992 row_7_221184))
      (join (join row_7_229376 row_7_237568) (join row_7_245760 row_7_253952))))

end ErdosWoods.Three.SmallGap
