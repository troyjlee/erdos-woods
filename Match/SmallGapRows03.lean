import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_131072 : Passed 3 131072 13 := ⟨by decide +kernel⟩
private theorem row_3_139264 : Passed 3 139264 13 := ⟨by decide +kernel⟩
private theorem row_3_147456 : Passed 3 147456 13 := ⟨by decide +kernel⟩
private theorem row_3_155648 : Passed 3 155648 13 := ⟨by decide +kernel⟩
private theorem row_3_163840 : Passed 3 163840 13 := ⟨by decide +kernel⟩
private theorem row_3_172032 : Passed 3 172032 13 := ⟨by decide +kernel⟩
private theorem row_3_180224 : Passed 3 180224 13 := ⟨by decide +kernel⟩
private theorem row_3_188416 : Passed 3 188416 13 := ⟨by decide +kernel⟩
private theorem row_3_196608 : Passed 3 196608 13 := ⟨by decide +kernel⟩
private theorem row_3_204800 : Passed 3 204800 13 := ⟨by decide +kernel⟩
private theorem row_3_212992 : Passed 3 212992 13 := ⟨by decide +kernel⟩
private theorem row_3_221184 : Passed 3 221184 13 := ⟨by decide +kernel⟩
private theorem row_3_229376 : Passed 3 229376 13 := ⟨by decide +kernel⟩
private theorem row_3_237568 : Passed 3 237568 13 := ⟨by decide +kernel⟩
private theorem row_3_245760 : Passed 3 245760 13 := ⟨by decide +kernel⟩
private theorem row_3_253952 : Passed 3 253952 13 := ⟨by decide +kernel⟩

theorem base_3_131072 : Passed 3 131072 17 :=
  (join (join (join (join row_3_131072 row_3_139264) (join row_3_147456 row_3_155648))
      (join (join row_3_163840 row_3_172032) (join row_3_180224 row_3_188416)))
      (join (join (join row_3_196608 row_3_204800) (join row_3_212992 row_3_221184))
      (join (join row_3_229376 row_3_237568) (join row_3_245760 row_3_253952))))

end ErdosWoods.Three.SmallGap
