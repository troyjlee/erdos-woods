import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 5 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_5_131072 : Passed 5 131072 13 := ⟨by decide +kernel⟩
private theorem row_5_139264 : Passed 5 139264 13 := ⟨by decide +kernel⟩
private theorem row_5_147456 : Passed 5 147456 13 := ⟨by decide +kernel⟩
private theorem row_5_155648 : Passed 5 155648 13 := ⟨by decide +kernel⟩
private theorem row_5_163840 : Passed 5 163840 13 := ⟨by decide +kernel⟩
private theorem row_5_172032 : Passed 5 172032 13 := ⟨by decide +kernel⟩
private theorem row_5_180224 : Passed 5 180224 13 := ⟨by decide +kernel⟩
private theorem row_5_188416 : Passed 5 188416 13 := ⟨by decide +kernel⟩
private theorem row_5_196608 : Passed 5 196608 13 := ⟨by decide +kernel⟩
private theorem row_5_204800 : Passed 5 204800 13 := ⟨by decide +kernel⟩
private theorem row_5_212992 : Passed 5 212992 13 := ⟨by decide +kernel⟩
private theorem row_5_221184 : Passed 5 221184 13 := ⟨by decide +kernel⟩
private theorem row_5_229376 : Passed 5 229376 13 := ⟨by decide +kernel⟩
private theorem row_5_237568 : Passed 5 237568 13 := ⟨by decide +kernel⟩
private theorem row_5_245760 : Passed 5 245760 13 := ⟨by decide +kernel⟩
private theorem row_5_253952 : Passed 5 253952 13 := ⟨by decide +kernel⟩

theorem base_5_131072 : Passed 5 131072 17 :=
  (join (join (join (join row_5_131072 row_5_139264) (join row_5_147456 row_5_155648))
      (join (join row_5_163840 row_5_172032) (join row_5_180224 row_5_188416)))
      (join (join (join row_5_196608 row_5_204800) (join row_5_212992 row_5_221184))
      (join (join row_5_229376 row_5_237568) (join row_5_245760 row_5_253952))))

end ErdosWoods.Three.SmallGap
