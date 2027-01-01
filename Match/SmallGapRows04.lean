import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_262144 : Passed 3 262144 13 := ⟨by decide +kernel⟩
private theorem row_3_270336 : Passed 3 270336 13 := ⟨by decide +kernel⟩
private theorem row_3_278528 : Passed 3 278528 13 := ⟨by decide +kernel⟩
private theorem row_3_286720 : Passed 3 286720 13 := ⟨by decide +kernel⟩
private theorem row_3_294912 : Passed 3 294912 13 := ⟨by decide +kernel⟩
private theorem row_3_303104 : Passed 3 303104 13 := ⟨by decide +kernel⟩
private theorem row_3_311296 : Passed 3 311296 13 := ⟨by decide +kernel⟩
private theorem row_3_319488 : Passed 3 319488 13 := ⟨by decide +kernel⟩
private theorem row_3_327680 : Passed 3 327680 13 := ⟨by decide +kernel⟩
private theorem row_3_335872 : Passed 3 335872 13 := ⟨by decide +kernel⟩
private theorem row_3_344064 : Passed 3 344064 13 := ⟨by decide +kernel⟩
private theorem row_3_352256 : Passed 3 352256 13 := ⟨by decide +kernel⟩
private theorem row_3_360448 : Passed 3 360448 13 := ⟨by decide +kernel⟩
private theorem row_3_368640 : Passed 3 368640 13 := ⟨by decide +kernel⟩
private theorem row_3_376832 : Passed 3 376832 13 := ⟨by decide +kernel⟩
private theorem row_3_385024 : Passed 3 385024 13 := ⟨by decide +kernel⟩

theorem base_3_262144 : Passed 3 262144 17 :=
  (join (join (join (join row_3_262144 row_3_270336) (join row_3_278528 row_3_286720))
      (join (join row_3_294912 row_3_303104) (join row_3_311296 row_3_319488)))
      (join (join (join row_3_327680 row_3_335872) (join row_3_344064 row_3_352256))
      (join (join row_3_360448 row_3_368640) (join row_3_376832 row_3_385024))))

end ErdosWoods.Three.SmallGap
