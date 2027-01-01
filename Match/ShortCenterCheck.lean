import Match.ShortCenterScan

/-! # Kernel calculations for small larger centers -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 60000000
namespace ErdosWoods.Three.ShortCenter

private theorem row_2 : row 2 = true := by decide +kernel
private theorem row_3 : row 3 = true := by decide +kernel
private theorem row_5 : row 5 = true := by decide +kernel
private theorem row_7 : row 7 = true := by decide +kernel
private theorem row_11 : row 11 = true := by decide +kernel
private theorem row_13 : row 13 = true := by decide +kernel
private theorem row_17 : row 17 = true := by decide +kernel
private theorem row_19 : row 19 = true := by decide +kernel
private theorem row_23 : row 23 = true := by decide +kernel
private theorem row_29 : row 29 = true := by decide +kernel
private theorem row_31 : row 31 = true := by decide +kernel
private theorem row_37 : row 37 = true := by decide +kernel
private theorem row_41 : row 41 = true := by decide +kernel
private theorem row_43 : row 43 = true := by decide +kernel
private theorem row_47 : row 47 = true := by decide +kernel
private theorem row_53 : row 53 = true := by decide +kernel
private theorem row_59 : row 59 = true := by decide +kernel
private theorem row_61 : row 61 = true := by decide +kernel
private theorem row_67 : row 67 = true := by decide +kernel
private theorem row_71 : row 71 = true := by decide +kernel
private theorem row_73 : row 73 = true := by decide +kernel
private theorem row_79 : row 79 = true := by decide +kernel
private theorem row_83 : row 83 = true := by decide +kernel
private theorem row_89 : row 89 = true := by decide +kernel
private theorem row_97 : row 97 = true := by decide +kernel
private theorem row_101 : row 101 = true := by decide +kernel
private theorem row_103 : row 103 = true := by decide +kernel
private theorem row_107 : row 107 = true := by decide +kernel
private theorem row_109 : row 109 = true := by decide +kernel
private theorem row_113 : row 113 = true := by decide +kernel
private theorem row_127 : row 127 = true := by decide +kernel
private theorem row_131 : row 131 = true := by decide +kernel
private theorem row_137 : row 137 = true := by decide +kernel
private theorem row_139 : row 139 = true := by decide +kernel

theorem checked {p : ℕ} (hp : p.Prime) (lo : p<140) : row p = true := by
  have table : (List.range 140).all (fun i => !decide i.Prime ||
      decide (i ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
        61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139])) = true := by decide +kernel
  have good := List.all_eq_true.mp table p (List.mem_range.mpr lo)
  simp [hp] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_2
  · exact row_3
  · exact row_5
  · exact row_7
  · exact row_11
  · exact row_13
  · exact row_17
  · exact row_19
  · exact row_23
  · exact row_29
  · exact row_31
  · exact row_37
  · exact row_41
  · exact row_43
  · exact row_47
  · exact row_53
  · exact row_59
  · exact row_61
  · exact row_67
  · exact row_71
  · exact row_73
  · exact row_79
  · exact row_83
  · exact row_89
  · exact row_97
  · exact row_101
  · exact row_103
  · exact row_107
  · exact row_109
  · exact row_113
  · exact row_127
  · exact row_131
  · exact row_137
  · exact row_139

#print axioms checked
end ErdosWoods.Three.ShortCenter
