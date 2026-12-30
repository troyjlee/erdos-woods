import Three.BeneluxElevenScan1
import Three.BeneluxElevenScan2
import Three.BeneluxElevenScan3
import Three.BeneluxElevenScan4
import Three.BeneluxElevenScan5
import Three.BeneluxElevenScan6
import Three.BeneluxElevenScan7
import Three.BeneluxElevenScan8
import Three.BeneluxElevenScan9
import Three.BeneluxElevenScan10
import Three.BeneluxElevenScan11
import Three.BeneluxElevenScan12
import Three.BeneluxElevenSound

/-! # The full eleventh-power scan, with the single exception at center 1023 -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

theorem coverage : Checked 1001 65536 :=
  Checked.join
    (Checked.join
      (Checked.join through6401 (Checked.join through11801 through17201))
      (Checked.join through22601 (Checked.join through28001 through33401)))
    (Checked.join
      (Checked.join through38801 (Checked.join through44201 through49601))
      (Checked.join through55001 (Checked.join through60401 through65536)))

#print axioms coverage
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
