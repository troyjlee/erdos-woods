import Three.BeneluxEndsScan1
import Three.BeneluxEndsScan2
import Three.BeneluxEndsScan3
import Three.BeneluxEndsScan4
import Three.BeneluxEndsScan5
import Three.BeneluxEndsScan6
import Three.BeneluxEndsScan7
import Three.BeneluxEndsScan8

/-! # Coverage of the finite range for the endpoints -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

theorem checked : Checked 1000 32000 :=
  (Checked.join
    (Checked.join
    (Checked.join through6200 through10500)
    (Checked.join through14500 through18200))
    (Checked.join
    (Checked.join through21800 through25200)
    (Checked.join through28700 through32000)))

#print axioms checked
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
