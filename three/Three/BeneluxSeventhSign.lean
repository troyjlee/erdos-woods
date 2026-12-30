import Three.BeneluxSixthCheck
set_option autoImplicit false
set_option maxHeartbeats 600000000
set_option maxRecDepth 8500
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Turn Sixth

def cost (g k : ℤ) : Bool :=
  let A := (-k-4*g+65536)^2/(268435456-g*k)
  let f := ((A+8)*g-131072+k)/16
  let e := ((A+8)*f+32768-g)/16
  let d := ((A+8)*e-8192-f)/16
  let c := ((A+8)*d+2048-e)/16
  Table.back A c d

def ahead (i : ℕ) : Bool :=
  let g := 2*i+1
  fourth (probe 268435456 cost false g) ((g-8192)+(8192-g)) 4

def behind (i : ℕ) : Bool :=
  let k := 2*i+1
  fourth (probe 268435456 cost true k) (32768-k) 4

end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
