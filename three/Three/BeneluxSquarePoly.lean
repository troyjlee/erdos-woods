import Three.BeneluxSquareStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Two polynomial tests in the square coordinates

The sign of k, M, Z and E is reversed when the square column comes
second. Write z=X/Y, s=1/k and u=z³/s, with k signed. Then the first
integer test after homogenizing is z times a quadratic in u, the next
combination is z² times such a quadratic. The residual polynomials are
given in Horner form. All identities are checked over the rationals.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace ErdosWoods.Three.Benelux.SquareStep

def quad {R : Type} [CommRing R] (k M Z E L : R) :=
  -19683*k^2 + 29808*k*M + 4644*k*Z - 2025*k*E - 266814*k*L
    - 7749*M^2 - 3402*M*Z + 378*M*E + 83376*M*L
    + 54*Z*E + 44388*Z*L + E^2 + 91125*L^2

def delta {R : Type} [CommRing R] (k M Z E L : R) :=
  81*k - 27*L - 9*Z - E - 27*M

def correction {R : Type} [CommRing R] (d L : R) :=
  d^2 + 9504*d*L - 746496*L^2

def pZero (z s : ℚ) :=
  (((((((((91125*s - 133650)*s - 66825)*s + 5940)*s - 1485)*z
    + ((205740*s + 124740)*s - 40392)*s + 8712)*z
    + ((281124*s - 508464)*s - 91080)*s - 12144)*z
    + (663648*s + 220000)*s - 41184)*z + (288496*s - 602976)*s - 23760)*z
    + 706752*s + 95040)*z + 98496*s - 228096

def pOne (z : ℚ) := (((-66*z + 220)*z - 1980)*z + 9504)*z - 19008

def rZero (z s : ℚ) :=
  ((((((((((-1002375*s + 425250)*s + 143775)*s + 1350)*s + 225)*z
    + (((273375*s - 1024650)*s - 395415)*s + 14040)*s - 5055)*z
    + ((-3146580*s + 1798416)*s + 171144)*s + 28336)*z
    + ((843372*s - 3456624)*s - 666680)*s - 40992)*z
    + (-3276080*s + 2234304)*s + 25488)*z + (865488*s - 3800736)*s - 270000)*z
    - 1131840*s + 860544)*z + 295488*s - 1368576

def rOne (z s : ℚ) :=
  (((((-9450*s - 90)*s - 30)*z + (56700*s + 672)*s + 22)*z - 19744*s + 300)*z
    + 113712*s - 5076)*z + 18144

def leading (z s u : ℚ) :=
  248832 + z*pZero z s + pOne z*u + (z-12)*u^2

def trailing (z s u : ℚ) :=
  rZero z s + rOne z s*u + (z-9)*u^2

def V (z s : ℚ) := 1+s*z^2

def U (z s : ℚ) := 3-z+s*(3*z-1)

private theorem scale_quad (k M Z E r : ℚ) :
    r^2*quad k M Z E 1 = quad (r*k) (r*M) (r*Z) (r*E) r := by
  unfold quad
  ring

private theorem scale_correct (k M Z E r : ℚ) :
    r^2*correction (delta k M Z E 1) 1 =
      correction (delta (r*k) (r*M) (r*Z) (r*E) r) r := by
  unfold delta correction
  ring

private theorem expanded (z s : ℚ) :
    quad ((V z s)^2) (U z s * V z s) (z*U z s*V z s) (z^2*(U z s)^2) (s*(V z s)^2) =
      z*(s^2*(248832 + z*pZero z s) + s*pOne z*z^3 + (z-12)*(z^3)^2) := by
  unfold quad V U pZero pOne
  ring

private theorem corrected (z s : ℚ) :
    3*quad ((V z s)^2) (U z s * V z s) (z*U z s*V z s) (z^2*(U z s)^2) (s*(V z s)^2) +
      z*correction (delta ((V z s)^2) (U z s * V z s) (z*U z s*V z s) (z^2*(U z s)^2)
        (s*(V z s)^2)) (s*(V z s)^2) =
      z^2*(s^2*rZero z s + s*rOne z s*z^3 + (z-9)*(z^3)^2) := by
  unfold quad delta correction V U rZero rOne
  ring

/-- Both identities in terms of the integral coordinates. -/
theorem expansions {k M Z E z s : ℚ}
    (hk : s*k = 1) (hm : s*V z s*M = U z s)
    (hZ : Z = z*M) (hE : E = s*z^2*M^2) :
    quad k M Z E 1 * V z s^4 = z*leading z s (z^3/s) ∧
    (3*quad k M Z E 1 + z*correction (delta k M Z E 1) 1) * V z s^4 =
      z^2*trailing z s (z^3/s) := by
  have ps : s ≠ 0 := by intro h; rw [h,zero_mul] at hk; contradiction
  let r := s*(V z s)^2
  have rk : r*k = (V z s)^2 := by unfold r; rw [mul_right_comm,hk,one_mul]
  have rm : r*M = U z s*V z s := by rw [←hm]; unfold r; ring
  have rz : r*Z = z*U z s*V z s := by rw [hZ,←hm]; unfold r; ring
  have re : r*E = z^2*U z s^2 := by rw [hE,←hm]; unfold r; ring
  have p := scale_quad k M Z E r
  have q := scale_correct k M Z E r
  rw [rk,rm,rz,re] at p q
  have hu : s*(z^3/s) = z^3 := mul_div_cancel₀ _ ps
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 ps)
    calc
      _ = r^2*quad k M Z E 1 := by unfold r; ring
      _ = _ := p
      _ = _ := expanded z s
      _ = z*(s^2*(248832+z*pZero z s)+s*pOne z*(s*(z^3/s))+(z-12)*(s*(z^3/s))^2) := by rw [hu]
      _ = _ := by unfold leading; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 ps)
    calc
      _ = 3*(r^2*quad k M Z E 1)+z*(r^2*correction (delta k M Z E 1) 1) := by unfold r; ring
      _ = _ := congrArg₂ (fun a b => 3*a+z*b) p q
      _ = _ := corrected z s
      _ = z^2*(s^2*rZero z s+s*rOne z s*(s*(z^3/s))+(z-9)*(s*(z^3/s))^2) := by rw [hu]
      _ = _ := by unfold trailing; ring

theorem separated (d : ℤ) : 900 ≤ |correction d 1| := by
  unfold correction
  have gap : 4829^2 ≥ (d+4752)^2 ∨ 4830^2 ≤ (d+4752)^2 := by
    by_cases upper : 4830 ≤ d+4752
    · right
      nlinarith only [upper]
    by_cases lower : d+4752 ≤ -4830
    · right
      nlinarith only [lower]
    have h := mul_nonneg (show 0 ≤ 4829-(d+4752) by omega) (show 0 ≤ 4829+(d+4752) by omega)
    left
    nlinarith only [h]
  rcases gap with low|high
  · exact le_trans (by nlinarith only [low]) (neg_le_abs _)
  · exact le_trans (by nlinarith only [high]) (le_abs_self _)

#print axioms expansions
#print axioms separated
end ErdosWoods.Three.Benelux.SquareStep
