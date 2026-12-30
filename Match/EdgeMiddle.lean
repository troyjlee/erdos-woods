import Mathlib.Tactic

/-!
# Two order-two certificates for ninth powers

Here we suppress the monomial u²s⁵ from the earlier interpolation
method and keep the s-degree at most seven. A saving of two powers of
X in the fifth-power comparison replaces the previous one.
-/


set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1200

namespace ErdosWoods.Three.Edge.Nine

private theorem jet_dvd {u s U P : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^8)
    (jet : ∃ a b c : ℤ, (u * (u+1))^7 * P =
      (u-1)^16 * a + (2+s*u*(u+1)) * (u-1)^8 * b + (2+s*u*(u+1))^2 * c) :
    U^2 ∣ 2^7 * P := by
  obtain ⟨a,b,c,h⟩ := jet
  obtain ⟨k,hk⟩ := cap
  rw [← eq, show (u-1)^16 = ((u-1)^8)^2 by ring, hk] at h
  have cop : IsCoprime U (U-1) := ⟨1,-1,by ring⟩
  apply (cop.pow (m := 2) (n := 7)).dvd_of_dvd_mul_left
  refine ⟨s^7 * (k^2 * a + 2*k*b + 4*c), ?_⟩
  have st : 2*(U-1) = s*(u*(u+1)) := by linarith
  rw [show (U-1)^7 * (2^7*P) = (2*(U-1))^7*P by ring, st, mul_pow, mul_assoc, h]
  ring

private def first (u s : ℤ) : ℤ :=
    ((-27140556460) +
      5866019572 * u +
      (-594545556) * u^2 +
      22528 * u^3 +
      (-1024) * u^4) +
    (44531067498 +
      (-53278710132) * u +
      (-10633658844) * u^2 +
      2635002288 * u^3 +
      (-297151434) * u^4) * s +
    ((-2611561700) +
      51233195089 * u +
      2395942438 * u^2 +
      (-19847223567) * u^3) * s^2 +
    ((-336410240) +
      (-1347161330) * u +
      13201340572 * u^2 +
      14464459662 * u^3) * s^3 +
    ((-20981440) +
      (-151373376) * u +
      (-201693888) * u^2) * s^4 +
    (2096608 +
      (-12583488) * u) * s^5 +
    ((-16) +
      1048560 * u) * s^6

private theorem first_dvd {u s U : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^8) :
    U^2 ∣ 2^7 * first u s := by
  apply jet_dvd eq cap
  refine ⟨(-2048) +
    (-3072) * (u-1) +
    (-1024) * (u-1)^2,
    (-10669547080) +
    (-57568392408) * (u-1) +
    (-133668425914) * (u-1)^2 +
    (-174490443420) * (u-1)^3 +
    (-140145919486) * (u-1)^4 +
    (-70977562272) * (u-1)^5 +
    (-22157683446) * (u-1)^6 +
    (-3902329260) * (u-1)^7 +
    (-297151434) * (u-1)^8,
    ((-1280) * u +
      16792064 * u^2 +
      100596224 * u^3 +
      (-487919616) * u^4 +
      (-62780956) * u^5 +
      2036252557 * u^6 +
      (-7996011637) * u^7 +
      (-49434810223) * u^8 +
      (-128982386785) * u^9 +
      (-205195114425) * u^10 +
      (-193117167039) * u^11 +
      (-96840175397) * u^12 +
      (-19847223567) * u^13) +
    (512 * u^2 +
      (-8393600) * u^3 +
      (-58705536) * u^4 +
      193704704 * u^5 +
      275245326 * u^6 +
      10146195938 * u^7 +
      70981999910 * u^8 +
      193014635242 * u^9 +
      270392561002 * u^10 +
      209304138150 * u^11 +
      85523638882 * u^12 +
      14464459662 * u^13) * s +
    ((-192) * u^3 +
      4195712 * u^4 +
      33554368 * u^5 +
      (-67515392) * u^6 +
      (-887334464) * u^7 +
      (-2539068224) * u^8 +
      (-3585245888) * u^9 +
      (-2794787200) * u^10 +
      (-1159842816) * u^11 +
      (-201693888) * u^12) * s^2 +
    (64 * u^4 +
      (-2097376) * u^5 +
      (-18877024) * u^6 +
      (-67116544) * u^7 +
      (-121645696) * u^8 +
      (-119546080) * u^9 +
      (-60820832) * u^10 +
      (-12583488) * u^11) * s^3 +
    ((-16) * u^5 +
      1048480 * u^6 +
      5242640 * u^7 +
      10485440 * u^8 +
      10485520 * u^9 +
      5242784 * u^10 +
      1048560 * u^11) * s^4, ?_⟩
  unfold first
  ring

private def second (u s : ℤ) : ℤ :=
    (753705801724384 +
      (-225252310772176) * u +
      27906142877832 * u^2 +
      211872217088 * u^3 +
      (-10149115904) * u^4) +
    (400289148341836 +
      936204905452232 * u +
      291816920882184 * u^2 +
      (-104728680747172) * u^3 +
      15030250099780 * u^4) * s +
    ((-478261731627706) +
      1032027016119404 * u +
      385225908316178 * u^2 +
      328872126450924 * u^3) * s^2 +
    ((-58980062360576) +
      (-389785172268893) * u +
      277488661581382 * u^2 +
      309597859561635 * u^3) * s^3 +
    ((-20436288048000) +
      (-5250718968064) * u +
      (-130900145986816) * u^2) * s^4 +
    ((-2533642573632) +
      (-7845735365568) * u) * s^5 +
    (2515291584 +
      (-1285496746560) * u) * s^6 +
    (89128960) * s^7

private theorem second_dvd {u s U : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^8) :
    U^2 ∣ 2^7 * second u s := by
  apply jet_dvd eq cap
  refine ⟨(-43115071488) +
    (-41855680512) * (u-1) +
    (-10149115904) * (u-1)^2,
    1604426886798144 +
    7628177897997456 * (u-1) +
    15516651297252848 * (u-1)^2 +
    17670886981618500 * (u-1)^3 +
    12349971385601908 * (u-1)^4 +
    5435359086556728 * (u-1)^5 +
    1474320897642072 * (u-1)^6 +
    225936821447988 * (u-1)^7 +
    15030250099780 * (u-1)^8,
    ((-17112760320) +
      201223326720 * u +
      (-21561954041856) * u^2 +
      65141460109824 * u^3 +
      20408877850112 * u^4 +
      (-219910517504838) * u^5 +
      36181369659778 * u^6 +
      607644898167990 * u^7 +
      1081042135912266 * u^8 +
      3114554692766130 * u^9 +
      5759333297328646 * u^10 +
      5008486383962994 * u^11 +
      2029586540570798 * u^12 +
      328872126450924 * u^13) +
    (7130316800 * u +
      (-73359013888) * u^2 +
      10571206344960 * u^3 +
      (-21423502396416) * u^4 +
      (-43518287641600) * u^5 +
      100547332472483 * u^6 +
      192013552034933 * u^7 +
      516748980538463 * u^8 +
      2245529090791497 * u^9 +
      4386559871672393 * u^10 +
      4093636731254367 * u^11 +
      1825477959389557 * u^12 +
      309597859561635 * u^13) * s +
    ((-2852126720) * u^2 +
      24479245568 * u^3 +
      (-5203692293888) * u^4 +
      5297602213248 * u^5 +
      32659329031040 * u^6 +
      (-148106652314112) * u^7 +
      (-775704463951104) * u^8 +
      (-1432307148326528) * u^9 +
      (-1355691342756480) * u^10 +
      (-659751448902144) * u^11 +
      (-130900145986816) * u^12) * s^2 +
    (1069547520 * u^3 +
      (-6852523776) * u^4 +
      2571308389824 * u^5 +
      (-5297739264) * u^6 +
      (-33753425312064) * u^7 +
      (-83235892613376) * u^8 +
      (-85983579537600) * u^9 +
      (-41762319401472) * u^10 +
      (-7845735365568) * u^11) * s^3 +
    ((-356515840) * u^4 +
      1089228224 * u^5 +
      (-1275059383680) * u^6 +
      (-6403756880320) * u^7 +
      (-12830171065600) * u^8 +
      (-12842391007680) * u^9 +
      (-6424968441216) * u^10 +
      (-1285496746560) * u^11) * s^4 +
    (89128960 * u^5 +
      445644800 * u^6 +
      891289600 * u^7 +
      891289600 * u^8 +
      445644800 * u^9 +
      89128960 * u^10) * s^5, ?_⟩
  unfold second
  ring

private theorem vanishes {P U : ℤ} (dvd : U^2 ∣ 2^7 * P)
    (small : -(U^2) < 2^7 * P ∧ 2^7 * P < U^2) : P = 0 := by
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    have lt : |2^7 * P| < |U^2| := by
      rw [abs_of_nonneg (sq_nonneg U)]
      exact abs_lt.mpr small
    exact_mod_cast (show ((2^7 * P).natAbs:ℤ) < (U^2).natAbs by
      simpa only [Int.natCast_natAbs] using lt))
  exact (mul_eq_zero.mp h).resolve_left (by decide)

private theorem separate {u s : ℤ} (high : 2^394 ≤ u.natAbs)
    (a : first u s = 0) (b : second u s = 0) : False := by
  have eq : first 0 s * (
      (-8890504208782356835750115823788741598968597290383860784304127966069792684070128097048535436365356425823512) +
      492723061079986732456546120377915304318144462640004975220161850354834436720715904406674528720681042442951317 * s +
      68369309221320173554782524255675840277372688744008113712754775714571747404566502928094448366774964678195712 * s^2 +
      20400881866107741021557694856684028548847016053797272036625793408057132794340608329401350842758432537028608 * s^3 +
      2338785545710340575214959673152090581861348872873675608006797428283004653429130143008188075135118248583008 * s^4 +
      (-2377062347425517689349019126779636465592526574200624277649911028205041236260066787639737262985784294368) * s^5 +
      (-82329477586061237023167164208608004061743828283477290031303835830950175785704770859930078728822456320) * s^6) + second 0 s * (
      39340999153216305787446738946633709569472018214404367703368107406094763848938835662519761260542334467745 +
      (-2625816784257174530522035393548965479573740565492899413740446269927548965837744132785320934672060855586) * s +
      (-322062733493975217132946214676329291672377322032054044598430302592025434852789260194376053401828616320) * s^2 +
      (-18118609004167999813111558427417803955881120711130217287541043581167274007760654650408729311898447328) * s^3 +
      1936652046876258557137373686386902699705560511765877625424290726535012025707083607829241523958055872 * s^4 +
      (-14779389789547413011109684521593520949732850608103546148197638268136448720721932958253762409672) * s^5) =
      29892832538849532993944463539111352622257743600673318328677869351675471556569337803193910007135529328641439129259481600 := by
    unfold first second
    ring
  have hx : u ∣ first 0 s := by
    have q : first u s ≡ first 0 s [ZMOD u] := by
      unfold first
      have hu : u ≡ 0 [ZMOD u] := by simp
      gcongr
    simpa only [a,sub_zero] using Int.modEq_iff_dvd.mp q
  have hy : u ∣ second 0 s := by
    have q : second u s ≡ second 0 s [ZMOD u] := by
      unfold second
      have hu : u ≡ 0 [ZMOD u] := by simp
      gcongr
    simpa only [b,sub_zero] using Int.modEq_iff_dvd.mp q
  have hd : u ∣ (29892832538849532993944463539111352622257743600673318328677869351675471556569337803193910007135529328641439129259481600 : ℤ) := eq ▸
    dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  exact (by decide : ¬ (2:ℕ)^394 ≤ (29892832538849532993944463539111352622257743600673318328677869351675471556569337803193910007135529328641439129259481600 : ℤ).natAbs)
    (high.trans (Int.natAbs_le_of_dvd_ne_zero hd (by decide)))

theorem no_small_pair {u s U : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^8)
    (size : 2^394 ≤ u.natAbs) (up : 0 < U^2)
    (h : ∀ i j : ℕ, i ≤ 4 → j ≤ 7 → 5*i+3*j ≤ 24 → |2^62*u^i*s^j| ≤ U^2) :
    False := by
  apply separate (s := s) size
  case' a => apply vanishes (first_dvd eq cap); unfold first
  case' b => apply vanishes (second_dvd eq cap); unfold second
  all_goals
    have pos := up
    constructor <;> linarith only [
      pos,
      abs_le.mp (h 0 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 1 (by decide) (by decide) (by decide))]

end ErdosWoods.Three.Edge.Nine
