import Three.BeneluxTraceChecks

/-!
# Small-stride square certificates

The integer polynomials below come from scaling the polynomial part
of the square root and rounding its constant term down. The kernel
checks both inequalities directly, for every nonnegative argument.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Bracket

theorem minus5 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 3-U z 2=x^2) : False := by
  have ok : verify false 2 (-1) 16 16 1
      [17, 16] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus9 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 5-U z 4=x^2) : False := by
  have ok : verify false 4 (-1) 16 16 1
      [313, 568, 256] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus13 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 7-U z 6=x^2) : False := by
  have ok : verify false 6 (-1) 16 16 1
      [5623, 15222, 13696, 4096] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus17 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 9-U z 8=x^2) : False := by
  have ok : verify false 8 (-1) 16 16 1
      [100908, 363403, 489824, 292864, 65536] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus21 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 11-U z 10=x^2) : False := by
  have ok : verify false 10 (-1) 16 16 8
      [14485822, 65124531, 116940672, 104837120, 46923776, 8388608] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus25 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 13-U z 12=x^2) : False := by
  have ok : verify false 12 (-1) 16 16 16
      [519875071, 2802214985, 6286012000, 7511552000, 5042995200, 1803550720, 268435456] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus29 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 15-U z 14=x^2) : False := by
  have ok : verify false 14 (-1) 16 16 64
      [37315118569, 234510487247, 630999097664, 942297815040, 843459592192, 452540235776, 134754598912, 17179869184] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus33 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 17-U z 16=x^2) : False := by
  have ok : verify false 16 (-1) 16 16 128
      [1339185267943, 9614043615251, 30170015011808, 54054600050688, 60477731438592, 43267727032320, 19330305622016, 4930622455808, 549755813888] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus37 {z x : ℤ} (lo : 80≤z) (ev : 16∣z)
    (e : U z 19-U z 18=x^2) : False := by
  have ok : verify false 18 (-1) 80 16 2048
      [340753783348192985641, 598975667114303642307, 467928473644937299712, 213231261017130524672, 62462744751447212032, 12197878546525323264, 1587963790752743424, 132891029782134784, 6487118603878400, 140737488355328] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus41 {z x : ℤ} (lo : 80≤z) (ev : 16∣z)
    (e : U z 21-U z 20=x^2) : False := by
  have ok : verify false 20 (-1) 80 16 4096
      [55875308164819002063840, 109123141533611226859453, 95898611572422767040608, 49940169454633957941248, 17066443729414087507968, 3999127618987053023232, 650745257465412059136, 72608249458485886976, 5316382811878326272, 230668743414382592, 4503599627370496] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem minus49 {z x : ℤ} (lo : 448≤z) (ev : 448∣z)
    (e : U z 25-U z 24=x^2) : False := by
  have ok : verify false 24 (-1) 448 448 8192
      [564199057526147412426266218447883313, 6740987372818635250833765403124791691, 36914393113872751986241541823155100288, 122513409530828560572970624637304143872, 274457378765379944904957431108224417792, 437223281208104038202386560558798209024, 507876446790461703004813266354035490816, 433429937363896460090145108065989427200, 269715660195429327828000063671635017728, 119352220745431112666556160730724302848, 35649893479156322594026520032032325632, 6453594043915083797115966989331857408, 535458863167692849543097177742508032] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem plus17 {z x : ℤ} (lo : 16≤z) (ev : 16∣z)
    (e : U z 9+U z 8=x^2) : False := by
  have ok : verify false 8 1 16 16 1
      [106697, 378917, 503648, 296960, 65536] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem plus41 {z x : ℤ} (lo : 96≤z) (ev : 16∣z)
    (e : U z 21+U z 20=x^2) : False := by
  have ok : verify false 20 1 96 16 4096
      [336043760807637489935943, 548474269203152821160627, 402827773448442792046688, 175319000312559647629312, 50072364110023399047168, 9806197171738323714048, 1333616228592229810176, 124363959011538632704, 7610579793930616832, 275986214664798208, 4503599627370496] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice3 {z x : ℤ} (lo : 18≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 2-U (z^2-4) 1=x^2) : False := by
  have ok : verify true 1 (-1) 18 16 1
      [17, 16] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice7 {z x : ℤ} (lo : 18≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 4-U (z^2-4) 3=x^2) : False := by
  have ok : verify true 3 (-1) 18 16 1
      [5769, 15496, 13824, 4096] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice11 {z x : ℤ} (lo : 18≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 6-U (z^2-4) 5=x^2) : False := by
  have ok : verify true 5 (-1) 18 16 1
      [1857615, 8312654, 14853888, 13248512, 5898240, 1048576] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice19 {z x : ℤ} (lo : 18≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 10-U (z^2-4) 9=x^2) : False := by
  have ok : verify true 9 (-1) 18 16 8
      [1540810497720, 12407551985067, 44369409740544, 92478580058112, 123810195308544, 110413952843776, 65590995714048, 25027848175616, 5566277615616, 549755813888] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice23 {z x : ℤ} (lo : 66≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 12-U (z^2-4) 11=x^2) : False := by
  have ok : verify true 11 (-1) 66 16 16
      [1651795677183046744366, 4406904257635516694343, 5344011261226980048960, 3888046982651713525248, 1885747432089574834176, 640195661420649512960, 155236211200779878400, 26885892022791569408, 3259365400063770624, 263408351398854656, 12771927068246016, 281474976710656] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

theorem twice31 {z x : ℤ} (lo : 66≤z) (ev : 16∣z-2)
    (e : U (z^2-4) 16-U (z^2-4) 15=x^2) : False := by
  have ok : verify true 15 (-1) 66 16 128
      [250508874529612523818190624959, 911373848084216787604911750921, 1547255597210436437697855265344, 1626061220973468789576264844800, 1183031075656039309527332093952, 631163842965155258557309386752, 255093511925153069316823842816, 79531231518602518093642072064, 19284874052471230772690288640, 3636944819767330507033935872, 529099818643499506760417280, 58310915371301153881980928, 4712472290661094347767808, 263652683746879131877376, 9131138316486228049920, 147573952589676412928] = true := by decide +kernel
  exact nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [factor,shape,sub_eq_add_neg] using e)

#print axioms minus49
#print axioms twice31
end ErdosWoods.Three.Benelux.Vieta.Bracket
