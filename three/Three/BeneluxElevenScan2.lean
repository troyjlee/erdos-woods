import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 6401 ≤ X < 11801, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows6401 : batch 6401 282948618707091028735614989111 100=true := by decide +kernel
private theorem rows6501 : batch 6501 250433343665232475140606473883 100=true := by decide +kernel
private theorem rows6601 : batch 6601 758145383473194610482130161979 100=true := by decide +kernel
private theorem rows6701 : batch 6701 679137283020751123263593354673 100=true := by decide +kernel
private theorem rows6801 : batch 6801 239453426281782889541629352243 100=true := by decide +kernel
private theorem rows6901 : batch 6901 768358311081200969118962520893 100=true := by decide +kernel
private theorem rows7001 : batch 7001 204010090740210730716695349649 100=true := by decide +kernel
private theorem rows7101 : batch 7101 760470069252763979652410185971 100=true := by decide +kernel
private theorem rows7201 : batch 7201 135770952897577816913305899825 100=true := by decide +kernel
private theorem rows7301 : batch 7301 761082921878208590034356634931 100=true := by decide +kernel
private theorem rows7401 : batch 7401 256627870534464215551424181913 100=true := by decide +kernel
private theorem rows7501 : batch 7501 759073763276841793606799907185 100=true := by decide +kernel
private theorem rows7601 : batch 7601 283296926289887537430401759543 100=true := by decide +kernel
private theorem rows7701 : batch 7701 266680808442800963875544606643 100=true := by decide +kernel
private theorem rows7801 : batch 7801 888747982339534881616779385393 100=true := by decide +kernel
private theorem rows7901 : batch 7901 47304777287912132041717791025 100=true := by decide +kernel
private theorem rows8001 : batch 8001 760464790972879456407050098075 100=true := by decide +kernel
private theorem rows8101 : batch 8101 759547810547321702729670767433 100=true := by decide +kernel
private theorem rows8201 : batch 8201 758616920996841699685520574899 100=true := by decide +kernel
private theorem rows8301 : batch 8301 847127687890915888476561454993 100=true := by decide +kernel
private theorem rows8401 : batch 8401 887171693824346925640931512755 100=true := by decide +kernel
private theorem rows8501 : batch 8501 127258453345647874205151910709 100=true := by decide +kernel
private theorem rows8601 : batch 8601 300105687704883559529266623643 100=true := by decide +kernel
private theorem rows8701 : batch 8701 728589867460978751967048472891 100=true := by decide +kernel
private theorem rows8801 : batch 8801 245490768052038364018641176883 100=true := by decide +kernel
private theorem rows8901 : batch 8901 286449652200862536709585837107 100=true := by decide +kernel
private theorem rows9001 : batch 9001 759770179405865692462299976289 100=true := by decide +kernel
private theorem rows9101 : batch 9101 285095766588809461457049317815 100=true := by decide +kernel
private theorem rows9201 : batch 9201 285254023864271507417860771987 100=true := by decide +kernel
private theorem rows9301 : batch 9301 130867557513385994953336001097 100=true := by decide +kernel
private theorem rows9401 : batch 9401 758510516481325130988041509299 100=true := by decide +kernel
private theorem rows9501 : batch 9501 938729811782891739910980088441 100=true := by decide +kernel
private theorem rows9601 : batch 9601 759073763203631403417180756409 100=true := by decide +kernel
private theorem rows9701 : batch 9701 282987287657455008771644561718 100=true := by decide +kernel
private theorem rows9801 : batch 9801 786463902981409386486943553203 100=true := by decide +kernel
private theorem rows9901 : batch 9901 721790490308648997704867289441 100=true := by decide +kernel
private theorem rows10001 : batch 10001 203954516595176885996341638195 100=true := by decide +kernel
private theorem rows10101 : batch 10101 879461619338147010759554734003 100=true := by decide +kernel
private theorem rows10201 : batch 10201 917527819088400888631817573153 100=true := by decide +kernel
private theorem rows10301 : batch 10301 283357395016763954810477758769 100=true := by decide +kernel
private theorem rows10401 : batch 10401 309837532767534459185813598265 100=true := by decide +kernel
private theorem rows10501 : batch 10501 768975394247927259911483923345 100=true := by decide +kernel
private theorem rows10601 : batch 10601 283311280367883238986327644469 100=true := by decide +kernel
private theorem rows10701 : batch 10701 305018913950611087216655013019 100=true := by decide +kernel
private theorem rows10801 : batch 10801 719459603408900173004134783769 100=true := by decide +kernel
private theorem rows10901 : batch 10901 48039357336922480097749094835 100=true := by decide +kernel
private theorem rows11001 : batch 11001 285717156497801404189884226739 100=true := by decide +kernel
private theorem rows11101 : batch 11101 135198524649249023240942230103 100=true := by decide +kernel
private theorem rows11201 : batch 11201 204089921010526626697253604659 100=true := by decide +kernel
private theorem rows11301 : batch 11301 287114103636599104720263026225 100=true := by decide +kernel
private theorem rows11401 : batch 11401 123971986198735126841737253785 100=true := by decide +kernel
private theorem rows11501 : batch 11501 126339027035404706747233061303 100=true := by decide +kernel
private theorem rows11601 : batch 11601 255544672446761541155897849395 100=true := by decide +kernel
private theorem rows11701 : batch 11701 760311626983410694393366352153 100=true := by decide +kernel

theorem through11801 : Checked 6401 11801 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows6401)
    (Checked.join (chunk rows6501)
    (chunk rows6601)))
    (Checked.join (chunk rows6701)
    (Checked.join (chunk rows6801)
    (chunk rows6901))))
    (Checked.join (Checked.join (chunk rows7001)
    (Checked.join (chunk rows7101)
    (chunk rows7201)))
    (Checked.join (Checked.join (chunk rows7301)
    (chunk rows7401))
    (Checked.join (chunk rows7501)
    (chunk rows7601)))))
    (Checked.join (Checked.join (Checked.join (chunk rows7701)
    (Checked.join (chunk rows7801)
    (chunk rows7901)))
    (Checked.join (Checked.join (chunk rows8001)
    (chunk rows8101))
    (Checked.join (chunk rows8201)
    (chunk rows8301))))
    (Checked.join (Checked.join (chunk rows8401)
    (Checked.join (chunk rows8501)
    (chunk rows8601)))
    (Checked.join (Checked.join (chunk rows8701)
    (chunk rows8801))
    (Checked.join (chunk rows8901)
    (chunk rows9001))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows9101)
    (Checked.join (chunk rows9201)
    (chunk rows9301)))
    (Checked.join (chunk rows9401)
    (Checked.join (chunk rows9501)
    (chunk rows9601))))
    (Checked.join (Checked.join (chunk rows9701)
    (Checked.join (chunk rows9801)
    (chunk rows9901)))
    (Checked.join (Checked.join (chunk rows10001)
    (chunk rows10101))
    (Checked.join (chunk rows10201)
    (chunk rows10301)))))
    (Checked.join (Checked.join (Checked.join (chunk rows10401)
    (Checked.join (chunk rows10501)
    (chunk rows10601)))
    (Checked.join (Checked.join (chunk rows10701)
    (chunk rows10801))
    (Checked.join (chunk rows10901)
    (chunk rows11001))))
    (Checked.join (Checked.join (chunk rows11101)
    (Checked.join (chunk rows11201)
    (chunk rows11301)))
    (Checked.join (Checked.join (chunk rows11401)
    (chunk rows11501))
    (Checked.join (chunk rows11601)
    (chunk rows11701)))))))

#print axioms through11801
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
