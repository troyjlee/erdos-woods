import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 11801 ≤ X < 17201, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows11801 : batch 11801 760222960497240359340533811513 100=true := by decide +kernel
private theorem rows11901 : batch 11901 890448457321218503905463313811 100=true := by decide +kernel
private theorem rows12001 : batch 12001 759661827661128989625003119395 100=true := by decide +kernel
private theorem rows12101 : batch 12101 65332406445576233825435065657 100=true := by decide +kernel
private theorem rows12201 : batch 12201 770522894368823976485188777619 100=true := by decide +kernel
private theorem rows12301 : batch 12301 878387487979581339835728894753 100=true := by decide +kernel
private theorem rows12401 : batch 12401 124791655703109228438364985781 100=true := by decide +kernel
private theorem rows12501 : batch 12501 876988162719234629063839167154 100=true := by decide +kernel
private theorem rows12601 : batch 12601 761859125607472123255595438673 100=true := by decide +kernel
private theorem rows12701 : batch 12701 283200061114975154699108948407 100=true := by decide +kernel
private theorem rows12801 : batch 12801 245641161568672215390471560377 100=true := by decide +kernel
private theorem rows12901 : batch 12901 758725668097189421551732233001 100=true := by decide +kernel
private theorem rows13001 : batch 13001 206902333012524627537872675125 100=true := by decide +kernel
private theorem rows13101 : batch 13101 936873503228116623453673206931 100=true := by decide +kernel
private theorem rows13201 : batch 13201 764925114716199896414585721637 100=true := by decide +kernel
private theorem rows13301 : batch 13301 361741661633873484138979477937 100=true := by decide +kernel
private theorem rows13401 : batch 13401 252296893628969675852468565555 100=true := by decide +kernel
private theorem rows13501 : batch 13501 135770874646525623029827476273 100=true := by decide +kernel
private theorem rows13601 : batch 13601 758607235417816557305176725811 100=true := by decide +kernel
private theorem rows13701 : batch 13701 259263331320830129154677216665 100=true := by decide +kernel
private theorem rows13801 : batch 13801 758570774174526382158466486641 100=true := by decide +kernel
private theorem rows13901 : batch 13901 126844412785292617915553127217 100=true := by decide +kernel
private theorem rows14001 : batch 14001 195963973081527314134694306201 100=true := by decide +kernel
private theorem rows14101 : batch 14101 135006836214367344156308838449 100=true := by decide +kernel
private theorem rows14201 : batch 14201 285840369118152509401392183603 100=true := by decide +kernel
private theorem rows14301 : batch 14301 770368906296692330521822861203 100=true := by decide +kernel
private theorem rows14401 : batch 14401 880363021514708671361627427441 100=true := by decide +kernel
private theorem rows14501 : batch 14501 124804346325745922197161191859 100=true := by decide +kernel
private theorem rows14601 : batch 14601 251673700381692329887113255347 100=true := by decide +kernel
private theorem rows14701 : batch 14701 128304776273994213141540608457 100=true := by decide +kernel
private theorem rows14801 : batch 14801 758616956262792026802334800819 100=true := by decide +kernel
private theorem rows14901 : batch 14901 782754359582567671608428960817 100=true := by decide +kernel
private theorem rows15001 : batch 15001 729053640955239709033045793177 100=true := by decide +kernel
private theorem rows15101 : batch 15101 245800124395677614915523832097 100=true := by decide +kernel
private theorem rows15201 : batch 15201 286347497120683480727084965019 100=true := by decide +kernel
private theorem rows15301 : batch 15301 728822132361200345989713664819 100=true := by decide +kernel
private theorem rows15401 : batch 15401 681854948978171230704176401845 100=true := by decide +kernel
private theorem rows15501 : batch 15501 882522617152237317108083562161 100=true := by decide +kernel
private theorem rows15601 : batch 15601 281499780656671419314077866617 100=true := by decide +kernel
private theorem rows15701 : batch 15701 758687053888001789916515357617 100=true := by decide +kernel
private theorem rows15801 : batch 15801 916445084763299755176395650227 100=true := by decide +kernel
private theorem rows15901 : batch 15901 918149056000724513961184303417 100=true := by decide +kernel
private theorem rows16001 : batch 16001 124854484871281391563074906420 100=true := by decide +kernel
private theorem rows16101 : batch 16101 681237233355456239013274948243 100=true := by decide +kernel
private theorem rows16201 : batch 16201 722370775291783370991038404961 100=true := by decide +kernel
private theorem rows16301 : batch 16301 45554372514991730870113736508 100=true := by decide +kernel
private theorem rows16401 : batch 16401 245481583507370378109626454963 100=true := by decide +kernel
private theorem rows16501 : batch 16501 722833340524866929243620350147 100=true := by decide +kernel
private theorem rows16601 : batch 16601 204126787935362902846472400179 100=true := by decide +kernel
private theorem rows16701 : batch 16701 885479652363544031567272949299 100=true := by decide +kernel
private theorem rows16801 : batch 16801 760311795190715315092301386553 100=true := by decide +kernel
private theorem rows16901 : batch 16901 127267532246931270645059262901 100=true := by decide +kernel
private theorem rows17001 : batch 17001 299957593894582300824391325233 100=true := by decide +kernel
private theorem rows17101 : batch 17101 757835973661540673286324196147 100=true := by decide +kernel

theorem through17201 : Checked 11801 17201 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows11801)
    (Checked.join (chunk rows11901)
    (chunk rows12001)))
    (Checked.join (chunk rows12101)
    (Checked.join (chunk rows12201)
    (chunk rows12301))))
    (Checked.join (Checked.join (chunk rows12401)
    (Checked.join (chunk rows12501)
    (chunk rows12601)))
    (Checked.join (Checked.join (chunk rows12701)
    (chunk rows12801))
    (Checked.join (chunk rows12901)
    (chunk rows13001)))))
    (Checked.join (Checked.join (Checked.join (chunk rows13101)
    (Checked.join (chunk rows13201)
    (chunk rows13301)))
    (Checked.join (Checked.join (chunk rows13401)
    (chunk rows13501))
    (Checked.join (chunk rows13601)
    (chunk rows13701))))
    (Checked.join (Checked.join (chunk rows13801)
    (Checked.join (chunk rows13901)
    (chunk rows14001)))
    (Checked.join (Checked.join (chunk rows14101)
    (chunk rows14201))
    (Checked.join (chunk rows14301)
    (chunk rows14401))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows14501)
    (Checked.join (chunk rows14601)
    (chunk rows14701)))
    (Checked.join (chunk rows14801)
    (Checked.join (chunk rows14901)
    (chunk rows15001))))
    (Checked.join (Checked.join (chunk rows15101)
    (Checked.join (chunk rows15201)
    (chunk rows15301)))
    (Checked.join (Checked.join (chunk rows15401)
    (chunk rows15501))
    (Checked.join (chunk rows15601)
    (chunk rows15701)))))
    (Checked.join (Checked.join (Checked.join (chunk rows15801)
    (Checked.join (chunk rows15901)
    (chunk rows16001)))
    (Checked.join (Checked.join (chunk rows16101)
    (chunk rows16201))
    (Checked.join (chunk rows16301)
    (chunk rows16401))))
    (Checked.join (Checked.join (chunk rows16501)
    (Checked.join (chunk rows16601)
    (chunk rows16701)))
    (Checked.join (Checked.join (chunk rows16801)
    (chunk rows16901))
    (Checked.join (chunk rows17001)
    (chunk rows17101)))))))

#print axioms through17201
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
