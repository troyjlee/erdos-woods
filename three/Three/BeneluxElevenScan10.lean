import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 49601 ≤ X < 55001, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows49601 : batch 49601 691197980198677010604824403767 100=true := by decide +kernel
private theorem rows49701 : batch 49701 883023263852273010515643700121 100=true := by decide +kernel
private theorem rows49801 : batch 49801 279333234372322728427107488545 100=true := by decide +kernel
private theorem rows49901 : batch 49901 283434562453442615629332083891 100=true := by decide +kernel
private theorem rows50001 : batch 50001 755512266965824958626734512051 100=true := by decide +kernel
private theorem rows50101 : batch 50101 887672035811581922138890933229 100=true := by decide +kernel
private theorem rows50201 : batch 50201 204000323698812929084690700593 100=true := by decide +kernel
private theorem rows50301 : batch 50301 884261052628615124201384810137 100=true := by decide +kernel
private theorem rows50401 : batch 50401 762013794731207426762326774725 100=true := by decide +kernel
private theorem rows50501 : batch 50501 283238897709318745232844200243 100=true := by decide +kernel
private theorem rows50601 : batch 50601 909174718783574322074373168691 100=true := by decide +kernel
private theorem rows50701 : batch 50701 720657349609842050332424771875 100=true := by decide +kernel
private theorem rows50801 : batch 50801 203892256327510799667645063985 100=true := by decide +kernel
private theorem rows50901 : batch 50901 919060742469820322130293266843 100=true := by decide +kernel
private theorem rows51001 : batch 51001 294070871275422042516200985401 100=true := by decide +kernel
private theorem rows51101 : batch 51101 384140079178315985687714278823 100=true := by decide +kernel
private theorem rows51201 : batch 51201 132834623208429624360737288627 100=true := by decide +kernel
private theorem rows51301 : batch 51301 124474747456542727546720523065 100=true := by decide +kernel
private theorem rows51401 : batch 51401 767582329035708528072164888371 100=true := by decide +kernel
private theorem rows51501 : batch 51501 246564774696137613229411645075 100=true := by decide +kernel
private theorem rows51601 : batch 51601 125983565683480669524214847609 100=true := by decide +kernel
private theorem rows51701 : batch 51701 758598199004710825634601093939 100=true := by decide +kernel
private theorem rows51801 : batch 51801 280298184318485105219382391987 100=true := by decide +kernel
private theorem rows51901 : batch 51901 253644240754070448988203686697 100=true := by decide +kernel
private theorem rows52001 : batch 52001 283238772562599203120271302077 100=true := by decide +kernel
private theorem rows52101 : batch 52101 916598618232141821280879580339 100=true := by decide +kernel
private theorem rows52201 : batch 52201 719428400962696041956893760449 100=true := by decide +kernel
private theorem rows52301 : batch 52301 857342634400998476750459181361 100=true := by decide +kernel
private theorem rows52401 : batch 52401 886872334169511863054303960249 100=true := by decide +kernel
private theorem rows52501 : batch 52501 760311813895591766640206926553 100=true := by decide +kernel
private theorem rows52601 : batch 52601 124728776656062713666022263221 100=true := by decide +kernel
private theorem rows52701 : batch 52701 149548483095335652857063609587 100=true := by decide +kernel
private theorem rows52801 : batch 52801 759035152433691099338655767347 100=true := by decide +kernel
private theorem rows52901 : batch 52901 164367489192267882774943472817 100=true := by decide +kernel
private theorem rows53001 : batch 53001 918920955479938357880715580979 100=true := by decide +kernel
private theorem rows53101 : batch 53101 769054652077147273133991500577 100=true := by decide +kernel
private theorem rows53201 : batch 53201 206524662198634124776335655825 100=true := by decide +kernel
private theorem rows53301 : batch 53301 879321383804732067184734056627 100=true := by decide +kernel
private theorem rows53401 : batch 53401 757799706523925603116257613425 100=true := by decide +kernel
private theorem rows53501 : batch 53501 758530511091513923928279057203 100=true := by decide +kernel
private theorem rows53601 : batch 53601 261270148043330183267517837491 100=true := by decide +kernel
private theorem rows53701 : batch 53701 126022193970317683295136100793 100=true := by decide +kernel
private theorem rows53801 : batch 53801 45322087000029087860111153591 100=true := by decide +kernel
private theorem rows53901 : batch 53901 800078862637702956498515761307 100=true := by decide +kernel
private theorem rows54001 : batch 54001 764605807716761922561459327793 100=true := by decide +kernel
private theorem rows54101 : batch 54101 246061859789380258873992747453 100=true := by decide +kernel
private theorem rows54201 : batch 54201 245483991923608109491299128979 100=true := by decide +kernel
private theorem rows54301 : batch 54301 920633020683561433011034755913 100=true := by decide +kernel
private theorem rows54401 : batch 54401 127267545780508268949339838897 100=true := by decide +kernel
private theorem rows54501 : batch 54501 789058146215242908406814193203 100=true := by decide +kernel
private theorem rows54601 : batch 54601 252611290681767017590025214673 100=true := by decide +kernel
private theorem rows54701 : batch 54701 285167734715697393485108435379 100=true := by decide +kernel
private theorem rows54801 : batch 54801 93219794681117234975582401587 100=true := by decide +kernel
private theorem rows54901 : batch 54901 758919398275369268441005462323 100=true := by decide +kernel

theorem through55001 : Checked 49601 55001 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows49601)
    (Checked.join (chunk rows49701)
    (chunk rows49801)))
    (Checked.join (chunk rows49901)
    (Checked.join (chunk rows50001)
    (chunk rows50101))))
    (Checked.join (Checked.join (chunk rows50201)
    (Checked.join (chunk rows50301)
    (chunk rows50401)))
    (Checked.join (Checked.join (chunk rows50501)
    (chunk rows50601))
    (Checked.join (chunk rows50701)
    (chunk rows50801)))))
    (Checked.join (Checked.join (Checked.join (chunk rows50901)
    (Checked.join (chunk rows51001)
    (chunk rows51101)))
    (Checked.join (Checked.join (chunk rows51201)
    (chunk rows51301))
    (Checked.join (chunk rows51401)
    (chunk rows51501))))
    (Checked.join (Checked.join (chunk rows51601)
    (Checked.join (chunk rows51701)
    (chunk rows51801)))
    (Checked.join (Checked.join (chunk rows51901)
    (chunk rows52001))
    (Checked.join (chunk rows52101)
    (chunk rows52201))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows52301)
    (Checked.join (chunk rows52401)
    (chunk rows52501)))
    (Checked.join (chunk rows52601)
    (Checked.join (chunk rows52701)
    (chunk rows52801))))
    (Checked.join (Checked.join (chunk rows52901)
    (Checked.join (chunk rows53001)
    (chunk rows53101)))
    (Checked.join (Checked.join (chunk rows53201)
    (chunk rows53301))
    (Checked.join (chunk rows53401)
    (chunk rows53501)))))
    (Checked.join (Checked.join (Checked.join (chunk rows53601)
    (Checked.join (chunk rows53701)
    (chunk rows53801)))
    (Checked.join (Checked.join (chunk rows53901)
    (chunk rows54001))
    (Checked.join (chunk rows54101)
    (chunk rows54201))))
    (Checked.join (Checked.join (chunk rows54301)
    (Checked.join (chunk rows54401)
    (chunk rows54501)))
    (Checked.join (Checked.join (chunk rows54601)
    (chunk rows54701))
    (Checked.join (chunk rows54801)
    (chunk rows54901)))))))

#print axioms through55001
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
