import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 38801 ≤ X < 44201, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows38801 : batch 38801 926966976719974450190654052787 100=true := by decide +kernel
private theorem rows38901 : batch 38901 816174359884695798569150035859 100=true := by decide +kernel
private theorem rows39001 : batch 39001 126764531663846080516499607987 100=true := by decide +kernel
private theorem rows39101 : batch 39101 283470823160622240192026315571 100=true := by decide +kernel
private theorem rows39201 : batch 39201 780271189323141204053687653787 100=true := by decide +kernel
private theorem rows39301 : batch 39301 769403578588758266258000026041 100=true := by decide +kernel
private theorem rows39401 : batch 39401 225529477976936519998786189733 100=true := by decide +kernel
private theorem rows39501 : batch 39501 889210393274126710154500608403 100=true := by decide +kernel
private theorem rows39601 : batch 39601 719933729594114530790582949993 100=true := by decide +kernel
private theorem rows39701 : batch 39701 203990788027978514518590593459 100=true := by decide +kernel
private theorem rows39801 : batch 39801 902211183935978961318624965169 100=true := by decide +kernel
private theorem rows39901 : batch 39901 246566735333769079141531489073 100=true := by decide +kernel
private theorem rows40001 : batch 40001 285472388290183989806392002995 100=true := by decide +kernel
private theorem rows40101 : batch 40101 775479498603561303437450352313 100=true := by decide +kernel
private theorem rows40201 : batch 40201 729363123753163834603283389233 100=true := by decide +kernel
private theorem rows40301 : batch 40301 245472049790193920127609845043 100=true := by decide +kernel
private theorem rows40401 : batch 40401 304909954786086362797938674747 100=true := by decide +kernel
private theorem rows40501 : batch 40501 759654651579785131649991414585 100=true := by decide +kernel
private theorem rows40601 : batch 40601 47682005979584378220510933429 100=true := by decide +kernel
private theorem rows40701 : batch 40701 912117117084314778339726955705 100=true := by decide +kernel
private theorem rows40801 : batch 40801 130161688754508929202178464409 100=true := by decide +kernel
private theorem rows40901 : batch 40901 285772203095370238787787004343 100=true := by decide +kernel
private theorem rows41001 : batch 41001 883799243701302597334582540083 100=true := by decide +kernel
private theorem rows41101 : batch 41101 758145324185961505774462344137 100=true := by decide +kernel
private theorem rows41201 : batch 41201 292629680146202840307565534517 100=true := by decide +kernel
private theorem rows41301 : batch 41301 295002916271733455066509157523 100=true := by decide +kernel
private theorem rows41401 : batch 41401 758309798501279056079527383665 100=true := by decide +kernel
private theorem rows41501 : batch 41501 47536458362457634773602127665 100=true := by decide +kernel
private theorem rows41601 : batch 41601 720850558556171292725686670483 100=true := by decide +kernel
private theorem rows41701 : batch 41701 920477749176318060135693062387 100=true := by decide +kernel
private theorem rows41801 : batch 41801 760456883511291614054879612337 100=true := by decide +kernel
private theorem rows41901 : batch 41901 224900820024292683800990815923 100=true := by decide +kernel
private theorem rows42001 : batch 42001 887819525075727579744350346009 100=true := by decide +kernel
private theorem rows42101 : batch 42101 127243353136100425171534952881 100=true := by decide +kernel
private theorem rows42201 : batch 42201 300105688329403790854207511731 100=true := by decide +kernel
private theorem rows42301 : batch 42301 759538066017439913166786630441 100=true := by decide +kernel
private theorem rows42401 : batch 42401 243634337921916173464299614503 100=true := by decide +kernel
private theorem rows42501 : batch 42501 282781771273863711510855095451 100=true := by decide +kernel
private theorem rows42601 : batch 42601 768010744689016955562301690703 100=true := by decide +kernel
private theorem rows42701 : batch 42701 127257811701129846251110754737 100=true := by decide +kernel
private theorem rows42801 : batch 42801 280143450928283908003953455667 100=true := by decide +kernel
private theorem rows42901 : batch 42901 883145892695505475997008959897 100=true := by decide +kernel
private theorem rows43001 : batch 43001 681603492723474230569325530163 100=true := by decide +kernel
private theorem rows43101 : batch 43101 895545174785665434883560943667 100=true := by decide +kernel
private theorem rows43201 : batch 43201 759692730981904491257215554353 100=true := by decide +kernel
private theorem rows43301 : batch 43301 124823033917422058739122511767 100=true := by decide +kernel
private theorem rows43401 : batch 43401 195963971172280031439679489683 100=true := by decide +kernel
private theorem rows43501 : batch 43501 136041752723349539873096831409 100=true := by decide +kernel
private theorem rows43601 : batch 43601 124900412398657363224430873911 100=true := by decide +kernel
private theorem rows43701 : batch 43701 938727997068124589926785848985 100=true := by decide +kernel
private theorem rows43801 : batch 43801 253992562511064369367518188105 100=true := by decide +kernel
private theorem rows43901 : batch 43901 124784797056817198452043798963 100=true := by decide +kernel
private theorem rows44001 : batch 44001 770375404864926316357901464627 100=true := by decide +kernel
private theorem rows44101 : batch 44101 721904278597043235795313791513 100=true := by decide +kernel

theorem through44201 : Checked 38801 44201 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows38801)
    (Checked.join (chunk rows38901)
    (chunk rows39001)))
    (Checked.join (chunk rows39101)
    (Checked.join (chunk rows39201)
    (chunk rows39301))))
    (Checked.join (Checked.join (chunk rows39401)
    (Checked.join (chunk rows39501)
    (chunk rows39601)))
    (Checked.join (Checked.join (chunk rows39701)
    (chunk rows39801))
    (Checked.join (chunk rows39901)
    (chunk rows40001)))))
    (Checked.join (Checked.join (Checked.join (chunk rows40101)
    (Checked.join (chunk rows40201)
    (chunk rows40301)))
    (Checked.join (Checked.join (chunk rows40401)
    (chunk rows40501))
    (Checked.join (chunk rows40601)
    (chunk rows40701))))
    (Checked.join (Checked.join (chunk rows40801)
    (Checked.join (chunk rows40901)
    (chunk rows41001)))
    (Checked.join (Checked.join (chunk rows41101)
    (chunk rows41201))
    (Checked.join (chunk rows41301)
    (chunk rows41401))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows41501)
    (Checked.join (chunk rows41601)
    (chunk rows41701)))
    (Checked.join (chunk rows41801)
    (Checked.join (chunk rows41901)
    (chunk rows42001))))
    (Checked.join (Checked.join (chunk rows42101)
    (Checked.join (chunk rows42201)
    (chunk rows42301)))
    (Checked.join (Checked.join (chunk rows42401)
    (chunk rows42501))
    (Checked.join (chunk rows42601)
    (chunk rows42701)))))
    (Checked.join (Checked.join (Checked.join (chunk rows42801)
    (Checked.join (chunk rows42901)
    (chunk rows43001)))
    (Checked.join (Checked.join (chunk rows43101)
    (chunk rows43201))
    (Checked.join (chunk rows43301)
    (chunk rows43401))))
    (Checked.join (Checked.join (chunk rows43501)
    (Checked.join (chunk rows43601)
    (chunk rows43701)))
    (Checked.join (Checked.join (chunk rows43801)
    (chunk rows43901))
    (Checked.join (chunk rows44001)
    (chunk rows44101)))))))

#print axioms through44201
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
