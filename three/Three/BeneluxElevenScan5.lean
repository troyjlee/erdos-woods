import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 22601 ≤ X < 28001, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows22601 : batch 22601 45788271343058016509346651827 100=true := by decide +kernel
private theorem rows22701 : batch 22701 879308689933582683844957016499 100=true := by decide +kernel
private theorem rows22801 : batch 22801 759692730884620095478814053225 100=true := by decide +kernel
private theorem rows22901 : batch 22901 285375650592607361262314712369 100=true := by decide +kernel
private theorem rows23001 : batch 23001 285095654988018951607784420915 100=true := by decide +kernel
private theorem rows23101 : batch 23101 768018151130497174122011941273 100=true := by decide +kernel
private theorem rows23201 : batch 23201 124907690740959813375257770421 100=true := by decide +kernel
private theorem rows23301 : batch 23301 275310161120720956800556938803 100=true := by decide +kernel
private theorem rows23401 : batch 23401 758919265790809843071154494241 100=true := by decide +kernel
private theorem rows23501 : batch 23501 206176979736671263411695466931 100=true := by decide +kernel
private theorem rows23601 : batch 23601 308618337682168707525635159443 100=true := by decide +kernel
private theorem rows23701 : batch 23701 887817865053102139595977628515 100=true := by decide +kernel
private theorem rows23801 : batch 23801 285097579977532690536858880945 100=true := by decide +kernel
private theorem rows23901 : batch 23901 894785960933725955929474183609 100=true := by decide +kernel
private theorem rows24001 : batch 24001 125828745112553276422938112569 100=true := by decide +kernel
private theorem rows24101 : batch 24101 127006330476009025017420028211 100=true := by decide +kernel
private theorem rows24201 : batch 24201 880704551654864427836484721955 100=true := by decide +kernel
private theorem rows24301 : batch 24301 759973352933427225162614349331 100=true := by decide +kernel
private theorem rows24401 : batch 24401 285463170245258093104817478453 100=true := by decide +kernel
private theorem rows24501 : batch 24501 245481574622957556075601169585 100=true := by decide +kernel
private theorem rows24601 : batch 24601 125829349517247303023995359777 100=true := by decide +kernel
private theorem rows24701 : batch 24701 304777120697833599505190303159 100=true := by decide +kernel
private theorem rows24801 : batch 24801 292681062706257002847467673011 100=true := by decide +kernel
private theorem rows24901 : batch 24901 729447824438947628321768315697 100=true := by decide +kernel
private theorem rows25001 : batch 25001 44916113264878255465703872819 100=true := by decide +kernel
private theorem rows25101 : batch 25101 267921654241459235391056492091 100=true := by decide +kernel
private theorem rows25201 : batch 25201 722709422538508225031194252187 100=true := by decide +kernel
private theorem rows25301 : batch 25301 837799768708859439758731581745 100=true := by decide +kernel
private theorem rows25401 : batch 25401 822480116618469338279872926873 100=true := by decide +kernel
private theorem rows25501 : batch 25501 728125488231044431350777224003 100=true := by decide +kernel
private theorem rows25601 : batch 25601 126774275016577841747656806833 100=true := by decide +kernel
private theorem rows25701 : batch 25701 305521070322756595327639324307 100=true := by decide +kernel
private theorem rows25801 : batch 25801 882875700080692620125954871917 100=true := by decide +kernel
private theorem rows25901 : batch 25901 134192828972996847149293738291 100=true := by decide +kernel
private theorem rows26001 : batch 26001 285257200245955315966263538739 100=true := by decide +kernel
private theorem rows26101 : batch 26101 761510955285452915331440972601 100=true := by decide +kernel
private theorem rows26201 : batch 26201 761066210456378499135174312375 100=true := by decide +kernel
private theorem rows26301 : batch 26301 261267132959613532188171677851 100=true := by decide +kernel
private theorem rows26401 : batch 26401 760592268389921992330092255353 100=true := by decide +kernel
private theorem rows26501 : batch 26501 679516923502423685816529821493 100=true := by decide +kernel
private theorem rows26601 : batch 26601 281381986288352871770863778961 100=true := by decide +kernel
private theorem rows26701 : batch 26701 927897833164480000586151416633 100=true := by decide +kernel
private theorem rows26801 : batch 26801 144714727680641543063081766709 100=true := by decide +kernel
private theorem rows26901 : batch 26901 760464630968126613072650018355 100=true := by decide +kernel
private theorem rows27001 : batch 27001 888293425592083412257953395315 100=true := by decide +kernel
private theorem rows27101 : batch 27101 758558907444418348004453030195 100=true := by decide +kernel
private theorem rows27201 : batch 27201 285095655762565440603634087705 100=true := by decide +kernel
private theorem rows27301 : batch 27301 137597036722522795064396255685 100=true := by decide +kernel
private theorem rows27401 : batch 27401 127243358451064649157748928819 100=true := by decide +kernel
private theorem rows27501 : batch 27501 786616235408253933811236289691 100=true := by decide +kernel
private theorem rows27601 : batch 27601 767737529538238967362075333529 100=true := by decide +kernel
private theorem rows27701 : batch 27701 203749003340820147239594338101 100=true := by decide +kernel
private theorem rows27801 : batch 27801 919082506971135935168797851027 100=true := by decide +kernel
private theorem rows27901 : batch 27901 768977887339686055232314317593 100=true := by decide +kernel

theorem through28001 : Checked 22601 28001 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows22601)
    (Checked.join (chunk rows22701)
    (chunk rows22801)))
    (Checked.join (chunk rows22901)
    (Checked.join (chunk rows23001)
    (chunk rows23101))))
    (Checked.join (Checked.join (chunk rows23201)
    (Checked.join (chunk rows23301)
    (chunk rows23401)))
    (Checked.join (Checked.join (chunk rows23501)
    (chunk rows23601))
    (Checked.join (chunk rows23701)
    (chunk rows23801)))))
    (Checked.join (Checked.join (Checked.join (chunk rows23901)
    (Checked.join (chunk rows24001)
    (chunk rows24101)))
    (Checked.join (Checked.join (chunk rows24201)
    (chunk rows24301))
    (Checked.join (chunk rows24401)
    (chunk rows24501))))
    (Checked.join (Checked.join (chunk rows24601)
    (Checked.join (chunk rows24701)
    (chunk rows24801)))
    (Checked.join (Checked.join (chunk rows24901)
    (chunk rows25001))
    (Checked.join (chunk rows25101)
    (chunk rows25201))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows25301)
    (Checked.join (chunk rows25401)
    (chunk rows25501)))
    (Checked.join (chunk rows25601)
    (Checked.join (chunk rows25701)
    (chunk rows25801))))
    (Checked.join (Checked.join (chunk rows25901)
    (Checked.join (chunk rows26001)
    (chunk rows26101)))
    (Checked.join (Checked.join (chunk rows26201)
    (chunk rows26301))
    (Checked.join (chunk rows26401)
    (chunk rows26501)))))
    (Checked.join (Checked.join (Checked.join (chunk rows26601)
    (Checked.join (chunk rows26701)
    (chunk rows26801)))
    (Checked.join (Checked.join (chunk rows26901)
    (chunk rows27001))
    (Checked.join (chunk rows27101)
    (chunk rows27201))))
    (Checked.join (Checked.join (chunk rows27301)
    (Checked.join (chunk rows27401)
    (chunk rows27501)))
    (Checked.join (Checked.join (chunk rows27601)
    (chunk rows27701))
    (Checked.join (chunk rows27801)
    (chunk rows27901)))))))

#print axioms through28001
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
