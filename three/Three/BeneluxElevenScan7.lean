import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 33401 ≤ X < 38801, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows33401 : batch 33401 285716603128417608011188149683 100=true := by decide +kernel
private theorem rows33501 : batch 33501 252923720227818637749730875539 100=true := by decide +kernel
private theorem rows33601 : batch 33601 759663791822155288816594819377 100=true := by decide +kernel
private theorem rows33701 : batch 33701 124668344534520795804244498867 100=true := by decide +kernel
private theorem rows33801 : batch 33801 121842321531133722038409311385 100=true := by decide +kernel
private theorem rows33901 : batch 33901 759538141778752344863695541019 100=true := by decide +kernel
private theorem rows34001 : batch 34001 758365479181877179131584786727 100=true := by decide +kernel
private theorem rows34101 : batch 34101 122932273164813445591857707059 100=true := by decide +kernel
private theorem rows34201 : batch 34201 769015968516420139339677274649 100=true := by decide +kernel
private theorem rows34301 : batch 34301 799846731457936545855755734929 100=true := by decide +kernel
private theorem rows34401 : batch 34401 253530600998262916272335953843 100=true := by decide +kernel
private theorem rows34501 : batch 34501 757797664028264528011500623609 100=true := by decide +kernel
private theorem rows34601 : batch 34601 305598585201417614009121888563 100=true := by decide +kernel
private theorem rows34701 : batch 34701 750101871756460183311519167731 100=true := by decide +kernel
private theorem rows34801 : batch 34801 126757219171549552016641659705 100=true := by decide +kernel
private theorem rows34901 : batch 34901 285743615502771891353114839477 100=true := by decide +kernel
private theorem rows35001 : batch 35001 296391853465250017099516576921 100=true := by decide +kernel
private theorem rows35101 : batch 35101 722400013925446375681784591155 100=true := by decide +kernel
private theorem rows35201 : batch 35201 203985952209439985097902865817 100=true := by decide +kernel
private theorem rows35301 : batch 35301 899113926463590250601214220083 100=true := by decide +kernel
private theorem rows35401 : batch 35401 244717534935320673233809939297 100=true := by decide +kernel
private theorem rows35501 : batch 35501 758764405227195728733931157811 100=true := by decide +kernel
private theorem rows35601 : batch 35601 913507395647168961418215657619 100=true := by decide +kernel
private theorem rows35701 : batch 35701 769904074014068151572159994273 100=true := by decide +kernel
private theorem rows35801 : batch 35801 134351844043166880442881776053 100=true := by decide +kernel
private theorem rows35901 : batch 35901 265252356325031279945477363257 100=true := by decide +kernel
private theorem rows36001 : batch 36001 771762648578635746824683295523 100=true := by decide +kernel
private theorem rows36101 : batch 36101 45235064983031688913982058805 100=true := by decide +kernel
private theorem rows36201 : batch 36201 285871797464985174118224731315 100=true := by decide +kernel
private theorem rows36301 : batch 36301 759344638172639451772538297139 100=true := by decide +kernel
private theorem rows36401 : batch 36401 997955200019061917498897296819 100=true := by decide +kernel
private theorem rows36501 : batch 36501 308004800155013215683654291635 100=true := by decide +kernel
private theorem rows36601 : batch 36601 759770706567649288760318865721 100=true := by decide +kernel
private theorem rows36701 : batch 36701 124791545170900442780920289683 100=true := by decide +kernel
private theorem rows36801 : batch 36801 261589310685770566845035287995 100=true := by decide +kernel
private theorem rows36901 : batch 36901 768822710565722687098095573937 100=true := by decide +kernel
private theorem rows37001 : batch 37001 45563439472511051174126000435 100=true := by decide +kernel
private theorem rows37101 : batch 37101 285250511576674215217127853203 100=true := by decide +kernel
private theorem rows37201 : batch 37201 254584107382583984633450959713 100=true := by decide +kernel
private theorem rows37301 : batch 37301 48058698948693513997219765297 100=true := by decide +kernel
private theorem rows37401 : batch 37401 721007712124788875649744051355 100=true := by decide +kernel
private theorem rows37501 : batch 37501 877884723307796397289762755169 100=true := by decide +kernel
private theorem rows37601 : batch 37601 283189950376149552132911249713 100=true := by decide +kernel
private theorem rows37701 : batch 37701 255385103083999348645709845563 100=true := by decide +kernel
private theorem rows37801 : batch 37801 759044897378675012417547768723 100=true := by decide +kernel
private theorem rows37901 : batch 37901 758356262747551959456945500979 100=true := by decide +kernel
private theorem rows38001 : batch 38001 897264381082983000386460783257 100=true := by decide +kernel
private theorem rows38101 : batch 38101 767739267295298688258342623705 100=true := by decide +kernel
private theorem rows38201 : batch 38201 205558160832755717248359047473 100=true := by decide +kernel
private theorem rows38301 : batch 38301 756905552469736252247123801523 100=true := by decide +kernel
private theorem rows38401 : batch 38401 729518473190536965746542613069 100=true := by decide +kernel
private theorem rows38501 : batch 38501 681207564497729110729383704885 100=true := by decide +kernel
private theorem rows38601 : batch 38601 285254629360287216421100401843 100=true := by decide +kernel
private theorem rows38701 : batch 38701 94957614829353421041347105337 100=true := by decide +kernel

theorem through38801 : Checked 33401 38801 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows33401)
    (Checked.join (chunk rows33501)
    (chunk rows33601)))
    (Checked.join (chunk rows33701)
    (Checked.join (chunk rows33801)
    (chunk rows33901))))
    (Checked.join (Checked.join (chunk rows34001)
    (Checked.join (chunk rows34101)
    (chunk rows34201)))
    (Checked.join (Checked.join (chunk rows34301)
    (chunk rows34401))
    (Checked.join (chunk rows34501)
    (chunk rows34601)))))
    (Checked.join (Checked.join (Checked.join (chunk rows34701)
    (Checked.join (chunk rows34801)
    (chunk rows34901)))
    (Checked.join (Checked.join (chunk rows35001)
    (chunk rows35101))
    (Checked.join (chunk rows35201)
    (chunk rows35301))))
    (Checked.join (Checked.join (chunk rows35401)
    (Checked.join (chunk rows35501)
    (chunk rows35601)))
    (Checked.join (Checked.join (chunk rows35701)
    (chunk rows35801))
    (Checked.join (chunk rows35901)
    (chunk rows36001))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows36101)
    (Checked.join (chunk rows36201)
    (chunk rows36301)))
    (Checked.join (chunk rows36401)
    (Checked.join (chunk rows36501)
    (chunk rows36601))))
    (Checked.join (Checked.join (chunk rows36701)
    (Checked.join (chunk rows36801)
    (chunk rows36901)))
    (Checked.join (Checked.join (chunk rows37001)
    (chunk rows37101))
    (Checked.join (chunk rows37201)
    (chunk rows37301)))))
    (Checked.join (Checked.join (Checked.join (chunk rows37401)
    (Checked.join (chunk rows37501)
    (chunk rows37601)))
    (Checked.join (Checked.join (chunk rows37701)
    (chunk rows37801))
    (Checked.join (chunk rows37901)
    (chunk rows38001))))
    (Checked.join (Checked.join (chunk rows38101)
    (Checked.join (chunk rows38201)
    (chunk rows38301)))
    (Checked.join (Checked.join (chunk rows38401)
    (chunk rows38501))
    (Checked.join (chunk rows38601)
    (chunk rows38701)))))))

#print axioms through38801
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
