import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 17201 ≤ X < 22601, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows17201 : batch 17201 282977732093458980279330525491 100=true := by decide +kernel
private theorem rows17301 : batch 17301 935015991989727023697510381211 100=true := by decide +kernel
private theorem rows17401 : batch 17401 135113899844642334728791366417 100=true := by decide +kernel
private theorem rows17501 : batch 17501 127296439625797866399829580211 100=true := by decide +kernel
private theorem rows17601 : batch 17601 249819199875690861390188884401 100=true := by decide +kernel
private theorem rows17701 : batch 17701 724373511631660268100642774057 100=true := by decide +kernel
private theorem rows17801 : batch 17801 204010735190588560704353704245 100=true := by decide +kernel
private theorem rows17901 : batch 17901 285095651010079474943125960083 100=true := by decide +kernel
private theorem rows18001 : batch 18001 759392841488274450882787973937 100=true := by decide +kernel
private theorem rows18101 : batch 18101 213633765972828467646973555505 100=true := by decide +kernel
private theorem rows18201 : batch 18201 889212814704434088944795234961 100=true := by decide +kernel
private theorem rows18301 : batch 18301 760747065257364793687977202481 100=true := by decide +kernel
private theorem rows18401 : batch 18401 285279572164973137318225628593 100=true := by decide +kernel
private theorem rows18501 : batch 18501 146758283521186760321274589587 100=true := by decide +kernel
private theorem rows18601 : batch 18601 729834832071169860371664181737 100=true := by decide +kernel
private theorem rows18701 : batch 18701 126620121185325134285208983857 100=true := by decide +kernel
private theorem rows18801 : batch 18801 309958433168464606177309334579 100=true := by decide +kernel
private theorem rows18901 : batch 18901 918004137539981077552166916883 100=true := by decide +kernel
private theorem rows19001 : batch 19001 916754122665521533811462576545 100=true := by decide +kernel
private theorem rows19101 : batch 19101 299331975659510681110994171545 100=true := by decide +kernel
private theorem rows19201 : batch 19201 757834387308413591288865329763 100=true := by decide +kernel
private theorem rows19301 : batch 19301 283228621981115198738271531441 100=true := by decide +kernel
private theorem rows19401 : batch 19401 780433057872084940780691101747 100=true := by decide +kernel
private theorem rows19501 : batch 19501 767894007734101821086275580729 100=true := by decide +kernel
private theorem rows19601 : batch 19601 47411303105285046291295595955 100=true := by decide +kernel
private theorem rows19701 : batch 19701 761090854865503993593117382843 100=true := by decide +kernel
private theorem rows19801 : batch 19801 754122151819366010353957870137 100=true := by decide +kernel
private theorem rows19901 : batch 19901 362584930632400662629253880629 100=true := by decide +kernel
private theorem rows20001 : batch 20001 905439013955816562279443019419 100=true := by decide +kernel
private theorem rows20101 : batch 20101 917839875556331710692894284081 100=true := by decide +kernel
private theorem rows20201 : batch 20201 124223413935071310308353225652 100=true := by decide +kernel
private theorem rows20301 : batch 20301 181262945732325642605069711091 100=true := by decide +kernel
private theorem rows20401 : batch 20401 252909817848279511577077715553 100=true := by decide +kernel
private theorem rows20501 : batch 20501 284979712663874900849080372539 100=true := by decide +kernel
private theorem rows20601 : batch 20601 126799022389703198779316475699 100=true := by decide +kernel
private theorem rows20701 : batch 20701 95509036616412088608094204769 100=true := by decide +kernel
private theorem rows20801 : batch 20801 45556237868236361362222848307 100=true := by decide +kernel
private theorem rows20901 : batch 20901 758607721527164969981683801747 100=true := by decide +kernel
private theorem rows21001 : batch 21001 731808254407592603071582147345 100=true := by decide +kernel
private theorem rows21101 : batch 21101 758360645247186219645152123697 100=true := by decide +kernel
private theorem rows21201 : batch 21201 270242792967608685122712843833 100=true := by decide +kernel
private theorem rows21301 : batch 21301 759615283389996972742615800203 100=true := by decide +kernel
private theorem rows21401 : batch 21401 243634336741317630393847085349 100=true := by decide +kernel
private theorem rows21501 : batch 21501 308615916288757298921408664755 100=true := by decide +kernel
private theorem rows21601 : batch 21601 728589489468578738795871572881 100=true := by decide +kernel
private theorem rows21701 : batch 21701 213304934465039459271448939441 100=true := by decide +kernel
private theorem rows21801 : batch 21801 285719471336118249366421615539 100=true := by decide +kernel
private theorem rows21901 : batch 21901 126145408165519405864363659897 100=true := by decide +kernel
private theorem rows22001 : batch 22001 679359668553244493914909674935 100=true := by decide +kernel
private theorem rows22101 : batch 22101 879463590335707262738763429051 100=true := by decide +kernel
private theorem rows22201 : batch 22201 284594498454232332420112226585 100=true := by decide +kernel
private theorem rows22301 : batch 22301 124840466526375015653758418227 100=true := by decide +kernel
private theorem rows22401 : batch 22401 756905666136701670492267426971 100=true := by decide +kernel
private theorem rows22501 : batch 22501 726742399810196790878756639601 100=true := by decide +kernel

theorem through22601 : Checked 17201 22601 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows17201)
    (Checked.join (chunk rows17301)
    (chunk rows17401)))
    (Checked.join (chunk rows17501)
    (Checked.join (chunk rows17601)
    (chunk rows17701))))
    (Checked.join (Checked.join (chunk rows17801)
    (Checked.join (chunk rows17901)
    (chunk rows18001)))
    (Checked.join (Checked.join (chunk rows18101)
    (chunk rows18201))
    (Checked.join (chunk rows18301)
    (chunk rows18401)))))
    (Checked.join (Checked.join (Checked.join (chunk rows18501)
    (Checked.join (chunk rows18601)
    (chunk rows18701)))
    (Checked.join (Checked.join (chunk rows18801)
    (chunk rows18901))
    (Checked.join (chunk rows19001)
    (chunk rows19101))))
    (Checked.join (Checked.join (chunk rows19201)
    (Checked.join (chunk rows19301)
    (chunk rows19401)))
    (Checked.join (Checked.join (chunk rows19501)
    (chunk rows19601))
    (Checked.join (chunk rows19701)
    (chunk rows19801))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows19901)
    (Checked.join (chunk rows20001)
    (chunk rows20101)))
    (Checked.join (chunk rows20201)
    (Checked.join (chunk rows20301)
    (chunk rows20401))))
    (Checked.join (Checked.join (chunk rows20501)
    (Checked.join (chunk rows20601)
    (chunk rows20701)))
    (Checked.join (Checked.join (chunk rows20801)
    (chunk rows20901))
    (Checked.join (chunk rows21001)
    (chunk rows21101)))))
    (Checked.join (Checked.join (Checked.join (chunk rows21201)
    (Checked.join (chunk rows21301)
    (chunk rows21401)))
    (Checked.join (Checked.join (chunk rows21501)
    (chunk rows21601))
    (Checked.join (chunk rows21701)
    (chunk rows21801))))
    (Checked.join (Checked.join (chunk rows21901)
    (Checked.join (chunk rows22001)
    (chunk rows22101)))
    (Checked.join (Checked.join (chunk rows22201)
    (chunk rows22301))
    (Checked.join (chunk rows22401)
    (chunk rows22501)))))))

#print axioms through22601
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
