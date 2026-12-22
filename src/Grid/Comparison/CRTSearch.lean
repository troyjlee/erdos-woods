module

public import Grid.Comparison.CRTSound
public import Grid.Comparison.ThousandSchedule
public import Grid.Comparison.CRTChecks

/-!
# The finite search for the four-term exponent 1001/1000

The analytic schedule supplies the 33 pairs of endpoints. Lean verifies
each bounded interval by the CRT checker and handles the unbounded
entry by its defining empty-search condition.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem emptyRows : Band.EmptyRows start bands := by
  refine ⟨CRT.empty band00.band (by decide) (by decide) (by decide) CRT.checked5, ?_⟩
  refine ⟨CRT.empty band01.band (by decide) (by decide) (by decide) CRT.checked6, ?_⟩
  refine ⟨CRT.empty band02.band (by decide) (by decide) (by decide) CRT.checked7, ?_⟩
  refine ⟨CRT.empty band03.band (by decide) (by decide) (by decide) CRT.checked8, ?_⟩
  refine ⟨CRT.empty band04.band (by decide) (by decide) (by decide) CRT.checked9, ?_⟩
  refine ⟨CRT.empty band05.band (by decide) (by decide) (by decide) CRT.checked10, ?_⟩
  refine ⟨CRT.empty band06.band (by decide) (by decide) (by decide) CRT.checked11, ?_⟩
  refine ⟨CRT.empty band07.band (by decide) (by decide) (by decide) CRT.checked12, ?_⟩
  refine ⟨CRT.empty band08.band (by decide) (by decide) (by decide) CRT.checked13, ?_⟩
  refine ⟨CRT.empty band09.band (by decide) (by decide) (by decide) CRT.checked14, ?_⟩
  refine ⟨CRT.empty band10.band (by decide) (by decide) (by decide) CRT.checked15, ?_⟩
  refine ⟨CRT.empty band11.band (by decide) (by decide) (by decide) CRT.checked16, ?_⟩
  refine ⟨CRT.empty band12.band (by decide) (by decide) (by decide) CRT.checked17, ?_⟩
  refine ⟨CRT.empty band13.band (by decide) (by decide) (by decide) CRT.checked18, ?_⟩
  refine ⟨CRT.empty band14.band (by decide) (by decide) (by decide) CRT.checked19, ?_⟩
  refine ⟨CRT.empty band15.band (by decide) (by decide) (by decide) CRT.checked20, ?_⟩
  refine ⟨CRT.empty band16.band (by decide) (by decide) (by decide) CRT.checked21, ?_⟩
  refine ⟨CRT.empty band17.band (by decide) (by decide) (by decide) CRT.checked23, ?_⟩
  refine ⟨CRT.empty band18.band (by decide) (by decide) (by decide) CRT.checked25, ?_⟩
  refine ⟨CRT.empty band19.band (by decide) (by decide) (by decide) CRT.checked27, ?_⟩
  refine ⟨CRT.empty band20.band (by decide) (by decide) (by decide) CRT.checked29, ?_⟩
  refine ⟨CRT.empty band21.band (by decide) (by decide) (by decide) CRT.checked31, ?_⟩
  refine ⟨CRT.empty band22.band (by decide) (by decide) (by decide) CRT.checked33, ?_⟩
  refine ⟨CRT.empty band23.band (by decide) (by decide) (by decide) CRT.checked36, ?_⟩
  refine ⟨CRT.empty band24.band (by decide) (by decide) (by decide) CRT.checked39, ?_⟩
  refine ⟨CRT.empty band25.band (by decide) (by decide) (by decide) CRT.checked42, ?_⟩
  refine ⟨CRT.empty band26.band (by decide) (by decide) (by decide) CRT.checked46, ?_⟩
  refine ⟨CRT.empty band27.band (by decide) (by decide) (by decide) CRT.checked50, ?_⟩
  refine ⟨CRT.empty band28.band (by decide) (by decide) (by decide) CRT.checked55, ?_⟩
  refine ⟨CRT.empty band29.band (by decide) (by decide) (by decide) CRT.checked62, ?_⟩
  refine ⟨CRT.empty band30.band (by decide) (by decide) (by decide) CRT.checked71, ?_⟩
  refine ⟨CRT.empty band31.band (by decide) (by decide) (by decide) CRT.checked83, ?_⟩
  refine ⟨CRT.empty band32.band (by decide) (by decide) (by decide) CRT.checked100, ?_⟩
  exact ⟨fun h => (h rfl).elim, trivial⟩

theorem search : Search := Band.coverage_of_empty valid emptyRows

#print axioms search

end ErdosWoods.Comparison.Four.Thousand
