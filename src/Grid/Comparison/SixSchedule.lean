module

public import Grid.Comparison.SixWitness

/-!
# Propagating six individual estimates through an interval schedule

Only the choice of a calibration depends on the number of bands in
the spectral argument. The list layout, numerical charges and prices
are all checked by reduction, independently of the real estimates.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

inductive Size where
  | n8 | n16 | n32 | n50
  deriving DecidableEq, Repr

structure Entry where
  band : Band
  size : Size
  weights : Weights
  charges : Charges

abbrev Catalog := Size → Calibration

def Entry.witness (c : Catalog) (e : Entry) : Witness :=
  ⟨c e.size, e.weights, e.charges⟩

def checked (c : Catalog) : ℕ → List Entry → Bool
  | _, [] => true
  | L, e :: es => decide ((e.witness c).Fits L e.band) && checked c e.band.next es

/-- Analytic input independent of the chosen interval schedule. -/
def SixInput (c : Catalog) : Prop :=
  ∀ s y, Row.Ready y (c s).cut → (c s).Six y

theorem estimates {L : ℕ} {es : List Entry} {c : Catalog} (ok : checked c L es = true)
    (analytic : SixInput c) : Band.Estimates L (es.map Entry.band) := by
  induction es generalizing L with
  | nil => simp [Band.Estimates]
  | cons e es ih =>
    rw [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.map_cons, Band.Estimates]
    refine ⟨fun y lo _ => ?_, ih ok.2⟩
    have fit := ok.1
    have h := fit.weighted lo (analytic e.size y (fit.ready lo))
    have positive := (fit.ready lo).positive
    obtain ⟨_,_,_,_,_,_,_,_,_,accepted⟩ := fit
    exact h.estimate accepted positive

theorem bound {L k y : ℕ} {es : List Entry} {c : Catalog} (hk : 26 ≤ k)
    (ok : checked c L es = true) (valid : Band.valid k L (es.map Entry.band) = true)
    (analytic : SixInput c) (search : Band.Covered L (es.map Entry.band))
    (hy : L ≤ y) : PassesAt k y :=
  Band.passes hk valid (estimates ok analytic) search hy

#print axioms bound
end ErdosWoods.Comparison.Four.Spectral
