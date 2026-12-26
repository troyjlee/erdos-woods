import Three.Residue.First
import Three.Residue.Extension
import Three.Residue.Return

/-!
# Two-level arithmetic residue approximation at exponents 51 through 190

This theorem specializes the uniform Project 11 residue construction
to length two. The reference statement in §§9–10 of justin, Hexagon
2612.05329v1, has C = 1141. We preserve the good prime sets and the
representation, and obtain the stronger weighted bound C ≥ 126 from `SizesAt`
by tracking the true length of each interpolation and using separate
bounds for the two levels. The linear exchange estimate in `Shear`
reduces the required starting precision. A joint potential for the
height and all local errors in `Harness` keeps the iteration within
the reduced budget.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

/-- Separate level and height exponents in the two-step approximation. -/
theorem weightedMaxLog {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {b C : ℕ} (hb : 51 ≤ b) (hb' : b ≤ 190) (hC : 3*b+19 ≤ C)
    (h : SizesAt (3*b-29) J t) : ResultLevel d b C J t := by
  let _ := localScale t
  exact fromWindows d hc hb hb' hC h
    (fun _ w B good => ⟨w.first hc B good, w.extend hc B good⟩)

/-- A shorter prime window permits the same approximation at height 124. -/
theorem rondo {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Rondo J t) : ResultLevel d 51 172 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

theorem rondo123 {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : SizesAt 123 J t)
    (hmarg : 10^108 * (2 * Real.log J + 4)^58 * t ^ 123 ≤ J) :
    ResultLevelReal d 51 172 (8 * 10^108 * (2 * Real.log J + 4)^60 * t ^ 171) J t := by
  let _ := localScale t
  exact fromWindows51Real d hc h hmarg
    (fun _ w B good => ⟨w.first hc B good, w.extend hc B good⟩)

/-- The 48th moment permits ⌈λ³/t⁴⌉ samples. The initial angular
average uses a lower order chosen relative to the squared mesh. -/
theorem quaver {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Quaver J t) : ResultLevel d 51 172 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- Each basic projection pays for its occupied width. The 32nd-moment
bound allows a sample count of ⌈λ³/t³⌉ while preserving the error scale. -/
theorem partita {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Partita J t) : ResultLevel d 51 173 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- The exact angular order and separate sampling budgets for the first
and final projections give an interpolation cost bounded by t^185. -/
theorem oratorio {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Oratorio J t) : ResultLevel d 51 185 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- Charge 4λB/t for the side step alone and keep the full mesh B for transport.
The resulting bound includes the complete factor from the sampling overhead. -/
theorem minuet {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Minuet J t) : ResultLevel d 51 196 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

theorem lyric {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Lyric J t) : ResultLevel d 51 197 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

theorem jade {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Jade J t) : ResultLevel d 51 197 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- The cubic relation is sufficient. We count two copies of the prime budget
and absorb the ball radius of the interpolation into the logarithmic reserve. -/
theorem iris {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Iris J t) : ResultLevel d 51 199 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- A 24th moment sampling estimate and a logarithmic clipping threshold
suffice for interpolation error t^201 when t^155 ≤ J. -/
theorem harp {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Harp J t) : ResultLevel d 51 201 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

/-- The return projection has width 32t. This saves one factor of λ
in the outer height allowance. -/
theorem gale {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Gale J t) : ResultLevel d 53 216 J t :=
  weightedMaxLog d hc (by decide) (by decide) (by decide) (h.lower (by decide))

theorem flight {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Flight J t) : ResultLevel d 53 216 J t :=
  gale d hc (h.lower (by decide))

/-- At b=53 the unscaled interpolation error may be as large as t^248.
For the weighted lift this only requires t^215 ≤ J. -/
theorem echo {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Echo J t) : ResultLevel d 53 248 J t :=
  weightedMaxLog d hc (by decide) (by decide) (by decide) (h.lower (by decide))

theorem maxLogLevel {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {b C : ℕ} (hb : 51 ≤ b) (hb' : b ≤ 190) (hC : 3*b+19 ≤ C)
    (h : SizesAt C J t) : ResultLevel d b C J t :=
  weightedMaxLog d hc hb hb' hC (h.lower (by omega))

/-- Height exponent 248 with level exponent 53 via exact projections. -/
theorem dune {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Dune J t) : ResultLevel d 53 248 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- Height exponent 276 with level exponent 53 via exact projections. -/
theorem crest {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Crest J t) : ResultLevel d 53 276 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- Height exponent 306 with level exponent 60 via exact projections. -/
theorem flat {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Flat J t) : ResultLevel d 60 306 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- Height exponent 520 with level exponent 110. -/
theorem packed {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Packed J t) : ResultLevel d 110 520 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- Height exponent 536 with level exponent 110. -/
theorem balanced {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Balanced J t) : ResultLevel d 110 536 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- Height exponent 736 with level exponent 160. -/
theorem swift {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Swift J t) : ResultLevel d 160 736 J t :=
  maxLogLevel d hc (by decide) (by decide) (by decide) h

/-- The two-step approximation with any height exponent at least 856. -/
theorem maxLogAt {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {C : ℕ} (hC : 856 ≤ C) (h : SizesAt C J t) : ResultAt d C J t :=
  maxLogLevel d hc (by decide) le_rfl (by omega) h

/-- Height exponent 856 with level exponent 190. -/
theorem brief {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Brief J t) : ResultAt d 856 J t :=
  maxLogAt d hc (by decide) h

/-- Height exponent 971 with level exponent 190. -/
theorem compact {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Compact J t) : ResultAt d 971 J t :=
  maxLogAt d hc (by decide : 856 ≤ 971) h

/-- The statement at the original scale. -/
theorem maxLog {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Sizes J t) : Result d J t :=
  maxLogAt d hc (by decide : 856 ≤ 1141) h.toAt

#print axioms rondo
#print axioms oratorio
#print axioms minuet
#print axioms lyric
#print axioms jade
#print axioms gale
#print axioms flight
#print axioms echo
#print axioms dune
#print axioms crest
#print axioms flat
#print axioms packed
#print axioms balanced
#print axioms swift
#print axioms brief
#print axioms compact
#print axioms maxLog

end ErdosWoods.Three.Residue
