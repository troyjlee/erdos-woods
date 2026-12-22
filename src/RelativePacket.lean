import RelativeShare
import RelativeAccumulate

/-!
# The actual prime-period packet

Use one pair of compatible prisms at p. Both columns use one flag
basis and one rational diagonal displacement. The zero- and first-order
equations at any requested slot therefore refer to the same inputs.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField OAI.NumberTheory.Beal.Jets
variable {E K : Type} [Field K] [NumberField K] [Field E] [NumberField E]

structure DualPair (p : Nat.Primes) (f : K →+* E) where
  P : Prism p K
  Q : Prism p E
  m : Restriction f P Q
  U : Dual P
  V : Dual Q
  small : P.Lifts
  large : Q.Lifts
  hom : Homogeneous Q
  compat (s : ℕ) (τ : E →+* ℂ_[p]) (x : P.R) :
    V.ev2 (s,τ) (m.map x) = U.ev2 (s,τ.comp f) x

theorem dualPair_exists [IsGalois ℚ K] [IsGalois ℚ E] (p : Nat.Primes) (f : K →+* E) : Nonempty (DualPair p f) := by
  obtain ⟨P,Q,m,U,V,h₁,h₂,h₃,h₄⟩ := commonDual p f
  exact ⟨P,Q,m,U,V,h₁,h₂,h₃,h₄⟩

end ErdosWoods.Comparison.Orders.Descent

namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)
open Local Haar
variable {s : Size} {u : ℝ} {x : Slot} {b c : Bool} {i n : ℕ} {w : Shift}
  (D : Descent.DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt q v.resPrime u)

open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open scoped Classical

abbrev Request := OAI.NumberTheory.Beal.Jets.Slot v.resPrime r.coeff

def period (s : Size) (u : ℝ) : List (r.Request v) :=
  packet s v.resPrime (r.branch (extend v.embedding)) u

def entry (s : Size) (u : ℝ) (j : r.Request v) : Option Slot :=
  active s v.resPrime ((r.branch (extend v.embedding)).symm j.2) j.1 u

theorem entry_at (s : Size) (u : ℝ) (i : ℕ) (b : Bool) :
    r.entry v s u (r.indexAt v i b) = active s v.resPrime b i u := by
  simp [entry,indexAt]

def table (s : Size) (u : ℝ) (j : r.Request v) : Pairing (𝓞 E) :=
  (r.entry v s u j).elim 1 r.packetRows

def relativeAt (s : Size) (j : r.Request v) : Pairing D.P.R :=
  displace D.P (coords (extend v.embedding) (r.table v s u) D.P (r.frameAt v) j) T.x

theorem table_at (hx : active s v.resPrime b i u = some x) :
    r.table v s u (r.indexAt v i b) = r.packetRows x := by
  rw [table,r.entry_at,hx]
  rfl

theorem table_det (s : Size) (u : ℝ) (j : r.Request v) :
    (scaled (r.table v s u j)).det ≠ 0 := by
  rw [scaled,Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (discr_ne_zero E))) ?_
  unfold table
  cases r.entry v s u j with
  | none => exact (Matrix.det_one (n:=Fin 2) (R:=𝓞 E)) ▸ one_ne_zero
  | some x => exact r.packet_det x

theorem relativeAt_det (s : Size) (j : r.Request v) :
    D.P.ev j (r.relativeAt v D T s j).det ≠ 0 := by
  rw [relativeAt,displace,Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_two,
    map_mul,map_mul,bracket_ev j (norm_le T.val T.pos),show bracket D.P T.x 1 = 1 from rfl,
    map_one,mul_one,coords_det _ _ D.m D.U D.V _ j]
  exact mul_ne_zero ((map_ne_zero _).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr (r.table_det v s u j)))
    (pow_ne_zero _ (pow_ne_zero _ T.val.ne))

theorem earlier_of_before (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) (hu : 1 ≤ u)
    {L : List (r.Request v)} {a d : D.P.R}
    (hl : containsEarlier (r.period v s u) L (r.indexAt v i b))
    (h : before D.P (r.relativeAt v D T s) L a d) : r.earlier v D.P T s i a d := by
  intro n hn c hc
  have hmem : r.indexAt v n c ∈ L :=
    hl _ (in_packet _ hu hc) hn
  have he := h _ hmem
  obtain ⟨l,z,hr,hm,_⟩ := r.read_coords v D.m D.U D.V (r.table v s u) hq small
    (active_some.mp hc).1 n c (r.table_at v hc)
  exact hr.kernel (norm_le T.val T.pos) T.val.ne hm.ne he

#print axioms earlier_of_before
#print axioms relativeAt_det
end ErdosWoods.Comparison.Orders.Radicals
