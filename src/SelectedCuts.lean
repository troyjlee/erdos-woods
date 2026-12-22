import SelectedPartition
import SelectedPacket
import OAI.NumberTheory.Beal.JetBounds.Frame

/-!
# Frequency panels for both quadratic columns

Besides the shifted spectral endpoints the subdivision may include an
arbitrary finite set of auxiliary cuts in base frequency. The requests
and their order of enumeration are constant on each half-open part.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Four.Spectral (Size Segment column)
open scoped Classical

def base (p : Nat.Primes) : Band :=
  ⟨1,p.val,zero_lt_one,by exact_mod_cast p.prop.one_lt⟩

theorem period (p : Nat.Primes) : Period p (base p) := (mul_one _).symm

def endpoints (s : Size) : Finset ℝ :=
  {(6:ℝ) - s.width,(6:ℝ) + s.width} ∪
  s.slots.toFinset.biUnion (fun x => {(x.a:ℝ),(x.b:ℝ)}) ∪
  (univ : Finset Bool).biUnion (fun b => (column s (power b)).toFinset.biUnion
    fun I => {(I.A:ℝ)/20,(I.B:ℝ)/20})

def cuts (s : Size) (p : Nat.Primes) (extra : Finset ℝ) : Finset ℝ :=
  extra ∪ (range 10).biUnion fun i => (endpoints s).image fun a => a / (p.val:ℝ)^i

def panels (s : Size) (p : Nat.Primes) (extra : Finset ℝ) :=
  division (base p) (cuts s p extra)

variable {s : Size} {p : Nat.Primes} {extra : Finset ℝ} {I : Band} {u v : ℝ}
  (h : Clean (cuts s p extra) I) (hu : u ∈ I) (hv : v ∈ I)
include h hu hv

theorem Clean.frequency {i : ℕ} (hi : i < 10) {a b : ℝ}
    (ha : a ∈ endpoints s) (hb : b ∈ endpoints s) :
    (p.val:ℝ)^i*u ∈ Set.Ico a b ↔ (p.val:ℝ)^i*v ∈ Set.Ico a b := by
  have mem (x : ℝ) (hx : x ∈ endpoints s) : x / (p.val:ℝ)^i ∈ cuts s p extra :=
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ hx⟩)
  have hp : 0 < (p.val:ℝ)^i := pow_pos (by exact_mod_cast p.prop.pos) _
  rw [mul_comm _ u,mul_comm _ v]
  simpa only [Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp] using
    h.segment hu hv (mem _ ha) (mem _ hb)

theorem Clean.slot {i : ℕ} (hi : i < 10) {x : Four.Spectral.Slot} (hx : x ∈ s.slots) :
    (p.val:ℝ)^i*u ∈ Set.Ico (x.a:ℝ) x.b ↔ (p.val:ℝ)^i*v ∈ Set.Ico (x.a:ℝ) x.b := by
  apply h.frequency hu hv hi <;>
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,List.mem_toFinset.mpr hx,by simp⟩))

theorem Clean.middle {i : ℕ} (hi : i < 10) :
    (p.val:ℝ)^i*u ∈ Set.Ico (6-s.width:ℝ) (6+s.width) ↔
      (p.val:ℝ)^i*v ∈ Set.Ico (6-s.width:ℝ) (6+s.width) := by
  apply h.frequency hu hv hi <;> exact mem_union_left _ (mem_union_left _ (by simp))

theorem Clean.cell {i : ℕ} (hi : i < 10) {b : Bool} {J : Segment}
    (hJ : J ∈ column s (power b)) :
    cell J ((p.val:ℝ)^i*u) = cell J ((p.val:ℝ)^i*v) := by
  have hh : (p.val:ℝ)^i*u ∈ Set.Ico ((J.A:ℝ)/20) ((J.B:ℝ)/20) ↔
      (p.val:ℝ)^i*v ∈ Set.Ico ((J.A:ℝ)/20) ((J.B:ℝ)/20) := by
    apply h.frequency hu hv hi <;>
      exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr
        ⟨J,List.mem_toFinset.mpr hJ,by simp⟩⟩)
  simp only [Haar.cell,hh]

theorem Clean.multiplicity {i : ℕ} (hi : i < 10) (b : Bool) :
    multiplicity s p b i u = multiplicity s p b i v := by
  unfold Haar.multiplicity Haar.order
  congr 1
  exact List.map_congr_left fun _ hJ => h.cell hu hv hi (b:=b) hJ

theorem Clean.packet {K : Type} [Field K] (j : Bool ≃ (K →+* ℂ_[p])) :
    packet s p j u = packet s p j v := by
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [stage,stage,h.multiplicity hu hv (List.mem_range.mp hi) false,
    h.multiplicity hu hv (List.mem_range.mp hi) true]

end ErdosWoods.Comparison.Orders.Haar
