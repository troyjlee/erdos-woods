import OrdersLiteral

/-!
# Piecewise constant profile over a fixed base period

Test the different slot orders on each subband, join the resulting
probes on the same arithmetic alphabet, and add the exact capacities.
The nonoverlap condition concerns the base radii only. All slots
inside one panel may have coinciding radii and arbitrary multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}
variable {r α : Type} [Fintype r] {S : Finset α}

theorem disjoint_sup {w : α → Strip b} (h : ∀ a ∈ S, Disjoint g (w a)) :
    Disjoint g (S.sup w) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sup_insert]
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hf := h a (Finset.mem_insert_self ..)
    refine Strip.disjoint_iff.mpr fun z => ?_
    by_cases hg : g z = 0
    · exact Or.inl hg
    · exact Or.inr (by rw [Strip.sup_apply, (Strip.disjoint_iff.mp hf z).resolve_left hg,
        (Strip.disjoint_iff.mp hs z).resolve_left hg, max_self])

theorem pieces_le {w : α → Strip b} {A : α → BProbe L I (fun i => r → T.X i)}
    (h : ∀ a ∈ S, A a ≤ ambient T I r (w a)) :
    S.sup A ≤ ambient T I r (S.sup w) :=
  Finset.sup_le fun a ha => (h a ha).trans (ambient_mono T I r (Finset.le_sup ha))

theorem add_pieces {w : α → Strip b} {A : α → BProbe L I (fun i => r → T.X i)}
    (h : ∀ a ∈ S, A a ≤ ambient T I r (w a))
    (hd : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Disjoint (w a) (w c)) :
    (S.sup A).cap = ∑ a ∈ S, (A a).cap := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hl := fun i (hi : i ∈ S) => h i (Finset.mem_insert_of_mem hi)
    have hu : ∀ i ∈ S, Disjoint (w a) (w i) :=
      fun i hi => hd a (Finset.mem_insert_self ..) i (Finset.mem_insert_of_mem hi)
        (fun he => ha (he.symm ▸ hi))
    have hm := fun i (hi : i ∈ S) j (hj : j ∈ S) =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sum_insert ha, disjoint_cap T I (h a (Finset.mem_insert_self ..))
      (pieces_le T I hl) (disjoint_sup hu), ih hl hm]

/-- Each piece carries its own slot list and its own integral row representatives. -/
theorem partition (n : ℕ) (w : α → Strip b) (D : α → Band)
    (l h : α → List (Jets.Slot p K)) (F : α → Jets.Slot p K → Pairing P.R)
    (x : α → ℝ)
    (hh : ∀ a ∈ S, ∃ N y, History P (F a) (l a) N (x a) y)
    (hF : ∀ a ∈ S, ∀ i, P.ev i (F a i).det ≠ 0)
    (hs : ∀ a ∈ S, ∀ s ∈ l a++h a, s.1 ≤ b.shifts)
    (hb : ∀ a ∈ S, 2*(n*(l a).length+(h a).length) ≤ b.n)
    (hg : ∀ a ∈ S, (w a).High (D a) (expense P (F a) (l a) (h a) (x a) n))
    (simple : (S.sup w).Simple)
    (hd : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Disjoint (w a) (w c)) :
    ((S.sup fun a => gallery T I (F a) (l a) (h a) n (w a)).pull (literals T (Rows n))).cap =
      ∑ a ∈ S, (volumeWeight (l a) (h a) n * (w a).area -
        (D a).width * expense P (F a) (l a) (h a) (x a) n) := by
  have hf := fun a (_ha : a ∈ S) => gallery_le T I (F a) (l a) (h a) n (w a)
  rw [restrict T I simple (pieces_le T I hf),add_pieces T I hf hd]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨_,_,hh'⟩ := hh a ha
  exact ((measured T I hh' (hF a ha) (hs a ha) (hb a ha)).measure (hg a ha)).2

#print axioms partition
end ErdosWoods.Comparison.Orders.Jet
