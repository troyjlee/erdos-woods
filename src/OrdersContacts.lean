import OrdersPrism

/-!
# Contacts of Fontaine kernel generators

Contact is symmetric even for distinct shifts. Lift the residue of one
generator at the other evaluation by a Teichmüller representative and
compare its valuation in the opposite chart. This works in every OAI
prism, without a closed formula for individual contacts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix NumberField OAI.NumberTheory.Beal.Jets
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable (P : Prism p E)

/-- Discounted contact, with value zero on the diagonal by convention. -/
def contact (i j : Slot p E) := P.w i (P.eta j)

@[simp] theorem contact_self (i : Slot p E) : contact P i i = 0 := by
  simp [contact, Prism.w]

theorem teich_residue (i j : Slot p E) (x : P.R)
    (h : P.ev i x = 0) (nz : P.ev j x ≠ 0) :
    P.w i (P.eta j) ≤ P.w j x := by
  let t := P.teich j.1 (P.ev j x)
  have ht : P.ev j t = P.ev j x := P.ev_teich _ j.2 _ (P.norm_ev_le_one ..)
  have ht' : t ≠ 0 := fun h0 => nz (by rw [← ht, h0, map_zero])
  have tr : P.isTeich t := P.isTeich_teich _ _
  have ne : P.ev i t ≠ 0 := P.teich_ne tr ht' _
  obtain ⟨z, hz⟩ := (P.ker j (t-x)).mp (by rw [map_sub, ht, sub_self])
  have he : P.ev i t = P.ev i (P.eta j) * P.ev i z := by
    simpa only [map_sub, h, sub_zero, map_mul] using congrArg (P.ev i) hz
  have hf : P.w i t = P.w i (P.eta j) + P.w i z := by
    have h' := mul_ne_zero_iff.mp (he ▸ ne)
    rw [← P.w_mul h'.1 h'.2]
    unfold Prism.w
    rw [map_mul, he]
  have hw : P.w j t = P.w j x := by unfold Prism.w; rw [ht]
  rw [← hw, P.teich_w tr j i, hf]
  exact le_add_of_nonneg_right (P.w_nonneg ..)

theorem contact_comm (i j : Slot p E) : contact P i j = contact P j i := by
  by_cases h : i = j
  · rw [h]
  · exact le_antisymm (teich_residue P _ _ _ (P.ev_eta_self i) (P.ev_eta_ne (Ne.symm h)))
      (teich_residue P _ _ _ (P.ev_eta_self j) (P.ev_eta_ne h))

def markers (L : List (Slot p E)) := (L.map P.eta).prod

def others (i : Slot p E) (L : List (Slot p E)) :=
  (L.map (fun j => if i = j then 1 else P.eta j)).prod

@[simp] theorem others_cons (i j : Slot p E) (L : List (Slot p E)) :
    others P i (j :: L) = (if i = j then 1 else P.eta j) * others P i L := rfl

theorem others_ne (i : Slot p E) (L : List (Slot p E)) : P.ev i (others P i L) ≠ 0 := by
  induction L with
  | nil => simp [others]
  | cons j L ih =>
    rw [others_cons, map_mul]
    exact mul_ne_zero (by split; simp; exact P.ev_eta_ne ‹_›) ih

theorem markers_split (i : Slot p E) (L : List (Slot p E)) :
    markers P L = P.eta i ^ L.count i * others P i L := by
  induction L with
  | nil => simp [others,markers]
  | cons j L ih =>
    change P.eta j * markers P L = _
    rw [ih, others_cons, List.count_cons]
    by_cases h : i = j
    · subst j
      simp [pow_succ, mul_left_comm, mul_comm]
    · simp [h, Ne.symm h, mul_assoc, mul_left_comm, mul_comm]

def prior (i : Slot p E) (L : List (Slot p E)) := P.w i (others P i L)

@[simp] theorem prior_nil (i : Slot p E) : prior P i [] = 0 := by simp [prior, others]

@[simp] theorem prior_cons (i j : Slot p E) (L : List (Slot p E)) :
    prior P i (j :: L) = contact P i j + prior P i L := by
  by_cases h : i = j
  · simp [prior, h]
  · simp only [prior, others_cons, h, ite_false, contact,
      P.w_mul (P.ev_eta_ne h) (others_ne P i L)]

/-- Ordered cross term and unordered self-contact. Multiplicities in L
are the orders prescribed at the corresponding slots. -/
def cross (L M : List (Slot p E)) : ℝ := (L.map (fun i => prior P i M)).sum

@[simp] theorem cross_nil (M : List (Slot p E)) : cross P [] M = 0 := by simp [cross]

@[simp] theorem cross_cons (i : Slot p E) (L M : List (Slot p E)) :
    cross P (i :: L) M = prior P i M + cross P L M := rfl

theorem cross_cons_right (i : Slot p E) (L M : List (Slot p E)) :
    cross P L (i :: M) = prior P i L + cross P L M := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [cross_cons, prior_cons, ih, prior_cons, cross_cons, contact_comm P j i]
    ring

theorem cross_comm (L M : List (Slot p E)) : cross P L M = cross P M L := by
  induction L with
  | nil => simp [cross]
  | cons i L ih => rw [cross_cons, ih, cross_cons_right]

def interaction (L : List (Slot p E)) := cross P L L / 2

@[simp] theorem interaction_nil : interaction P [] = 0 := by simp [interaction]

theorem interaction_cons (i : Slot p E) (L : List (Slot p E)) :
    interaction P (i :: L) = prior P i L + interaction P L := by
  rw [interaction, cross_cons, prior_cons, contact_self, cross_cons_right, interaction]
  ring

#print axioms contact_comm
#print axioms interaction_cons
end ErdosWoods.Comparison.Orders.Symmetric
