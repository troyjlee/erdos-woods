import SelectedFibre

/-!
# Extension of a list of local requests

Each occurrence of a relative slot is replaced by one request for each
of its extensions. At an absolute slot above that branch the other
factors of the mapped parameter have cost equal to the difference
of the two complementary parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

omit [NumberField E] [NumberField F] in
def restrictSlot (f : F →+* E) (j : Slot p E) : Slot p F := (j.1,j.2.comp f)

def block (f : F →+* E) (i : Slot p F) : List (Slot p E) :=
  (fibre f i.2).toList.map fun σ => (i.1,σ)

def expand (f : F →+* E) (L : List (Slot p F)) : List (Slot p E) := L.flatMap (block f)

omit [NumberField F] in
@[simp] theorem mem_block {i : Slot p F} {j : Slot p E} :
    j ∈ block f i ↔ restrictSlot f j = i := by
  rcases i with ⟨s,σ⟩
  rcases j with ⟨t,τ⟩
  simp [block,restrictSlot,eq_comm (a:=s),and_comm]

omit [NumberField F] in
theorem block_nodup (f : F →+* E) (i : Slot p F) : (block f i).Nodup :=
  (nodup_toList _).map (fun _ _ h => congrArg Prod.snd h)

omit [NumberField F] in
theorem block_count (f : F →+* E) (i : Slot p F) (j : Slot p E) :
    (block f i).count j = if restrictSlot f j = i then 1 else 0 := by
  simp only [(block_nodup f i).count,mem_block]

omit [NumberField F] in
@[simp] theorem expand_cons (f : F →+* E) (i : Slot p F) (L : List (Slot p F)) :
    expand f (i::L) = block f i ++ expand f L := rfl

omit [NumberField F] in
@[simp] theorem expand_nil (f : F →+* E) : expand (p := p) f [] = [] := rfl

omit [NumberField F] in
@[simp] theorem expand_count (f : F →+* E) (L : List (Slot p F)) (j : Slot p E) :
    (expand f L).count j = L.count (restrictSlot f j) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [expand_cons,List.count_append,ih,block_count,List.count_cons]
    rw [add_comm]
    simp only [beq_iff_eq, eq_comm (a:=i)]

theorem prior_add (Q : Prism p E) (j : Slot p E) (L M : List (Slot p E)) :
    prior Q j (L++M) = prior Q j L + prior Q j M := by
  induction L <;> simp_all [add_assoc]

theorem Restriction.eta (m : Restriction f P Q) (i : Slot p F) :
    ∃ u : Q.Rˣ, m.map (P.eta i) = markers Q (block f i) * u := by
  rw [markers,block,List.map_map,prod_map_toList]
  exact (m.shift i.1).eta i.2

theorem Restriction.ev_slot (m : Restriction f P Q) (j : Slot p E) (x : P.R) :
    Q.ev j (m.map x) = P.ev (restrictSlot f j) x := m.ev ..

theorem Restriction.w (m : Restriction f P Q) (j : Slot p E) (x : P.R) :
    Q.w j (m.map x) = P.w (restrictSlot f j) x := by
  rw [Prism.w,m.ev_slot]
  rfl

/-- The parameter ratio and its exact cost, written as the contact
with the other extensions of the same slot. -/
theorem Restriction.ratio (m : Restriction f P Q) {i : Slot p F} {j : Slot p E}
    (hj : restrictSlot f j = i) :
    ∃ v : Q.R, m.map (P.eta i) = Q.eta j * v ∧ Q.ev j v ≠ 0 ∧
      Q.w j v = prior Q j (block f i) := by
  obtain ⟨u,hu⟩ := m.eta i
  rw [markers_split Q j,block_count,ite_eq_left hj,pow_one,mul_assoc] at hu
  refine ⟨_,hu,?_,w_mul_unit ..⟩
  rw [map_mul]
  exact mul_ne_zero (others_ne _ _ _) ((u.isUnit.map (Q.ev j)).ne_zero)

theorem Restriction.prior_block (m : Restriction f P Q) (j : Slot p E) (i : Slot p F) :
    prior Q j (block f i) = contact P (restrictSlot f j) i +
      if restrictSlot f j = i then Q.w j (Q.coeta j) - P.w i (P.coeta i) else 0 := by
  by_cases hj : restrictSlot f j = i
  · obtain ⟨v,hv,hn,hw⟩ := m.ratio hj
    subst i
    have hc : m.map (P.coeta (restrictSlot f j)) * v = Q.coeta j := by
      apply (isRegular_iff_mem_nonZeroDivisors.mpr (Q.eta_regular j)).right
      have h := congrArg m.map (P.coeta_mul (restrictSlot f j))
      have hξ : m.map (P.xi (restrictSlot f j).1) = Q.xi j.1 := (m.shift j.1).xi
      rw [map_mul,hv,hξ] at h
      exact (mul_right_comm ..).trans ((mul_assoc ..).trans (h.trans (Q.coeta_mul j).symm))
    rw [contact_self,zero_add,ite_eq_left rfl,← hc,Q.w_mul (by rw [m.ev_slot]; exact P.ev_coeta_self _) hn,
      m.w,hw,add_sub_cancel_left]
  · obtain ⟨u,hu⟩ := m.eta i
    rw [markers_split Q j,block_count,ite_eq_right hj,pow_zero,one_mul] at hu
    rw [ite_eq_right hj,add_zero,contact,← m.w,hu,w_mul_unit]
    rfl

theorem Restriction.prior_expand (m : Restriction f P Q) (j : Slot p E) (L : List (Slot p F)) :
    prior Q j (expand f L) = prior P (restrictSlot f j) L +
      L.count (restrictSlot f j) * prior Q j (block f (restrictSlot f j)) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [expand_cons,prior_add,ih,prior_cons]
    by_cases hi : restrictSlot f j = i
    · subst i
      rw [contact_self,List.count_cons_self,Nat.cast_succ]
      ring
    · rw [m.prior_block j i,ite_eq_right hi,List.count_cons_of_ne (Ne.symm hi)]
      ring

end ErdosWoods.Comparison.Orders.Descent
