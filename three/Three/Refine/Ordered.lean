import Three.Refine.Fees

/-!
# Ordered kernel charges

The coordinate maps commute. Process the higher coordinates first,
so when a depth-one coordinate is charged, all previous translations
are still supported on depth one. A separate charge for the
number of previous translations permits nonuniform bounds within
one depth. This is a weighted form of the
kernel argument in Project 11, P.M43350.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three.Refine.Box
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052

variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem ordered (rank : Labels → ℕ) (V : Finset Labels → M.Sub Unit) (f : Labels → M.tov747052.w775052)
    (c : Labels → ℝ) (byCount : ℕ → ℝ)
    (short : ∀ I β, β ∉ I → (∀ γ ∈ I, rank β ≤ rank γ) →
      w553964 (V I ⊓ Sub.w884235 (f β) ⊥) ≤ c β + byCount I.card)
    (step : ∀ I β, β ∉ I → (V I).v945542 (f β) ≤ V (insert β I)) :
    ∀ l : List Labels, l.Nodup → l.Pairwise (fun β γ => rank β ≤ rank γ) →
      w553964 (V ∅ ⊓ Sub.w884235 (l.map f).prod ⊥) ≤ (l.map c).sum + (∑ i ∈ Finset.range l.length, byCount i) ∧
      (V ∅).v945542 (l.map f).prod ≤ V l.toFinset
  | [], _, _ => by
    have bot : Sub.w884235 (1 : M.tov747052.w775052) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.w830938 _).ge.trans ((Sub.w702029 _).l_u_le _))
    simp [bot, w629957, Sub.w830938]
  | β :: l, hl, ho => by
    obtain ⟨hβ,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨h,h'⟩ := List.pairwise_cons.mp ho
    obtain ⟨ih₁, ih₂⟩ := ordered rank V f c byCount short step l hl h'
    have hb : β ∉ l.toFinset := by simpa using hβ
    have hcost := short _ β hb (fun γ hγ => h γ (List.mem_toFinset.mp hγ))
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,List.length_cons,
      Finset.sum_range_succ, add_comm _ (byCount _), add_add_add_comm]
    rw [List.toFinset_card_of_nodup hl] at hcost
    refine ⟨?_, ?_⟩
    · rw [w193360 (l.map f).prod]
      refine add_le_add ((w168669 (le_inf ?_ ?_)).trans hcost)
        ((w168669 (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.w316784 _ inf_le_left).trans ih₂
      · refine (Sub.w702029 _).le_u ?_
        rw [← Sub.w135733]
        exact (Sub.w702029 _).l_le inf_le_right
    · rw [Sub.w135733,List.toFinset_cons]
      exact (Sub.w316784 _ ih₂).trans (step _ β hb)

theorem by_priority (rank : Labels → ℕ) (V : Finset Labels → M.Sub Unit) (f : Labels → M.tov747052.w775052)
    (c : Labels → ℝ) (byCount : ℕ → ℝ) (hc : ∀ β γ, Commute (f β) (f γ))
    (short : ∀ I β, β ∉ I → (∀ γ ∈ I, rank β ≤ rank γ) →
      w553964 (V I ⊓ Sub.w884235 (f β) ⊥) ≤ c β + byCount I.card)
    (step : ∀ I β, β ∉ I → (V I).v945542 (f β) ≤ V (insert β I)) :
    w553964 (V ∅ ⊓ Sub.w884235 (Finset.univ.toList.map f).prod ⊥) ≤
      (∑ β, c β) + ∑ i ∈ Finset.range (Fintype.card Labels), byCount i := by
  let L := (Finset.univ : Finset Labels).toList
  let r : Labels → Labels → Bool := fun a b => decide (rank a ≤ rank b)
  have hr : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    simp only [r,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have ht : ∀ a b, (r a b || r b a) = true := by
    simp only [r,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have hp := List.mergeSort_perm L r
  have hn : L.Nodup := Finset.nodup_toList _
  have ho := (List.pairwise_mergeSort hr ht L).imp (fun h => of_decide_eq_true h)
  have hp' := (hp.map f).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall hc))
  have result := (ordered rank V f c byCount short step _ (hp.symm.nodup hn) ho).1
  rw [hp',(hp.map c).sum_eq,←List.sum_toFinset c hn,hp.length_eq] at result
  simpa only [L, Finset.toList_toFinset, Finset.length_toList, Finset.card_univ] using result

theorem scheduled (V : Finset Labels → M.Sub Unit) (f : Labels → M.tov747052.w775052)
    (c : Labels → ℝ) (byCount : ℕ → ℝ) (hc : ∀ β γ, Commute (f β) (f γ))
    (short : ∀ I β, β ∉ I → (∀ γ ∈ I, β.1.2 ≤ γ.1.2) →
      w553964 (V I ⊓ Sub.w884235 (f β) ⊥) ≤ c β + byCount I.card)
    (step : ∀ I β, β ∉ I → (V I).v945542 (f β) ≤ V (insert β I)) :
    w553964 (V ∅ ⊓ Sub.w884235 (Finset.univ.toList.map f).prod ⊥) ≤
      (∑ β, c β) + ∑ i ∈ Finset.range (Fintype.card Labels), byCount i := by
  exact by_priority (fun i => i.1.2) V f c byCount hc short step

theorem chain (V : Finset Labels → M.Sub Unit) (f : Labels → M.tov747052.w775052)
    (c : Labels → ℝ) (hc : ∀ β γ, Commute (f β) (f γ))
    (short : ∀ I β, β ∉ I → (∀ γ ∈ I, β.1.2 ≤ γ.1.2) →
      w553964 (V I ⊓ Sub.w884235 (f β) ⊥) ≤ c β)
    (step : ∀ I β, β ∉ I → (V I).v945542 (f β) ≤ V (insert β I)) :
    w553964 (V ∅ ⊓ Sub.w884235 (Finset.univ.toList.map f).prod ⊥) ≤ ∑ β, c β := by
  simpa using scheduled V f c (fun _ => 0) hc
    (fun I β hβ ho => by simpa using short I β hβ ho) step

end ErdosWoods.Three.Refine.Box
