import Three.Bridge.SylvesterCounts
import Three.Bridge.Side

/-! # Vanishing and weighted degree of Sylvester products -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Resultant
open w439130.w846084 w357961.w560388.w846893
open private w630711 w732395 from P.M17311

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k n : ℕ}
  {q : Ideal (v129527 K Plane)}

private lemma times {A B : v129527 K Plane} {s : ℝ} (hA : w379328 p q s A) :
    w379328 p q s (A * B) := by
  classical
  intro I hI
  rw [w079083]
  refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_right _ _ (hA _ ?_)
  have eq : v957260 p 1 x.1 + v957260 p 1 x.2 = v957260 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx,w763942]
  exact (le_add_of_nonneg_right (w073840 (fun _ => zero_le_one) x.2)).trans (eq.le.trans hI)

private theorem prod {ι : Type} (s : Finset ι) (m : ι → ℕ) (f : ι → v129527 K Plane)
    (h : ∀ i ∈ s, 0 < m i → w379328 p q (m i) (f i))
    (pos : 0 < ∑ i ∈ s, m i) :
    w379328 p q ((∑ i ∈ s, m i : ℕ):ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at pos
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at pos
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add]
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    by_cases he : m i = 0
    · rw [he,Nat.cast_zero,zero_add,mul_comm]
      exact times (ih (by omega))
    have step := h i (Finset.mem_insert_self i s) (by omega)
    by_cases he' : ∑ j ∈ s, m j = 0
    · rw [he',Nat.cast_zero,add_zero]
      exact times step
    exact w732395 step (ih (by omega))

private theorem weights {ι : Type} (s : Finset ι) (j : ι → ℕ) (f : ι → v129527 K Plane)
    (w : Var → ℕ) (B : ℕ)
    (h : ∀ i ∈ s, ∀ a ∈ (f i).support, Finsupp.weight w a + j i ≤ B) :
    ∀ a ∈ (∏ i ∈ s, f i).support, Finsupp.weight w a + ∑ i ∈ s, j i ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro a ha
    rw [Finset.prod_insert hi] at ha
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,map_add,Nat.succ_mul]
    have h₁ := h i (Finset.mem_insert_self i s) x hx
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) y hy
    omega

open Polynomial

variable {R : Type} [CommRing R] {f g : R[X]}

theorem entry {i j : Fin (n+n)} (h : sylvester f g n n i j ≠ 0) :
    offset j ≤ i.val ∧ (sylvester f g n n i j = f.coeff (i.val - offset j) ∨
      sylvester f g n n i j = g.coeff (i.val - offset j)) := by
  cases j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply,offset,Fin.addCases_left,Fin.addCases_right] at h ⊢ <;>
    split_ifs at h ⊢ <;> try contradiction
  all_goals
    rename_i good
    exact ⟨good.1,by simp⟩

variable {F G : Polynomial (v129527 K Plane)}

theorem degree (w : Var → ℕ) (B D : ℕ)
    (h : ∀ H ∈ ({F,G} : Set _), ∀ j, ∀ a ∈ (H.coeff j).support, Finsupp.weight w a + j*D ≤ B) :
    ∀ a ∈ (resultant F G n n).support, Finsupp.weight w a + n^2*D ≤ (n+n)*B := by
  classical
  rw [resultant, Matrix.det_apply]
  intro a ha
  obtain ⟨π,_,hπ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  rw [Units.smul_def] at hπ
  have hm := MvPolynomial.support_smul hπ
  let z := fun i => sylvester F G n n (π i) i
  have nz : ∀ i, z i ≠ 0 := by
    intro i bad
    have hx : ∏ i, z i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) bad
    change a ∈ (∏ i, z i).support at hm
    rw [hx] at hm
    simp at hm
  have j := weights Finset.univ (fun i => jump π i * D) z w B (fun i _ => by
    rcases (entry (nz i)).2 with e|e
    · rw [show z i = _ from e]; exact h _ (by left;rfl) _
    · rw [show z i = _ from e]; exact h _ (by right;rfl) _) a hm
  rwa [← Finset.sum_mul,jump_sum π (fun i => (entry (nz i)).1),Finset.card_univ,Fintype.card_fin] at j

theorem order {D : ℕ} (hn : 0 < n) (hd : 0 < D)
    (h : ∀ H ∈ ({F,G} : Set _), ∀ j, j < D → w379328 p q (↑(D-j:ℕ)) (H.coeff j)) :
    w379328 p q (payment D n) (resultant F G n n) := by
  classical
  rw [resultant,Matrix.det_apply]
  intro I hI
  rw [map_sum]
  refine Ideal.sum_mem _ fun π _ => ?_
  rw [Units.smul_def,zsmul_eq_mul,mul_comm]
  let z := fun i => sylvester F G n n (π i) i
  by_cases nz : ∀ i, z i ≠ 0
  · have est := jump_lower D π (fun i => (entry (nz i)).1)
    have hπ : w379328 p q (↑(∑ i, (D-jump π i) : ℕ)) (∏ i, z i) := by
      refine prod Finset.univ (fun i => D-jump π i) z ?_ ((payment_pos hd hn).trans_le est)
      intro i _ hi
      rcases (entry (nz i)).2 with e|e
      · rw [show z i = _ from e]
        exact h F (by left;rfl) _ (Nat.sub_pos_iff_lt.mp hi)
      · rw [show z i = _ from e]
        exact h G (by right;rfl) _ (Nat.sub_pos_iff_lt.mp hi)
    exact times hπ I (hI.trans (Nat.cast_le.mpr est))
  · push Not at nz
    obtain ⟨i,hi⟩ := nz
    have hz : ∏ i, z i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [show ∏ i, sylvester F G n n (π i) i = 0 from hz,zero_mul,map_zero]
    exact q.zero_mem

end ErdosWoods.Three.Bridge.Resultant
