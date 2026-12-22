import OrdersClockCost

/-!
# Ordered placement of a finite list of band translates
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}


namespace Clock
open Filter

variable {Y : Type} [Fintype Y] {g H : ℝ}


theorem ordered (g : ℝ) (P : Y → ℝ → Prop) (rank : Y → ℕ)
    (h : ∀ i, ∀ u, ∃ t ≥ u, P i t) :
    ∃ t : Y → ℝ, (∀ i, 0 ≤ t i ∧ P i (t i)) ∧
      ∀ i j, rank i < rank j → t i + g ≤ t j := by
  have hh (n : ℕ) : ∃ t : Y → ℝ, (∀ i, 0 ≤ t i ∧ P i (t i)) ∧
      ∀ i j, rank j < n → rank i < rank j → t i + g ≤ t j := by
    induction n with
    | zero =>
      choose t ht using fun i => h i 0
      exact ⟨t,ht,fun _ _ hj => by omega⟩
    | succ n ih =>
      obtain ⟨t,ht,hlt⟩ := ih
      obtain ⟨B,hB⟩ := Finite.exists_le (fun i => t i + g)
      choose v hv hP using fun i => h i (max B 0)
      let u (i) := if rank i = n then v i else t i
      refine ⟨u,fun i => ?_,fun i j hj hi => ?_⟩
      · unfold u
        split
        · exact ⟨le_trans (le_max_right ..) (hv i),hP i⟩
        exact ht i
      unfold u
      rw [ite_eq_right (show rank i ≠ n by omega)]
      split
      · exact (hB i).trans ((le_max_left ..).trans (hv j))
      · exact hlt i j (by omega) hi
  obtain ⟨n,hn⟩ := Finite.exists_le rank
  obtain ⟨t,h₀,h₁⟩ := hh (n+1)
  exact ⟨t,h₀,fun i j => h₁ i j (Nat.lt_succ_of_le (hn j))⟩

private def index (i : Y) := ((Fintype.equivFin Y i).val : ℝ)

private theorem same {x y : ℝ} {i j : Y} (hx : index i * H < x)
    (hx' : x < (index i+1)*H) (hy : index j * H < y) (hy' : y < (index j+1)*H)
    (hH : 0 < H) (h : H*Fintype.card Y ≤ L)
    (m : ℤ) (he : x-y = m*L) : i = j ∧ x = y := by
  have hn (a : Y) : index a+1 ≤ Fintype.card Y := by
    unfold index; exact_mod_cast (Fintype.equivFin Y a).isLt
  have hm (a : Y) := mul_le_mul_of_nonneg_right (hn a) hH.le
  rw [mul_comm H] at h
  have hix : 0 ≤ index i*H := mul_nonneg (Nat.cast_nonneg _) hH.le
  have hjy : 0 ≤ index j*H := mul_nonneg (Nat.cast_nonneg _) hH.le
  have hp : 0 ≤ L := by linarith only [hx,hx',hix,hm i,h]
  have ha : x = y := by
    rcases lt_trichotomy m 0 with hl|rfl|hr
    · have hm' : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      linarith only [he,hx,hix,hy',hm j,h,mul_le_mul_of_nonneg_right hm' hp]
    · simpa using sub_eq_zero.mp (he.trans (by simp))
    · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith only [he,hy,hjy,hx',hm i,h,mul_le_mul_of_nonneg_right hm' hp]
  refine ⟨(Fintype.equivFin Y).injective (Fin.ext ?_),ha⟩
  have hh (a b : Y) (hl : index a*H < x) (hu : x < (index b+1)*H) :
      (Fintype.equivFin Y a).val ≤ (Fintype.equivFin Y b).val := by
    by_contra! h'
    have h'' : index b+1 ≤ index a := by unfold index;exact_mod_cast h'
    exact (hl.trans hu).not_ge (mul_le_mul_of_nonneg_right h'' hH.le)
  subst y
  exact le_antisymm (hh _ _ hx hy') (hh _ _ hy hx')

structure Locations (C : Clock K D k ε) (rank : Y → ℕ)
    (target : Y → Fin (k+1) → ℝ) (H g : ℝ) where
  time : Y → ℝ
  pos (i) : 0 ≤ time i
  gap (i j) : rank i < rank j → time i + g ≤ time j
  phase (i) (a) : Align (C.level a) ε (time i) (target i a)
  unique (i j) (x y : ℝ) (m : ℤ) :
    x ∈ Set.Icc 0 H → y ∈ Set.Icc 0 H →
    (time i+x) - (time j+y) = m*C.peak → i = j ∧ x = y

theorem place (C : Clock K D k ε) (rank : Y → ℕ) (u : Y → Fin (k+1) → ℝ)
    (hH : 0 ≤ H) (he : ε ≤ 1) (h : (H+2)*Fintype.card Y ≤ C.peak)
    (g : ℝ) : Nonempty (C.Locations rank u H g) := by
  let a (i : Y) : Option (Fin (k+1)) → ℝ
    | none => index i*(H+2)+1
    | some j => u i j
  have h' := ordered g (fun i t => ∀ j, ∃ m : ℤ,
    |t - a i j - m*Phase.period (C.site j)| < ε) rank (fun i => C.moves (a i))
  obtain ⟨t,ht,hs⟩ := h'
  choose k₀ hk using fun i => (ht i).2
  let r (i : Y) (z : ℝ) := t i + z - k₀ i none*C.peak
  have box (i : Y) (z : ℝ) (hz : z ∈ Set.Icc 0 H) :
      index i*(H+2) < r i z ∧ r i z < (index i+1)*(H+2) := by
    have h' := abs_lt.mp (lt_of_lt_of_le (hk i none) he)
    change -1 < t i - (index i*(H+2)+1) - k₀ i none*C.peak ∧
      t i - (index i*(H+2)+1) - k₀ i none*C.peak < 1 at h'
    unfold r
    constructor <;> linarith only [h',hz.1,hz.2]
  refine ⟨⟨t,fun i => (ht i).1,hs,
    fun i j => ⟨k₀ i (some j),(hk i (some j)).le⟩,?_⟩⟩
  intro i j x y m hx hy e
  have eq : r i x - r j y = ((m-k₀ i none+k₀ j none:ℤ):ℝ)*C.peak := by
    unfold r;push_cast;linarith only [e]
  obtain ⟨rfl,hr⟩ := same (box i x hx).1 (box i x hx).2 (box j y hy).1 (box j y hy).2
    (by linarith) h _ eq
  exact ⟨rfl,by unfold r at hr;linarith only [hr]⟩

#print axioms place
end Clock
end ErdosWoods.Comparison.Orders.Tree.Tiling
