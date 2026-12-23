import Three.Bridge.FibreWeight

/-! # Restricting the determinant to the high coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893
open private w509001 w743196 from P.M71548

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def low : Set Var := {v | v.1.2 = 0}
abbrev Top := {v // v ∉ low}
def top : Top := ⟨vertical,Nat.one_ne_zero⟩

theorem top_val (v : Top) : v.val = vertical := by
  have h : v.val.val.2 < 2 := v.val.2
  have j : v.val.val.2 ≠ 0 := v.2
  exact Subtype.ext (Prod.ext (Subsingleton.elim ..) (show v.val.val.2 = 1 by omega))

instance : Unique Top where
  default := top
  uniq i := Subtype.ext (top_val i)

def inc : Top ↪ Var := Function.Embedding.subtype (· ∉ low)

theorem out (v : Top) : inc v = vertical := top_val v

theorem closed : v696127 low := by
  intro v hv u _ hu
  change v.1.2 = 0 at hv
  exact Nat.eq_zero_of_le_zero (hu.trans hv.le)

theorem side_weight (p d : ℕ) (v : Top) : (fibreWeight p d ∘ inc) v = (d+1)*p := by
  rw [Function.comp_apply,out,fibreWeight]
  simp only [↓reduceIte,show vertical.val.2 = 1 from rfl,pow_one]
  ring

theorem side_sum (p d : ℕ) (β : Top →₀ ℕ) :
    weight (fibreWeight p d ∘ inc) β = β top * ((d+1)*p) := by
  have h : single top (β top) = β := by
    apply Finsupp.ext; intro j
    rw [show j = top from Subsingleton.elim _ _,single_eq_same]
  rw [←h,weight_single,smul_eq_mul,side_weight,single_eq_same]

theorem base_sum (p : ℕ) (β : Top →₀ ℕ) :
    weight ((fun v : Var => p^v.val.2) ∘ inc) β = β top * p := by
  have w : fibreWeight p 0 = fun v : Var => p^v.1.2 := by
    funext v
    simp [fibreWeight]
  simpa only [w,Nat.zero_add,one_mul] using side_sum p 0 β

theorem is_form (p d : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    ∃ τ : v129527 K Plane →ₐ[K] MvPolynomial Top (v129527 K Plane),
      w473735 (fibreWeight p d) inc τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q := by
  obtain ⟨τ,h,z⟩ := w417270 p K 1 2 low closed
  refine ⟨τ,⟨h.base,?_,?_⟩,z⟩
  · intro v β hβ
    have e : weight ((fun v : Var => p^v.val.2) ∘ inc) β < p^(inc v).val.2 :=
      h.lead v β hβ
    rw [base_sum,out,show vertical.val.2 = 1 from rfl,pow_one] at e
    have eq : β top = 0 := by
      by_contra n
      exact e.not_ge (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero n))
    change weight (fibreWeight p d ∘ inc) β < (fibreWeight p d ∘ inc) v
    rw [side_sum,eq,zero_mul,side_weight]
    exact Nat.mul_pos (by omega) (Fact.out : p.Prime).pos
  · intro Q y hQ β a ha
    rw [z] at ha
    rw [← w509001]
    exact fibre_D d hQ ha

theorem side_count (p d δ : ℕ) [Fact p.Prime] :
    {β : Top →₀ ℕ | weight (fibreWeight p d ∘ inc) β ≤ δ * ((d+1)*p)}.ncard = δ+1 := by
  classical
  let f : Fin (δ+1) → (Top →₀ ℕ) := fun i => single top i.val
  have eq : {β : Top →₀ ℕ | weight (fibreWeight p d ∘ inc) β ≤ δ * ((d+1)*p)} = Set.range f := by
    ext β
    rw [Set.mem_ofPred,side_sum,mul_le_mul_iff_left₀
      (Nat.mul_pos (by omega : 0 < d+1) (Fact.out : p.Prime).pos)]
    refine ⟨fun h => ⟨⟨β top,by omega⟩,?_⟩,?_⟩
    · apply Finsupp.ext; intro j
      rw [show j = top from Subsingleton.elim _ _]
      simp [f]
    rintro ⟨i,rfl⟩
    simpa [f] using Nat.le_of_lt_succ i.isLt
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simpa [f] using congrArg (fun b : Top →₀ ℕ => b top) h
  rw [eq,Set.ncard_range_of_injective hf,Nat.card_fin]

theorem low_le (d : ℕ) (a : v174850 Plane) :
    p * v957260 p 1 a ≤ (weight (fibreWeight p d) a : ℝ) := by
  have hw := w743196 (m:=1) (p:=p) a
  rw [pow_one] at hw
  rw [←hw,fibreWeight_apply]
  have same : weight (fun v : Var => p^v.val.2) a = w731930 p a 0 := by
    have eq (v : Var) : v.1.1 = 0 := Subsingleton.elim _ _
    simp [w731930,eq]
  exact_mod_cast (same.le.trans (Nat.le_add_right _ _))

end ErdosWoods.Three.Bridge.Side
