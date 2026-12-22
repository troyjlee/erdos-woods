import OrdersClearRows

/-! # Clearing a triangular lift, with its determinant identities -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {R : Type*} [CommRing R] {β γ : Type} [Fintype γ] [LinearOrder β]
variable {N : β → ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] {r α σ : Type}

variable [Fintype β] {X : γ → Column N → K} {Y : γ → Column N → 𝓞 K}
variable {m d : 𝓞 K} {q : γ → ℕ} {o : Column N → ℕ}
variable {A : β → Pairing (𝓞 K)}
namespace Lift
variable (H : Lift X q o (fun a => (A a).map (algebraMap (𝓞 K) K)) 1)


/-- The integral lift and its change determinants at every positive level. -/
structure Integral (m d : 𝓞 K) (Y : γ → Column N → 𝓞 K) where
  data : Lift Y q o A (m*d)
  row : Clears (m*d) H.U data.U
  det : ∀ j (hj : 0 < j),
    algebraMap (𝓞 K) K (data.layer j hj).C.det =
      algebraMap (𝓞 K) K d ^ Fintype.card (Active q j) * (H.layer j hj).C.det

variable {H}

/-- It suffices to clear a finite family of level matrices. There are
no entries at a level higher than all the packet orders. -/
def makeIntegral (hm : m ≠ 0) (hd : d ≠ 0) (hy : Clears m X Y)
    {V : Column N → Column N → 𝓞 K} (hv : Clears (m*d) H.U V)
    (D : ∀ j : ℕ, Matrix (Active q j) (Active q j) (𝓞 K))
    (hD : ∀ j (hj : 0 < j), Clears d (H.layer j hj).C (D j)) :
    H.Integral m d Y where
  data :=
    { nonzero := mul_ne_zero hm hd
      U := V
      layer := fun j hj => (H.layer j hj).clear hd hy hv (D j) (hD j hj)
      later := by
        intro a ha k hk
        apply RingOfIntegers.coe_injective
        rw [hv,H.later a ha k hk,mul_zero,map_zero]
      leading := by
        intro a i hi k
        apply RingOfIntegers.coe_injective
        rw [hv,H.leading a i hi k,one_mul,map_mul (algebraMap (𝓞 K) K),
          ← rho_map]
        rfl }
  row := hv
  det := fun j hj => (H.layer j hj).clear_det hd hy hv (D j) (hD j hj)

variable (H)

abbrev Entry (q : γ → ℕ) (j : ℕ) := Active q j × Active q j

abbrev Index (N : β → ℕ) (q : γ → ℕ) :=
  (Column N × Column N) ⊕ ((j : Fin (Finset.univ.sup q)) × Entry q (j.val+1))

def values : Index N q → K
  | .inl a => H.U a.1 a.2
  | .inr ⟨j,i,k⟩ => (H.layer (j.val+1) (by omega)).C i k

omit [NumberField K] in
theorem integral_of_values (hm : m ≠ 0) (hd : d ≠ 0) (hy : Clears m X Y)
    (hv : ∀ a, ∃ z : 𝓞 K,
      algebraMap (𝓞 K) K z = algebraMap (𝓞 K) K d * H.values a) :
    Nonempty (H.Integral m d Y) := by
  choose z hz using hv
  let D : ∀ j : ℕ, Matrix (Active q j) (Active q j) (𝓞 K)
    | 0 => 0
    | j+1 => Matrix.of fun i k => z (.inr ⟨⟨j, show j+1 ≤ Finset.univ.sup q from
        i.property.trans (Finset.le_sup (f:=q) (Finset.mem_univ i.val))⟩,i,k⟩)
  refine ⟨makeIntegral (H:=H) hm hd hy
    (V:=fun i k => m * z (.inl (i,k))) ?_ D ?_⟩
  · intro i k
    rw [map_mul,hz,map_mul,mul_assoc]
    rfl
  · intro j hj i k
    cases j with
    | zero => omega
    | succ j =>
      have he : j+1 ≤ Finset.univ.sup q :=
        i.property.trans (Finset.le_sup (f:=q) (Finset.mem_univ i.val))
      exact hz (.inr ⟨⟨j,he⟩,i,k⟩)

theorem integral_family {ι : Type} [Finite ι]
    {q : ι → γ → ℕ} {o : ι → Column N → ℕ} {A : ι → β → Pairing (𝓞 K)}
    (G : ∀ i, Lift X (q i) (o i) (fun a => (A i a).map (algebraMap (𝓞 K) K)) 1)
    (hm : m ≠ 0) (hy : Clears m X Y) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ i, Nonempty ((G i).Integral m d Y) := by
  obtain ⟨d,hd,hz⟩ := common_scalar (fun i : (i : ι) × Index N (q i) =>
    (G i.1).values i.2)
  exact ⟨d,hd,fun i => (G i).integral_of_values hm hd hy (fun j => hz ⟨i,j⟩)⟩

#print axioms integral_family

#print axioms integral_of_values
end Lift
end ErdosWoods.Comparison.Orders.Filtration
