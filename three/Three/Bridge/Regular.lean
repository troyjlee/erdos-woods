import Three.Bridge.Adjust

/-! # Nonzero samples modulo the auxiliary prime -/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre

variable {p M : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

def red (K : Type) [Field K] [CharP K p] : ZMod (p^2) →+* K :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) K

theorem red_unit {x : ZMod (p^2)} (h : red K x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have h' : ¬ p ∣ x.val := by
    intro bad
    apply h
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (CharP.cast_eq_zero_iff K p _).mpr bad
  exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h').symm.pow_right 2)

omit [Fact p.Prime] in
private theorem regular (x : Fin (M+2) → K) (hx : Function.Injective x) :
    ∃ a : Fin (M+1) → Fin (M+2), Function.Injective a ∧ ∀ j, x (a j) ≠ 0 := by
  by_cases h : ∃ j, x j = 0
  · obtain ⟨i,hi⟩ := h
    exact ⟨i.succAbove,Fin.succAbove_right_injective,
      fun j hj => i.succAbove_ne j (hx (hj.trans hi.symm))⟩
  exact ⟨Fin.castSucc,Fin.castSucc_injective _,fun j hj => h ⟨_,hj⟩⟩

theorem samples (K : Type) [Field K] [CharP K p] (hp : M+1 < p) (w : Fin 3 → ℕ)
    {u : Fin 6 → ZMod (p^2)} (hs : IsUnit (S₀ u)) :
    ∃ v : Fin (M+1) → Fin 6 → ZMod (p^2),
      (∀ j, Fixed w u (v j)) ∧ (∀ j, ∃ n : ℕ, n ≤ M+1 ∧ v j 3 = n) ∧
      (∀ j, red K (base (v j) 2) ≠ 0) ∧
      Function.Injective (fun j => red K (base (v j) 2)) := by
  let y : Fin (M+2) → ZMod (p^2) := fun j => 1 + S₀ u ^ 6 * (j.val : ZMod (p^2))
  have inj : Function.Injective (fun j => red K (y j)) := by
    intro i j h
    simp only [y,map_add,map_mul,map_natCast,add_right_inj] at h
    have e := ((hs.pow 6).map (red K)).mul_left_cancel h
    exact Fin.ext (((CharP.natCast_eq_natCast K p).mp e).eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨a,ha,hx⟩ := regular _ inj
  choose v hv using fun j => adjust w hs (a j).val (red_unit (hx j))
  have e (j) : base (v j) 2 = y (a j) := by
    change 1 + S₀ (v j) ^ 6 * v j 3 = _
    rw [(hv j).2.s,(hv j).1]
  refine ⟨v,fun j => (hv j).2,fun j => ⟨(a j).val,by have := (a j).isLt;omega,(hv j).1⟩,
    fun j => by rw [e]; exact hx j,?_⟩
  intro i j h
  simp only [e] at h
  exact ha (inj h)

end ErdosWoods.Three.Bridge.Fibre
