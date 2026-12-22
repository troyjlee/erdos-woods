import SelectedFibre

/-!
# Homogeneity of the absolute different
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

def embeddings [IsGalois ℚ E] (ι : E →+* ℂ_[p]) : Gal(E/ℚ) ≃ (E →+* ℂ_[p]) := by
  let f := fun g : Gal(E/ℚ) => ι.comp g.toRingHom
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro g h he
    ext x
    exact ι.injective (RingHom.congr_fun he x)
  · rw [NumberField.Embeddings.card,← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem fibre_aut (g : Gal(E/ℚ)) (τ : E →+* ℂ_[p]) :
    fibre g.toRingHom (τ.comp g.toRingHom) = {τ} := by
  ext σ
  rw [mem_fibre,mem_singleton]
  constructor
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := g.surjective x
    exact RingHom.congr_fun h x
  · rintro rfl
    rfl

theorem ShiftMap.aut_coeta {g : Gal(E/ℚ)} {s t : ℕ}
    (m : ShiftMap g.toRingHom Q Q s t) (τ : E →+* ℂ_[p]) :
    ‖Q.ev (s,τ.comp g.toRingHom) (Q.coeta (s,τ.comp g.toRingHom))‖ =
      ‖Q.ev (t,τ) (Q.coeta (t,τ))‖ := by
  obtain ⟨u,hu⟩ := m.eta (τ.comp g.toRingHom)
  rw [fibre_aut,prod_singleton] at hu
  have hc : m.map (Q.coeta (s,τ.comp g.toRingHom)) * u = Q.coeta (t,τ) := by
    apply (isRegular_iff_mem_nonZeroDivisors.mpr (Q.eta_regular (t,τ))).right
    have h := congrArg m.map (Q.coeta_mul (s,τ.comp g.toRingHom))
    rw [map_mul,hu,m.xi] at h
    exact (mul_right_comm ..).trans ((mul_assoc ..).trans (h.trans (Q.coeta_mul (t,τ)).symm))
  rw [← hc,map_mul,norm_mul,norm_ev_unit,mul_one,m.ev]

theorem Homogeneous.coeta_eq [IsGalois ℚ E] (h : Homogeneous Q) (i j : Slot p E) :
    ‖Q.ev i (Q.coeta i)‖ = ‖Q.ev j (Q.coeta j)‖ := by
  rcases i with ⟨s,σ⟩
  rcases j with ⟨t,τ⟩
  obtain ⟨g,hg⟩ := (embeddings τ).surjective σ
  subst σ
  exact (h g s t).some.aut_coeta τ

theorem contact_sum (Q : Prism p E) (i : Slot p E) :
    ∑ σ, contact Q i (i.1,σ) = Q.w i (Q.coeta i) := by
  rw [← add_sum_erase univ _ (mem_univ i.2),Prod.mk.eta,contact_self,zero_add,
    Prism.coeta,Q.w_prod]
  · rfl
  · exact fun σ hσ => Q.ev_eta_ne fun he => (mem_erase.mp hσ).1 (congrArg Prod.snd he).symm

end ErdosWoods.Comparison.Orders.Descent
