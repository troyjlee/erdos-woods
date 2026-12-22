import SelectedCascadeDated
/-! A common dilation factor for each block on each sheet. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) {n : ℕ}

variable (i : J × Page B E n)


def factorAt := (mount B Q hk).factor g i.2
def scaleAt := (factorAt B Q hk g i).val⁻¹ * κ
def tariff := (factorAt B Q hk g i).val * ((B i.1).I.mass / κ)

theorem scaleAt_pos : 0 < scaleAt B Q hk g i :=
  mul_pos (inv_pos.mpr (factorAt B Q hk g i).property) hk

theorem tariff_pos : 0 < tariff B Q hk g i :=
  mul_pos (factorAt B Q hk g i).property (div_pos (B i.1).I.mass_pos hk)

theorem band_image (x : Room B E n i) :
    (atlas B Q hk g n).support i x =
      ((B i.1).band x).scale _ (scaleAt_pos B Q hk g i) := by
  let p : Σ i, Room B E n i := ⟨i,x⟩
  change (gridAt B Q hk g n).band (route p).1 (route p).2 = _
  rw [gridAt,Average.sheet_band,route_page]
  change ((((B i.1).band x).scale κ hk).scale _ (inv_pos.mpr
    (factorAt B Q hk g i).property)) = _
  ext <;> simp [scaleAt,mul_assoc]

def program (σ : K →+* ℂ) : (atlas B Q hk g n).Data := fun i =>
  ((B i.1).gauge σ).thicken (tariff_pos B Q hk g i) (scaleAt_pos B Q hk g i)
    _ (band_image B Q hk g i)

omit [NumberField K] in
theorem massAt_eq {Y Z W : Type} {L : Env Y} {l : ℕ}
    (P : Mux K L Z W l) (d : W) (j : Fin (l+1)) :
    massAt P d j = (P.win d).cut.I.mass / (bandAt (P.base d) j.val).lo := by
  rw [massAt,Mux.weight,bandAt_lo]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]

theorem mass_scale (t : ℝ) :
    (B i.1).I.mass / (scaleAt B Q hk g i * t) = tariff B Q hk g i * t⁻¹ := by
  simp only [scaleAt,tariff,div_eq_mul_inv,mul_inv,inv_inv]
  ring


theorem massL_eq : (atlas B Q hk g n).massL i =
    fun x => tariff B Q hk g i * ((B i.1).band x).lo⁻¹ := by
  funext x
  dsimp only [Atlas.massL]
  rw [massAt_eq]
  change (B i.1).I.mass / ((atlas B Q hk g n).support i x).lo = _
  rw [band_image]
  exact mass_scale B Q hk g i ((B i.1).band x).lo

theorem massR_eq : (atlas B Q hk g n).massR i =
    fun x => tariff B Q hk g i * ((B i.1).band x).hi⁻¹ := by
  funext x
  dsimp only [Atlas.massR]
  rw [massAt_eq,Fin.val_succ,lo_succ]
  change (B i.1).I.mass / ((atlas B Q hk g n).support i x).hi = _
  rw [band_image]
  exact mass_scale B Q hk g i ((B i.1).band x).hi

#print axioms program
end Pack
end ErdosWoods.Comparison.Orders.Cascade
