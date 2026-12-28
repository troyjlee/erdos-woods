import Three.Bridge.Tight

/-!
# Accumulation of the row orders

If the initial vanishing order is c+2δ, then order j in the vertical
variable leaves 2δ−j available. Summing over j<2δ gives 2δ²+δ.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open w439130.w846084 w357961.w560388.w846893
open private w630711 w732395 from P.M17311

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
  {Q R : v129527 K (w158898 r n)} {c : ℝ} {δ : ℕ}
  {q : Ideal (v129527 K (w158898 r n))}

private theorem accumulate (van : w652669 p (c+δ) Q ≤ q) (d : ℕ) (hd : 0 < d)
    (mem : R ∈ ∏ j ∈ Finset.range d, w652669 p (c+j) Q) :
    w379328 p q ((δ:ℝ)*d - d*(d-1:ℝ)/2) R := by
  have step (j : ℕ) (A : v129527 K (w158898 r n)) (ha : A ∈ w652669 p (c+j) Q) :
      w379328 p q ((δ:ℝ)-j) A := fun I hI =>
    van (w846084.w531450 (by linarith) Q (w846084.w850731 ha I))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction d generalizing R with
  | zero =>
    simpa using step 0 R (by simpa using mem)
  | succ d ih =>
    rw [Finset.prod_range_succ] at mem
    refine Submodule.mul_induction_on mem (fun A ha B hb => ?_) (fun _ _ => w630711)
    convert w732395 (ih (Nat.succ_pos _) ha) (step (d+1) B hb) using 2
    push_cast
    ring

theorem accumulated (hd : 0 < δ) (van : w652669 p (c+δ+δ) Q ≤ q)
    (mem : R ∈ ∏ j ∈ Finset.range (2*δ), w652669 p (c+j) Q) :
    w379328 p q (2*(δ:ℝ)^2) R := by
  have v : w652669 p (c+((2*δ:ℕ):ℝ)) Q ≤ q := by
    rw [show c+((2*δ:ℕ):ℝ) = c+δ+δ by push_cast;ring]
    exact van
  intro I hI
  apply accumulate v (2*δ) (by omega) mem I
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) δ]

end ErdosWoods.Three.Bridge.Side
