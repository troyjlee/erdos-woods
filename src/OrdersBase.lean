import OrdersInclusion

/-!
# Exact price of a prefix

The kernel of pullback by multiplication by q is a reading of the
residue tuple modulo q. This identification on both components uses
the cardinality of O/n and the exact length of a constant tap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
variable {n : ℕ}
open Filter
variable {M N q : ℕ} {r ι : Type} {u : Ultrafilter ι}
variable {L : Series u} {I : Sector}
variable [Fintype γ] [Fintype r] [NeZero q] [NeZero N]

omit [NumberField K] [Fintype γ] [Fintype r] in
theorem shrink_extend_zero (q N : ℕ) (i : ι) (x : Operands K γ r N) :
    shrink (dvd_mul_right q N) i (extend q N i x) = 0 := by
  have aux (x : ModO K N) : down (dvd_mul_right q N) i (inflate q N x) = 0 := by
    obtain ⟨x,rfl⟩ := modO_surjective x
    rw [inflate_modO,down_modO,modO_eq_zero]
    exact dvd_mul_right ..
  exact Prod.ext (funext fun _ => aux _) (funext fun _ => aux _)

def hear (I : Sector) (K : Type) [Field K] [NumberField K] (γ r : Type) [Fintype γ] [Fintype r]
    {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N) (H : ℝ) :
    BProbe L I (fun _ => Operands K γ r N) :=
  (BProbe.tap H).pull (shrink h)

theorem hear_price [NeZero M] (h : M ∣ N) {H : ℝ} (hh : 0 ≤ H) :
    (hear (L:=L) I K γ r h H).cap = H * Real.log (Nat.card (Operands K γ r M)) := by
  rw [hear, cap_pull _ _ (shrink_surj h), cap_tap hh]

theorem base {H : ℝ} (hh : 0 ≤ H) :
    hear (L:=L) I K γ r (dvd_mul_right q N) H = ker (extend q N) (BProbe.tap H) := by
  apply eq_of_cap_le
  · apply le_ker.mpr
    constructor
    · exact (le_tap hh).mpr ((ceil_tap hh).pull hh _)
    · rw [hear, pull_pull]
      have he : (fun i : ι => (shrink (dvd_mul_right q N) i).comp
          (extend (K:=K) (γ:=γ) (r:=r) q N i)) = 0 :=
        funext fun i => AddMonoidHom.ext fun x => shrink_extend_zero q N i x
      rw [he,pull_zero]
  · have hq := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [cap_ker,preserve_tap hh (extend_inj hq N), cap_tap hh, cap_tap hh, hear_price _ hh]
    have card : Nat.card (Operands K γ r (q*N)) =
        Nat.card (Operands K γ r q) * Nat.card (Operands K γ r N) := by
      simp only [Operands,Nat.card_prod,Nat.card_fun,ModO.card,mul_pow]
      ring
    rw [card,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact le_of_eq (by ring)

#print axioms base
end ErdosWoods.Comparison.Orders.Jet
