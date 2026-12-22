import OrdersOperands
import OrdersReturn

/-!
# Prefix inclusions on modules over the ring of integers

Multiplication by a positive q embeds O/N in O/(qN). Combining it
with reduction recovers multiplication by q on any lower quotient.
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

section
omit [NumberField K]
variable [CharZero K]

omit [CharZero K] in
def inflate (q N : ℕ) : ModO K N →+ ModO K (q*N) :=
  (modO N).toAddMonoidHom.liftOfSurjective modO_surjective
    ⟨(modO (q*N)).toAddMonoidHom.comp (AddMonoidHom.mulLeft (q : 𝓞 K)),by
      intro x hx
      obtain ⟨y,rfl⟩ := modO_eq_zero.mp hx
      change modO (q*N) ((q : 𝓞 K) * ((N : 𝓞 K) * y)) = 0
      rw [modO_eq_zero,Nat.cast_mul,← mul_assoc]
      exact dvd_mul_right ..⟩

omit [CharZero K] in
@[simp] theorem inflate_modO (q N : ℕ) (x : 𝓞 K) :
    inflate q N (modO N x) = modO (q*N) ((q : 𝓞 K) * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem inflate_inj (hq : 0 < q) (N : ℕ) : Function.Injective (inflate (K:=K) q N) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [inflate_modO,modO_eq_zero,Nat.cast_mul] at hx
  obtain ⟨z,hz⟩ := hx
  rw [mul_assoc] at hz
  exact modO_eq_zero.mpr ⟨z,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') hz⟩

omit [CharZero K] in
theorem inflate_scale (q N : ℕ) (c : 𝓞 K) (x : ModO K N) :
    inflate q N (modO N c * x) = modO (q*N) c * inflate q N x := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [←map_mul,inflate_modO,inflate_modO,←map_mul,mul_left_comm]

def stretch (q N : ℕ) (_ : ι) : (r → ModO K N) →+ (r → ModO K (q*N)) :=
  AddMonoidHom.pi fun k => (inflate q N).comp (Pi.evalAddMonoidHom _ k)

def extend (q N : ℕ) (i : ι) : Operands K γ r N →+ Operands K γ r (q*N) :=
  (stretch q N i).prodMap (stretch q N i)

theorem stretch_inj (hq : 0 < q) (N : ℕ) (i : ι) :
    Function.Injective (stretch (K:=K) (r:=r) q N i) :=
  fun _ _ h => funext fun j => inflate_inj hq N (congrFun h j)

theorem extend_inj (hq : 0 < q) (N : ℕ) :
    ∀ᶠ (i : ι) in u, Function.Injective (extend (K:=K) (γ:=γ) (r:=r) q N i) :=
  Eventually.of_forall fun i _ _ h => Prod.ext (stretch_inj hq N i (congrArg Prod.fst h))
    (stretch_inj hq N i (congrArg Prod.snd h))

omit [CharZero K] in
theorem stretch_form [Fintype r] (q N : ℕ) (i : ι) (c : r → 𝓞 K) (x : r → ModO K N) :
    form (q*N) c (stretch q N i x) = inflate q N (form N c x) := by
  change (∑ k, modO _ (c k) * inflate q N (x k)) = inflate q N (∑ k, modO _ (c k) * x k)
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => (inflate_scale ..).symm

omit [CharZero K] in
theorem stretch_lower (q : ℕ) (h : M ∣ N) (i : ι) (x : r → ModO K N) :
    FlagOverlap.lower (h.trans (dvd_mul_left N q)) i (stretch q N i x) =
      times r M (q : 𝓞 K) i (FlagOverlap.lower h i x) := by
  ext k
  change down (h.trans (dvd_mul_left N q)) i (inflate q N (x k)) = modO M (q : 𝓞 K) * down h i (x k)
  obtain ⟨z,hz⟩ := modO_surjective (x k)
  rw [←hz,inflate_modO,down_modO,down_modO,map_mul]

omit [CharZero K] in
theorem extend_lower (q : ℕ) (h : M ∣ N) (i : ι) (x : Operands K γ r N) :
    shrink (Nat.mul_dvd_mul_left q h) i (extend q N i x) =
      extend q M i (shrink h i x) := by
  have aux (x : ModO K N) : down (Nat.mul_dvd_mul_left q h) i (inflate q N x) =
      inflate q M (down h i x) := by
    obtain ⟨z,rfl⟩ := modO_surjective x
    rw [inflate_modO,down_modO,down_modO,inflate_modO]
  exact Prod.ext (funext fun _ => aux _) (funext fun _ => aux _)

end
#print axioms extend_inj
#print axioms stretch_form
#print axioms extend_lower
end ErdosWoods.Comparison.Orders.Jet
