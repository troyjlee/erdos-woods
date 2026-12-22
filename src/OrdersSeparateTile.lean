import OrdersSheets

/-!
# Paying for taps from a separate period at each conjugate

This extends the decoupling argument of Beal.NeutralSubstitution.Tile.
The common cost is the logarithm of the whole residue alphabet. In particular
there is no additional factor for the number of distinct coverings.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]
variable {ι : Type} [Fintype ι] {I : Sector}
variable {D : Gal(K/ℚ) → ι → Band} {e : ℕ}
open NeutralSubstitution
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

def BatchWindows (L : ScaledModel v κ) (D : Gal(K/ℚ) → ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ σ i,
    L.RealizesProfile W c ((D σ i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [IsGalois ℚ K] in
private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f)
    (hw : BatchWindows c L D t f T) {n : ℕ} [NeZero n] :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((sheet c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  have sum_typed : (A.prod (Env.atom c.J (ModO K n))).Typed c.I
      (fun x => f x.1 + play x.2) := by
    intro x y h
    simp only [hf h.1,h.2 c.le]
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup,World.sees_left,World.sees_tapMod sum_typed,World.sees_right]
    rintro ⟨⟨ha,ht⟩,-,hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha,(sheet_view hy).mpr fun σ i => ?_⟩
    have h₁ := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D σ i)
    have h₂ := (h₁.sub (hw W _ ht σ i)).congr
      (y:=fun j ω => σ • play (x j ω).2) (.of_forall fun j => funext fun ω => by simp)
    have h₃ := (World.assigns_atom.mp hy).1.map fun _ y => σ • play y
    refine ⟨h₃,h₂.floor,?_⟩
    rw [ScaledModel.view_full,← L.view_res (c:=c)]
    exact (World.has_res c.le).mpr ⟨h₃.map _,h₂.has⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup,World.sees_sup,World.sees_left,
      World.sees_tapMod sum_typed,World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le),World.sees_left,Test.read_add,
      World.sees_sup,Test.read_tap,Tap.sees_read]
    rintro ⟨⟨⟨ha,ht⟩,-,hs⟩,-,-,hy⟩
    exact ⟨ha,ht,(World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

theorem residue_increment [Profiles] (P : System K) (hf : A.Typed c.I f) (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {e : ℕ}, 0 < e → frob v ^ e = 1 →
      ∀ {ι : Type} [Fintype ι] {D : Gal(K/ℚ) → ι → Band},
      (∀ σ, Cycle v.resPrime e (D σ)) →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, BatchWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c,f,hf,0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N,fun {v} hu hv {e} he hfrob {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (sheet c.J t D v.resPrime.val) := sheet_cost P ht hu he hfrob hc
  suffices P.C.cost (T + Test.tap ⟨c,f,hf,0⟩ t) + P.C.cost (sheet c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u:=L.U),map_add,map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq,Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

#print axioms residue_increment
end ErdosWoods.Comparison.Orders.Discount
