import OrdersRig

/-!
# Reading initial digits at a prescribed leaf
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}

theorem Shaper.cancel (S : Shaper v D b d) (hD : 0 < D) (n : ℕ) (x : Fin b → 𝓞 K)
    (h : ∀ i, (D : 𝓞 K)^n ∣ (S.M *ᵥ x) i) :
    ∀ i, (D : 𝓞 K)^n ∣ x i := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hc : ∀ i, (D : 𝓞 K) ∣ x i := by
      intro i
      have hs := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) (S.sub_dvd x i)
      exact (dvd_sub_right ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans (h i))).mp hs
    choose y hy using hc
    have he : x = (D : 𝓞 K) • y := funext hy
    subst x
    have hz : (D : 𝓞 K) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,pow_succ',mul_dvd_mul_iff_left hz] at h ⊢
    exact ih y h

namespace Rig
variable (R : Rig L v) (W : Widths) (m : ℕ) (j : s.Leaf)

def rate (m : ℕ) (j : s.Leaf) := 2^(m-s.depth j)
theorem rate_pos (m : ℕ) (j : s.Leaf) : 0 < rate m j := by unfold rate; positivity

def count (m : ℕ) (j : s.Leaf) := rate m j * W.d

def period (m : ℕ) (j : s.Leaf) := rate m j * W.a

abbrev Word (W : Widths) (m : ℕ) (j : s.Leaf) :=
  ∀ i, (R.deck W m).digits i j

def read (x : Fin W.b → 𝓞 K) : R.Word W m j :=
  fun i => (R.deck W m).seed i j (∑ k, R.coeff W m i k (x k))

theorem low {x y : Fin W.b → 𝓞 K} (e : R.read W m j x = R.read W m j y) (k : Fin W.b) :
    (D : 𝓞 K)^(period W m j) ∣ x k - y k := by
  rw [dvd_pow]
  intro i
  have he : s.keys (W.span L (some i)) m j = W.b * (period W m j * L.m i) + 0 := by
    rw [Tree.Shape.keys_eq,Batch.size_eq,Widths.span,period,rate]
    ring
  have hu := s.keys_le (W.span L (some i)) m j
  rw [he] at hu
  have h := (R.val (some i)).readback W.hb (W.bound L m (some i)) hu x y
    (fun a ha => congrFun (congrFun e (some i)) ⟨a,he.symm ▸ ha⟩) k
  simpa [Low.prime,site] using h

theorem high {x y : Fin W.b → 𝓞 K} (e : R.read W m j x = R.read W m j y)
    (k : Fin W.b) (hk : k.val < count W m j) :
    Res.red v (x k) = Res.red v (y k) := by
  have he : s.keys (W.span L none) m j = W.b*0+count W m j := by
    rw [Tree.Shape.keys_eq,Batch.size_eq,Widths.span,count,rate]
    ring
  have hu := s.keys_le (W.span L none) m j
  rw [he] at hu
  have h := (R.val none).readback W.hb (W.bound L m none) hu x y
    (fun a ha => congrFun (congrFun e none) ⟨a,he.symm ▸ ha⟩) k
  rw [←sub_eq_zero,←map_sub,Res.red_eq_zero]
  simpa [site,hk] using h

/-- Recovery of the full lower modulus at the output, before splitting
the taps into any projections for the old and new bands. -/
theorem root_low (x y : Fin W.b → 𝓞 K)
    (e : ∀ i, (∑ k, R.coeff W m i k (x k)) = ∑ k, R.coeff W m i k (y k))
    (k : Fin W.b) : (D : 𝓞 K)^(2^m * W.a) ∣ x k - y k := by
  exact R.low W m (s:=.leaf) () (funext fun i => congrArg
    ((R.deck W m).seed i (s:=.leaf) ()) (e i)) k

#print axioms low
#print axioms high
end Rig
end ErdosWoods.Comparison.Orders.Tree.Residue
