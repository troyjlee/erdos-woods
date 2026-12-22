import OrdersDigitCut

/-!
# The ramified coefficient ring

Adjoin a formal b-th root of a uniformizer. The proof works over any
truncated coefficient ring, including rings with zero divisors.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Digit
open scoped Classical
variable {D F : Type} [CommRing D] [Field F] {N b n : ℕ} (p : Digit D F N)

open Polynomial

abbrev relation (b : ℕ) : D[X] := X^b-C p.pi

abbrev Fiber (b : ℕ) := AdjoinRoot (p.relation b)
abbrev constant (b : ℕ) : D →+* p.Fiber b := AdjoinRoot.of _
abbrev T (b : ℕ) : p.Fiber b := AdjoinRoot.root _

theorem T_eq (b : ℕ) : p.T b ^ b = p.constant b p.pi := by
  apply sub_eq_zero.mp
  have h : AdjoinRoot.mk (p.relation b) (X^b-C p.pi) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact h

theorem basis_dim (hb : 0 < b) :
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C p.pi hb.ne')).dim = b := by
  have := p.distinct
  rw [AdjoinRoot.powerBasis'_dim,natDegree_X_pow_sub_C]

def basis (hb : 0 < b) : Module.Basis (Fin b) D (p.Fiber b) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C p.pi hb.ne')).basis.reindex
    (finCongr (p.basis_dim hb))

theorem basis_apply (hb : 0 < b) (i : Fin b) : p.basis hb i = p.T b ^ i.val := by
  unfold basis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem inject_power (hb : 0 < b) (i : Fin b) {x : D}
    (he : p.constant b x * p.T b ^ i.val = 0) : x = 0 := by
  have ht : x • p.basis hb i = 0 := by
    rw [p.basis_apply,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
    exact he
  have hu := congrArg (fun z => (p.basis hb).repr z i) ht
  simpa using hu

theorem nil (b : ℕ) : p.T b ^ (b*N) = 0 := by
  rw [pow_mul,p.T_eq,←map_pow,p.zero,map_zero]

theorem last (hb : 0 < b) : p.T b ^ (b*N-1) ≠ 0 := by
  have hN := p.positive
  intro he
  apply p.live
  apply p.inject_power hb ⟨b-1,by omega⟩
  rw [map_pow, ←p.T_eq, ←pow_mul, ←pow_add]
  change p.T b ^ (b*(N-1)+(b-1)) = 0
  rw [Nat.mul_sub_left_distrib,mul_one,show b*N-b+(b-1)=b*N-1 by
    have := Nat.le_mul_of_pos_right b hN
    omega]
  exact he

def residue (hb : 0 < b) : p.Fiber b →+* F :=
  AdjoinRoot.lift p.red 0 (by
    rw [relation,eval₂_sub,eval₂_X_pow,eval₂_C,zero_pow hb.ne',p.red_pi,sub_self])

@[simp] theorem residue_T (hb : 0 < b) : p.residue hb (p.T b) = 0 :=
  AdjoinRoot.lift_root _

@[simp] theorem residue_constant (hb : 0 < b) (x : D) :
    p.residue hb (p.constant b x) = p.red x :=
  AdjoinRoot.lift_of _

theorem mod_T (b : ℕ) (x : p.Fiber b) :
    ∃ y, p.T b ∣ x - p.constant b y := by
  refine AdjoinRoot.induction_on _ x fun z => ⟨z.coeff 0, ?_⟩
  simpa only [map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using
    map_dvd (AdjoinRoot.mk (p.relation b)) (X_dvd_sub_C (p:=z))

theorem residue_kernel (hb : 0 < b) (x : p.Fiber b) :
    p.residue hb x = 0 ↔ p.T b ∣ x := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := p.mod_T b x
    have hu : p.red y = 0 := by
      have hh := map_dvd (p.residue hb) hy
      simpa [hx] using hh
    have hv := map_dvd (p.constant b) ((p.kernel y).mp hu)
    rw [←p.T_eq] at hv
    exact (dvd_sub_left ((dvd_pow_self _ hb.ne').trans hv)).mp hy
  · intro hx
    simpa using map_dvd (p.residue hb) hx

def ramify (hb : 0 < b) : Digit (p.Fiber b) F (b*N) where
  pi := p.T b
  red := p.residue hb
  lift := p.constant b ∘ p.lift
  lift_zero := by simp [p.lift_zero]
  section_eq := by intro x; simp [p.section_eq]
  kernel := p.residue_kernel hb
  zero := p.nil b
  live := p.last hb

#print axioms ramify
end ErdosWoods.Comparison.Orders.Tree.Digit
