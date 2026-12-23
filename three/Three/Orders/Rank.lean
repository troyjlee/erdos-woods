import Three.Orders.Columns

/-!
# Growth of the specialization spaces

If the unit is missing at the top degree, every nonzero specialization
space grows strictly in two more degrees. Thus its dimension at degree
h is at most b and at degree h-2 is at most b-1.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p q b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Module
variable {x : K} {M : Rows K}

namespace Rank

def r (M : Rows K) (x : K) (p h : ℕ) := finrank K (layer M x p h)

/-- Intersect with polynomials of bounded degree in Y. -/
def limited (M : Rows K) (b : ℕ) : Rows K := M ⊓ degreeLT K[X] (b+1)

theorem limited_iff : P ∈ limited M b ↔ P ∈ M ∧ P.natDegree ≤ b := by
  change P ∈ M ∧ P ∈ degreeLT K[X] (b+1) ↔ _
  rw [mem_degreeLT]
  by_cases z : P = 0
  · simp [z]
  rw [← natDegree_lt_iff_degree_lt z, Nat.lt_succ_iff]

theorem stable (s : Stable M x p f) : Stable (limited M b) x p f := by
  constructor
  · intro Q h
    rw [limited_iff] at h ⊢
    refine ⟨s.regular h.1,?_⟩
    by_cases z : Q = 0
    · simp [z]
    have t := h.2
    rwa [natDegree_C_mul (X_sub_C_ne_zero x)] at t
  · intro Q h
    rw [limited_iff] at h ⊢
    exact ⟨s.op h.1,(step_degree ..).trans h.2⟩

def MaxY (M : Rows K) (b : ℕ) : Prop := ∀ P ∈ M, P.natDegree ≤ b

theorem limit (fit : MaxY M b) : layer M x p h ≤ degreeLT K (b+1) := by
  rintro _ ⟨P,m,_,rfl⟩
  rw [mem_degreeLT]
  have u : (atX x P).natDegree ≤ P.natDegree := natDegree_map_le
  exact degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (u.trans (fit P m))))

private theorem finite (fit : MaxY M b) : FiniteDimensional K (layer M x p h) := by
  have : FiniteDimensional K (degreeLT K (b+1)) :=
    Module.Finite.of_injective (degreeLTEquiv K (b+1)).toLinearMap (degreeLTEquiv K _).injective
  exact Submodule.finiteDimensional_of_le (limit fit)

theorem slope [CharP K p] (pq : p ≤ q) (s : Stable M x p f) (hp : 2 ≤ p)
    (hf : f ≠ 0) (deg : f.natDegree ≤ 3) (small : b < p) (fit : MaxY M b)
    (miss : (1:K[X]) ∉ layer M x q (h+2)) :
    r M x q h ≤ r M x q (h+2) - 1 := by
  have : FiniteDimensional K (layer M x q (h+2)) := finite fit
  by_contra! bad
  have eq := Submodule.eq_of_le_of_finrank_le
    (layer_mono (M:=M) (x:=x) (p:=q) (Nat.le_add_right h 2))
    (show r M x q (h+2) ≤ r M x q h by omega)
  have nz : ∃ A ∈ M, Bound q h A ∧ A ≠ 0 := by
    by_contra! all
    have u : layer M x q h = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨A,m,t,rfl⟩
      rw [all A m t, map_zero]
      exact zero_mem _
    have z : r M x q h = 0 := by rw [r,u]; simp
    omega
  obtain ⟨A,m,t,n⟩ := nz
  have l : A.natDegree < p := (fit A m).trans_lt small
  obtain ⟨a,na,u⟩ := Generated.constant pq s hp hf deg eq.ge (.low m t) n l
  exact miss (eq ▸ Generated.unit s a na u)

theorem ceiling (fit : MaxY M b) (miss : (1:K[X]) ∉ layer M x p h) :
    r M x p h ≤ b := by
  have : FiniteDimensional K (degreeLT K (b+1)) :=
    Module.Finite.of_injective (degreeLTEquiv K (b+1)).toLinearMap (degreeLTEquiv K _).injective
  by_contra! bad
  apply miss
  have d : finrank K (degreeLT K (b+1)) = b+1 := by
    rw [(degreeLTEquiv K (b+1)).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [Submodule.eq_of_le_of_finrank_le (limit fit)
    (show finrank K (degreeLT K (b+1)) ≤ r M x p h by omega),mem_degreeLT,degree_one]
  exact WithBot.coe_lt_coe.mpr (Nat.succ_pos b)

theorem atX_smul (x a : K) (P : K[X][Y]) : atX x (a • P) = a • atX x P := by
  ext i
  rw [atX_coeff,coeff_smul,coeff_smul,atX_coeff,smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]

variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A bounded family of rows whose evaluation is zero admits a linear quotient. -/
theorem divide (F : U →ₗ[K] K[X][Y]) (van : ∀ u, atX x (F u) = 0) :
    ∃ G : U →ₗ[K] K[X][Y], ∀ u, F u = C (X-C x)*G u := by
  choose g hg using fun u => atX_zero x (van u)
  have nz : C (X-C x) ≠ (0:K[X][Y]) := C_ne_zero.mpr (X_sub_C_ne_zero x)
  refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
  · intro u v
    apply mul_left_cancel₀ nz
    rw [← hg, map_add,mul_add,← hg,← hg]
  · intro a u
    apply mul_left_cancel₀ nz
    change C (X-C x)*g (a • u) = C (X-C x)*(a • g u)
    rw [← hg,map_smul,mul_smul_comm,← hg]

private theorem positive {x : K} (t : Bound p h (C (X-C x)*P)) (n : P ≠ 0) :
    0 < h := by
  have a := t P.natDegree
  rw [coeff_C_mul,coeff_natDegree] at a
  have w := a (mul_ne_zero (X_sub_C_ne_zero x) (leadingCoeff_ne_zero.mpr n))
  rw [natDegree_mul (X_sub_C_ne_zero x) (leadingCoeff_ne_zero.mpr n),natDegree_X_sub_C] at w
  omega

theorem descend [FiniteDimensional K U] (s : Stable M x p f)
    (fit : MaxY M b)
    (F : U →ₗ[K] K[X][Y]) (inj : Function.Injective F)
    (mem : ∀ u, F u ∈ M) (size : ∀ u, Bound q h (F u)) :
    ∃ (V : Submodule K U) (G : V →ₗ[K] K[X][Y]),
      Function.Injective G ∧ (∀ v, G v ∈ M) ∧ (∀ v, Bound q (h-1) (G v)) ∧
      (h = 0 → finrank K V = 0) ∧ finrank K U ≤ r M x q h + finrank K V := by
  let T : U →ₗ[K] K[X] :=
    { toFun := fun u => atX x (F u)
      map_add' := fun u v => by rw [map_add,map_add]
      map_smul' := fun a u => by rw [map_smul,atX_smul]; rfl }
  have sub : LinearMap.range T ≤ layer M x q h := by
    rintro _ ⟨u,rfl⟩
    exact ⟨F u,mem u,size u,rfl⟩
  have : FiniteDimensional K (layer M x q h) := finite fit
  have dim : finrank K U ≤ r M x q h + finrank K (LinearMap.ker T) := by
    rw [← T.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (Submodule.finrank_mono sub) _
  obtain ⟨G,e⟩ := divide (x:=x) (F.domRestrict (LinearMap.ker T))
    (fun v => LinearMap.mem_ker.mp v.property)
  have fi : Function.Injective G := by
    intro u v eu
    apply Subtype.ext
    apply inj
    exact (e u).trans (by rw [eu,← e];rfl)
  refine ⟨_,G,fi,fun v => s.regular ((e v) ▸ (show (F.domRestrict _) v ∈ M from mem v)),
    fun v => Bound.divide ((e v) ▸ (show Bound q h ((F.domRestrict _) v) from size v)),?_,dim⟩
  intro z
  have : Subsingleton (LinearMap.ker T) := by
    have vanish (v : LinearMap.ker T) : G v = 0 := by
      by_contra bad
      have := positive (P:=G v) (x:=x) (h:=h) (p:=q)
        (by rw [← e]; exact size v) bad
      omega
    exact ⟨fun u v => fi ((vanish u).trans (vanish v).symm)⟩
  exact finrank_zero_of_subsingleton

/-- The last two specialization dimensions control the number of independent rows.
The proof removes a factor of X-x on the kernel of each evaluation. -/
theorem count [CharP K p] (pq : p ≤ q) [FiniteDimensional K U] (s : Stable M x p f) (hp : 2 ≤ p)
    (hf : f ≠ 0) (deg : f.natDegree ≤ 3) (small : b < p) (fit : MaxY M b)
    (miss : (1:K[X]) ∉ layer M x q h)
    (F : U →ₗ[K] K[X][Y]) (inj : Function.Injective F)
    (mem : ∀ u, F u ∈ M) (size : ∀ u, Bound q h (F u)) :
    finrank K U ≤ r M x q h * (1 + r M x q (h-1)) := by
  induction h generalizing U with
  | zero =>
    obtain ⟨V,G,_,_,_,z,l⟩ := descend s fit F inj mem size
    rw [z rfl,add_zero] at l
    rw [Nat.mul_add,Nat.mul_one]
    exact l.trans (Nat.le_add_right _ _)
  | succ h ih =>
    obtain ⟨V,G,i,m,t,_,l⟩ := descend s fit F inj mem size
    rw [Nat.succ_sub_one] at t ⊢
    have mi : (1:K[X]) ∉ layer M x q h := fun z => miss (layer_mono (Nat.le_succ _) z)
    have u : finrank K V ≤ r M x q h * r M x q (h+1) := by
      have : FiniteDimensional K (layer M x q (h+1)) := finite fit
      have le : r M x q h ≤ r M x q (h+1) :=
        Submodule.finrank_mono (layer_mono (Nat.le_succ _))
      by_cases z : r M x q h = 0
      · have w := ih mi G i m t
        rwa [z,zero_mul] at w ⊢
      cases h with
      | zero =>
        obtain ⟨_,_,_,_,_,w,v⟩ := descend s fit G i m t
        rw [w rfl,add_zero] at v
        exact v.trans (Nat.le_mul_of_pos_right _ (by omega))
      | succ k =>
        apply (ih mi G i m t).trans
        apply Nat.mul_le_mul_left
        rw [Nat.succ_sub_one]
        have d : r M x q k ≤ r M x q (k+1+1)-1 := slope pq s hp hf deg small fit miss
        omega
    rw [Nat.mul_add,Nat.mul_one,mul_comm (r M x q (h+1))]
    exact l.trans (Nat.add_le_add_left u _)

end Rank
#print axioms Rank.count
end ErdosWoods.Three.Orders
