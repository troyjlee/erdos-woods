import OrdersPlacement

/-!
# Registers for a step of the finite marker construction

An entry carries one independent digit and an operation on the old
raw coordinate. The admissibility condition is needed only within a
run. It records the unoccupied residue sites of that run.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

variable {v : FinPlace K} {D : ℕ} {s : Shape}
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

structure Register (v : FinPlace K) (D : ℕ) where
  Digit : Type
  [finite : Fintype Digit]
  [present : Nonempty Digit]
  labels : Finset Gal(K/ℚ)
  factor : ℕ
  simple : factor = 1 ∨ factor = v.resPrime.val
  safe : factor.Coprime D
  write : Digit → 𝓞 K
  usable : 𝓞 K → Prop
  zero : usable 0
  distinct : Function.Injective write
  decode (x y : 𝓞 K) (u w : Digit) :
    usable x → usable y →
    (∀ σ ∈ labels, Res.red v (σ⁻¹ • ((factor:𝓞 K)*x + write u)) =
      Res.red v (σ⁻¹ • ((factor:𝓞 K)*y + write w))) → u = w

attribute [instance] Register.finite Register.present

namespace Register

variable (R : Register v D)

def store (x : 𝓞 K) (u : R.Digit) := (R.factor:𝓞 K)*x + R.write u

def length (R : Register v D) := log (Fintype.card R.Digit)

theorem pos : 0 < R.factor := R.simple.elim
  (fun h => h.symm ▸ Nat.zero_lt_one) (fun h => h.symm ▸ v.resPrime.property.pos)

theorem length_nonneg : 0 ≤ R.length :=
  log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R.Digit))

theorem reveal {x y : 𝓞 K} {u w : R.Digit} (hx : R.usable x) (hy : R.usable y)
    (h : ∀ σ ∈ R.labels, Res.red v (σ⁻¹ • R.store x u) =
      Res.red v (σ⁻¹ • R.store y w)) :
    R.store x u - (R.factor:𝓞 K) * x = R.store y w - (R.factor:𝓞 K) * y := by
  rw [R.decode x y u w hx hy h,store,store]
  abel

theorem read {x y : 𝓞 K} {u w : R.Digit}
    (h : R.store x u - (R.factor:𝓞 K) * x = R.store y w - (R.factor:𝓞 K) * y) :
    u = w := R.distinct (by simpa [store] using h)

def idle : Register v D where
  Digit := Unit
  labels := ∅
  factor := 1
  simple := Or.inl rfl
  safe := Nat.coprime_one_left _
  write := fun _ => 0
  usable := fun _ => True
  zero := trivial
  distinct := Function.injective_of_subsingleton _
  decode := fun _ _ _ _ _ _ _ => Subsingleton.elim ..

@[simp] theorem store_idle (x : 𝓞 K) (u : (idle (v:=v) (D:=D)).Digit) :
    idle.store x u = x := by simp [store,idle]

@[simp] theorem length_idle : (idle (v:=v) (D:=D)).length = 0 := by
  have h : Fintype.card (idle (v:=v) (D:=D)).Digit = 1 := by
    change Fintype.card Unit = 1
    simp
  rw [length,h,Nat.cast_one,log_one]

end Register

open scoped Classical

namespace Sites
variable (S : Sites K p ι) (hp : p.Coprime D) (i : ι) (first : Bool)

def stride (p : ℕ) (first : Bool) := if first then p else 1

/-- First insertion at a site. Multiplication by p zeroes all residues
at once. Later insertions just add the new digit. -/
def entry (hp : p.Coprime D) (i : ι) (first : Bool) : Register (S.place i) D where
  Digit := Res (S.place i)
  labels := {S.label i}
  factor := stride p first
  simple := by rw [S.base]; unfold stride; split <;> simp
  safe := by unfold stride; split; exact hp; exact Nat.coprime_one_left _
  write := S.digit β i
  usable x := S.coord i ((stride p first:𝓞 K)*x) = 0
  zero := by simp [coord]
  distinct := Function.LeftInverse.injective (S.digitSelf β i)
  decode := by
    intro x y u w hx hy he
    have e := he (S.label i) (Finset.mem_singleton_self _)
    change S.coord i ((stride p first:𝓞 K)*x + S.digit β i u) =
      S.coord i ((stride p first:𝓞 K)*y + S.digit β i w) at e
    have hadd (a b) : S.coord i (a+b) = S.coord i a + S.coord i b := by
      simp only [coord,smul_add,map_add]
    rwa [hadd,hadd,hx,hy,S.digitSelf,S.digitSelf,zero_add,zero_add] at e

theorem entry_length : (S.entry β hp i first).length = S.length i := rfl

end Sites
#print axioms Sites.entry
end ErdosWoods.Comparison.Orders.Tree
