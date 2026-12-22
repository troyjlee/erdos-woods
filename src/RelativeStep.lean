import RelativeDouble

/-!
# The marginal reading of each actual request

Within a request of multiplicity m the cumulative value starts at
zero and ends at the benchmark reading. Subtract the pole term once
per occurrence to compensate for the choice of integral orientation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected

def level {E : Type} [Field E] [NumberField E] (j : Row) (q : Ratio)
    (v : FinPlace E) (x : Slot) (f : ℝ) (m n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then
    if m = 2 then middle q v.resPrime.val f else (reading j q v).one x f
  else (reading j q v).two f

end ErdosWoods.Comparison.Orders.Local

namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Descent Local Haar
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  {s : Size} {u : ℝ} {x : Slot} {b : Bool} {i n : ℕ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt (Row.ratio y j) v.resPrime u)

def requestCost (s : Size) (u : ℝ) (k : r.Request v) (n : ℕ) : ℝ :=
  (r.entry v s u k).elim 0 (fun x =>
    level j (Row.ratio y j) v x ((v.resPrime.val:ℝ)^k.1*u) ((r.period v s u).count k) n -
      n * (pole (Row.ratio y j) v x / log v.resPrime.val))

theorem request_zero (s : Size) (u : ℝ) (k : r.Request v) :
    r.requestCost v s u k 0 = 0 := by
  unfold requestCost
  cases r.entry v s u k <;> simp [level]

theorem request_at (hu : 1 ≤ u) (hx : active s v.resPrime b i u = some x) (n : ℕ) :
    r.requestCost v s u (r.indexAt v i b) n =
      level j (Row.ratio y j) v x ((v.resPrime.val:ℝ)^i*u) (multiplicity s v.resPrime b i u) n -
        n * (pole (Row.ratio y j) v x / log v.resPrime.val) := by
  rw [requestCost,r.entry_at,hx,period,indexAt,packet_count _ _ _ _ hu]
  rfl

theorem raw_step (hy : 0 < y) (ht : |((Row.ratio y j).value:ℝ)| < 1)
    (hu : u < v.resPrime.val) (hx : active s v.resPrime b i u = some x)
    (hn : n < multiplicity s v.resPrime b i u)
    {M : Pairing D.P.R} {l : ℂ_[v.resPrime]} {z : ℝ}
    (hr : Realized D.U (r.indexAt v i b) M l (r.axisA v b x) (r.axisB v b x))
    (hl : VExact v.resPrime.val l z) {a d w : D.P.R}
    (hlo : r.earlier v D.P T s i a d)
    (he : output (displace D.P M T.x) a d = D.P.eta (r.indexAt v i b)^n * w) :
    let f := (v.resPrime.val:ℝ)^i*u
    let q := Row.ratio y j
    let cost := level j q v x f (multiplicity s v.resPrime b i u)
    VBound v.resPrime.val (D.P.ev (r.indexAt v i b) w)
      (z+qval (r.indexAt v i b) (motion q v.resPrime u) + (cost (n+1) - cost n)) := by
  have hm := multiplicity_le_two s v.resPrime b i u
  have hq := Row.primitive hy j
  dsimp only
  rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
  · rw [pow_zero,one_mul] at he
    rw [← he,hr.equation (norm_le T.val T.pos) T.val.ne]
    refine (hl.mul (shift_exact _ T.val)).bound.mul ?_
    by_cases hd : multiplicity s v.resPrime b i u = 2
    · obtain ⟨rfl,hx',_⟩ := active_two hd
      have ex := Option.some.inj (hx.symm.trans hx')
      subst x
      simpa only [level,hd,↓reduceIte,Nat.one_ne_zero,sub_zero] using!
        r.form_middle v D T hq ht j i a d
    simpa only [level,hd,↓reduceIte,Nat.one_ne_zero,sub_zero] using!
      r.form_lower v D.P T hq ht j hu hx hlo
  · have hd : multiplicity s v.resPrime b i u = 2 := by omega
    obtain ⟨rfl,hx',_⟩ := active_two hd
    have ex := Option.some.inj (hx.symm.trans hx')
    subst x
    rw [pow_one] at he
    simpa [level,hd] using r.form_divided v D T hy ht i hr hl he

#print axioms raw_step
end ErdosWoods.Comparison.Orders.Radicals
