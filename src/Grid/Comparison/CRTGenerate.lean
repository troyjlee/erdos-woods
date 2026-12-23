module

public import Grid.Comparison.CRTCompute
public meta import Grid.Comparison.CRTCompute
public meta import Lean.Elab.Term

/-!
# Generating terms for the four-term CRT checker

The elaborator supplies six ordinary natural-number fields per row,
including a list of packed CRT inverses. None of the algorithms here
need to be trusted. The proof it returns applies `ofBatch` to these data
and `Eq.refl true`, requiring the kernel to reduce the full checker.
-/

open Lean Elab Term
namespace ErdosWoods.Comparison.Four.CRT

private meta def tab : Array Nat := (Array.range count).map atIndex

/-- Find the first true index of a monotone predicate. -/
private meta def position (hi : Nat) (test : Nat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut top := hi
  for _ in [:16] do
    if lo == top then break
    let mid := (lo+top)/2
    if test mid then top := mid else lo := mid+1
  return lo

private meta def least (n : Nat) : Nat := Id.run do
  if prime n then return n
  for j in [:61] do
    let q := tab[j]!
    if n % q == 0 then return q
  return n

/-- Convergents of the folded residue `a/m` give small multipliers. -/
private meta def isolate (a k m : Nat) : Nat := Id.run do
  let r := a % m
  let mut t := m
  let mut u := min r (m-r)
  let mut v := 0
  let mut b := 1
  for _ in [:4096] do
    if u ≤ 3*b then break
    if k*u + 3*b < m then return b
    let q := t / u
    let next := t % u
    t := u
    u := next
    let old := v
    v := b
    b := old + q*b
  return 0

private meta def inverse (a m : Nat) : Nat := Id.run do
  let mut t := m
  let mut u := a % m
  let mut v : Int := 0
  let mut b : Int := 1
  for _ in [:4096] do
    if u == 0 then break
    let q := t / u
    let next := t % u
    t := u
    u := next
    let old := v
    v := b
    b := old - (q : Int)*b
  return ((-v) % (m : Int)).toNat

/-- Each prime occupies seventeen bits, followed by the negative inverse
in radix `f^g`, for `f` the whole prime power at the current prime. -/
private meta def encode (a p g : Nat) : Nat := Id.run do
  let mut m := a*p
  let M := m^g
  let mut z := 0
  let mut radix := 1
  let mut q := p
  for _ in [:11] do
    if m == 1 then break
    let f := Nat.gcd m (q^32)
    let t := f^g
    let h := inverse (M/t) t
    z := z + radix*(q + 131072*h)
    radix := radix*131072*t
    m := m/f
    q := least m
  return z

private meta def hint (g L Y a : Nat) : Row := Id.run do
  let d := least a
  let stop := position count fun j => if a == d then d ≤ tab[j]! else d < tab[j]!
  let start := position stop fun j => L + 3 < (a * tab[j]!)^g
  let mut hints : Array Nat := #[]
  let mut width := 0
  if d == a then
    let A := a^g
    let k := Y/A
    for i in [:stop-start] do
      let b := isolate A k (tab[stop-1-i]!^g)
      if b == 0 then break
      hints := hints.push (b-1)
      width := max width ((b-1).log2 + 1)
  let bits := hints.foldl (fun n v => (n <<< width) + v) 0
  let mut codes := []
  for i in [:stop-start-hints.size] do
    codes := encode a tab[stop-hints.size-1-i]! g :: codes
  return ⟨d,start,stop,width,bits,codes⟩

private meta def exprList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) ty x t)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private meta def rowExpr (r : Row) : Expr :=
  mkApp6 (mkConst ``Row.mk) (mkRawNatLit r.divisor) (mkRawNatLit r.start)
    (mkRawNatLit r.stop) (mkRawNatLit r.width) (mkRawNatLit r.bits)
    (exprList (mkConst ``Nat) (r.codes.map mkRawNatLit))

elab "crt_batch " g:num P:num h:num Q:num a:num b:num : term => do
  let (g,a,b) := (g.getNat,a.getNat,b.getNat)
  let L := Q.getNat ^ h.getNat - 2
  let Y := P.getNat ^ g
  let rs := (List.range (b-a)).map fun j => rowExpr (hint g L Y (a+j))
  let rflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp7 (mkConst ``ofBatch) (mkRawNatLit g) (mkRawNatLit L) (mkRawNatLit Y)
    (mkRawNatLit a) (mkRawNatLit b) (exprList (mkConst ``Row) rs) rflTrue

end ErdosWoods.Comparison.Four.CRT
