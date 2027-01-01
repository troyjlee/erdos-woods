import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-!
# A product tree for the remaining multiplier search

For a fixed base p, a node represents a consecutive interval of exponents.
If s fails to divide the product of the corresponding gap numerators,
all exponents of this node are discarded together. At the leaves the
integer square root checks the equation exactly.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.RepeatedCofactor

def num (p j : ℕ) := 2*(p^j-1)

def product (p j : ℕ) : ℕ → ℕ
| 0 => num p j
| n+1 => product p j n * product p (j+2^n) n

def candidate (a : ℕ) : Bool :=
  Nat.testBit 7428914895946386037144320536063943465961824356111151767129051755307583941165109228054524270322783668000574978987740932624689661568580347725348753686224473267755671456908102293247554908460467896780744620282805554048360721891700862234106997321564691 (a%840) &&
  Nat.testBit 12337925766874303876000583143494390993435 (a%143) &&
  Nat.testBit 4341437005659545356311106875435249476073376895144305954155417450284306736590537326127758294319635 (a%323) &&
  Nat.testBit 23921134615710081803813205065126949014494889956005559412592256605230168427806651291098833792239843776328286105791500976159449908853562896422428708725352164064531271593724336268645919248941339358863955 (a%667) &&
  Nat.testBit 240355483904209556250117814217988047853750090996989245239213756864721840918091756156358578476895540629567895600371917725012011914877156072965119863964107061083975624641898967745958324491973784849172320774103970469743703673577470536478499541608894153796970941488230661536224972592482038551044692071406062434779828958411136036620800636586916120211 (a%1147)

def screen (p j s : ℕ) : ℕ → Bool
| 0 => if num p j % s = 0 then
    let a := num p j / s + 1
    if candidate a then if a < 2^400 then true else a.sqrt^2 != a else true
  else true
| n+1 => if product p j (n+1) % s = 0 then
    screen p j s n && screen p (j+2^n) s n
  else true

def stride (p : ℕ) : ℕ := if p=2 then 8 else p^2
def start (p : ℕ) : ℕ := if p=2 then 400 else if p=3 then 250 else 400/(p.log2+1)
def stop (p : ℕ) := if p=3 then 410 else 640/p.log2
def height (p : ℕ) := (stop p-start p).log2+1

def cells (p t : ℕ) : ℕ → Bool
| 0 => if 2+stride p*t < 1155 ∨ 2^18 ≤ 2+stride p*t then true
    else screen p (start p) (2+stride p*t) (height p)
| n+1 => cells p t n && cells p (t+2^n) n


def bound (p : ℕ) := ((2^18-3)/stride p).log2+1

def clear (p : ℕ) : Bool :=
  if p.Prime then cells p 0 (bound p) else true

end ErdosWoods.Three.RepeatedCofactor
