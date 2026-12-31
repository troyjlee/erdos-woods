import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Finite check for adjacent prime powers

For X=2^u r^w and V=2^a r^b, put M=X²−1. If V is one modulo M
and a lies in [A,A+7], the residue of 2^(A+7) r^b is at most 128.
One remainder checks eight possible exponents. The two height tests
use exact integers and the kernel evaluates every row.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three.Adjacent

def blocks (L T B A : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    Nat.ble T (Nat.pow (Nat.mul (Nat.pow 2 A) B) 5) ||
    (let H := Nat.mul (Nat.pow 2 (Nat.add A 7)) B
     (!Nat.ble L H || !Nat.ble (Nat.mod H (Nat.sub L 1)) 128) &&
     blocks L T B (Nat.add A 8) n)

def columns (L T r u w b : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let B := Nat.pow r b
    Nat.ble T (Nat.pow B 5) ||
    (blocks L T B (if Nat.ble (Nat.mul 9 w) b then 0 else Nat.mul 9 u) 30 &&
     columns L T r u w (Nat.succ b) n)

def check (r u w : ℕ) : Bool :=
  let X := Nat.mul (Nat.pow 2 u) (Nat.pow r w)
  Nat.ble r 2 || Nat.ble X 1000 || Nat.ble (Nat.pow 2 79) X ||
    columns (Nat.pow X 2) (Nat.mul (Nat.pow 2 147) (Nat.pow X 13)) r u w 0 235

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && every f n

def row (k : ℕ) : Bool := every (fun i =>
  let h := Nat.pow 2 k
  check (Nat.succ h) i 1 && check (Nat.sub h 1) i 1 &&
  check (Nat.succ h) k i && check (Nat.sub h 1) k i) 79

def special : Bool := every (fun i => check 3 i 2 && check 3 3 i) 79

theorem checkSpecial : special=true := by decide +kernel
private theorem proofRow1 : row 1=true := by decide +kernel
private theorem proofRow2 : row 2=true := by decide +kernel
private theorem proofRow3 : row 3=true := by decide +kernel
private theorem proofRow4 : row 4=true := by decide +kernel
private theorem proofRow5 : row 5=true := by decide +kernel
private theorem proofRow6 : row 6=true := by decide +kernel
private theorem proofRow7 : row 7=true := by decide +kernel
private theorem proofRow8 : row 8=true := by decide +kernel
private theorem proofRow9 : row 9=true := by decide +kernel
private theorem proofRow10 : row 10=true := by decide +kernel
private theorem proofRow11 : row 11=true := by decide +kernel
private theorem proofRow12 : row 12=true := by decide +kernel
private theorem proofRow13 : row 13=true := by decide +kernel
private theorem proofRow14 : row 14=true := by decide +kernel
private theorem proofRow15 : row 15=true := by decide +kernel
private theorem proofRow16 : row 16=true := by decide +kernel
private theorem proofRow17 : row 17=true := by decide +kernel
private theorem proofRow18 : row 18=true := by decide +kernel
private theorem proofRow19 : row 19=true := by decide +kernel
private theorem proofRow20 : row 20=true := by decide +kernel
private theorem proofRow21 : row 21=true := by decide +kernel
private theorem proofRow22 : row 22=true := by decide +kernel
private theorem proofRow23 : row 23=true := by decide +kernel
private theorem proofRow24 : row 24=true := by decide +kernel
private theorem proofRow25 : row 25=true := by decide +kernel
private theorem proofRow26 : row 26=true := by decide +kernel
private theorem proofRow27 : row 27=true := by decide +kernel
private theorem proofRow28 : row 28=true := by decide +kernel
private theorem proofRow29 : row 29=true := by decide +kernel
private theorem proofRow30 : row 30=true := by decide +kernel
private theorem proofRow31 : row 31=true := by decide +kernel
private theorem proofRow32 : row 32=true := by decide +kernel
private theorem proofRow33 : row 33=true := by decide +kernel
private theorem proofRow34 : row 34=true := by decide +kernel
private theorem proofRow35 : row 35=true := by decide +kernel
private theorem proofRow36 : row 36=true := by decide +kernel
private theorem proofRow37 : row 37=true := by decide +kernel
private theorem proofRow38 : row 38=true := by decide +kernel
private theorem proofRow39 : row 39=true := by decide +kernel
private theorem proofRow40 : row 40=true := by decide +kernel
private theorem proofRow41 : row 41=true := by decide +kernel
private theorem proofRow42 : row 42=true := by decide +kernel
private theorem proofRow43 : row 43=true := by decide +kernel
private theorem proofRow44 : row 44=true := by decide +kernel
private theorem proofRow45 : row 45=true := by decide +kernel
private theorem proofRow46 : row 46=true := by decide +kernel
private theorem proofRow47 : row 47=true := by decide +kernel
private theorem proofRow48 : row 48=true := by decide +kernel
private theorem proofRow49 : row 49=true := by decide +kernel
private theorem proofRow50 : row 50=true := by decide +kernel
private theorem proofRow51 : row 51=true := by decide +kernel
private theorem proofRow52 : row 52=true := by decide +kernel
private theorem proofRow53 : row 53=true := by decide +kernel
private theorem proofRow54 : row 54=true := by decide +kernel
private theorem proofRow55 : row 55=true := by decide +kernel
private theorem proofRow56 : row 56=true := by decide +kernel
private theorem proofRow57 : row 57=true := by decide +kernel
private theorem proofRow58 : row 58=true := by decide +kernel
private theorem proofRow59 : row 59=true := by decide +kernel
private theorem proofRow60 : row 60=true := by decide +kernel
private theorem proofRow61 : row 61=true := by decide +kernel
private theorem proofRow62 : row 62=true := by decide +kernel
private theorem proofRow63 : row 63=true := by decide +kernel
private theorem proofRow64 : row 64=true := by decide +kernel
private theorem proofRow65 : row 65=true := by decide +kernel
private theorem proofRow66 : row 66=true := by decide +kernel
private theorem proofRow67 : row 67=true := by decide +kernel
private theorem proofRow68 : row 68=true := by decide +kernel
private theorem proofRow69 : row 69=true := by decide +kernel
private theorem proofRow70 : row 70=true := by decide +kernel
private theorem proofRow71 : row 71=true := by decide +kernel
private theorem proofRow72 : row 72=true := by decide +kernel
private theorem proofRow73 : row 73=true := by decide +kernel
private theorem proofRow74 : row 74=true := by decide +kernel
private theorem proofRow75 : row 75=true := by decide +kernel
private theorem proofRow76 : row 76=true := by decide +kernel
private theorem proofRow77 : row 77=true := by decide +kernel
private theorem proofRow78 : row 78=true := by decide +kernel
private theorem proofRow79 : row 79=true := by decide +kernel

theorem checkRows : every row 79=true := by
  simp only [every,Nat.reduceAdd,Bool.true_and,
    proofRow1,proofRow2,proofRow3,proofRow4,proofRow5,proofRow6,proofRow7,
    proofRow8,proofRow9,proofRow10,proofRow11,proofRow12,proofRow13,proofRow14,
    proofRow15,proofRow16,proofRow17,proofRow18,proofRow19,proofRow20,proofRow21,
    proofRow22,proofRow23,proofRow24,proofRow25,proofRow26,proofRow27,proofRow28,
    proofRow29,proofRow30,proofRow31,proofRow32,proofRow33,proofRow34,proofRow35,
    proofRow36,proofRow37,proofRow38,proofRow39,proofRow40,proofRow41,proofRow42,
    proofRow43,proofRow44,proofRow45,proofRow46,proofRow47,proofRow48,proofRow49,
    proofRow50,proofRow51,proofRow52,proofRow53,proofRow54,proofRow55,proofRow56,
    proofRow57,proofRow58,proofRow59,proofRow60,proofRow61,proofRow62,proofRow63,
    proofRow64,proofRow65,proofRow66,proofRow67,proofRow68,proofRow69,proofRow70,
    proofRow71,proofRow72,proofRow73,proofRow74,proofRow75,proofRow76,proofRow77,
    proofRow78,proofRow79]

end ErdosWoods.Three.Adjacent
