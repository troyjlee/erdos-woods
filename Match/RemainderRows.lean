import Match.RemainderTest
import Mathlib.Data.Nat.Prime.Basic

/-! # Kernel checks for all pairs of primes below 256 -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
namespace ErdosWoods.Three.PowerRemainder

theorem table : ∀ p ∈ List.range 256, Nat.Prime p → p ∈ primes := by decide +kernel

private theorem row2 : row 2=true := by decide +kernel
private theorem row3 : row 3=true := by decide +kernel
private theorem row5 : row 5=true := by decide +kernel
private theorem row7 : row 7=true := by decide +kernel
private theorem row11 : row 11=true := by decide +kernel
private theorem row13 : row 13=true := by decide +kernel
private theorem row17 : row 17=true := by decide +kernel
private theorem row19 : row 19=true := by decide +kernel
private theorem row23 : row 23=true := by decide +kernel
private theorem row29 : row 29=true := by decide +kernel
private theorem row31 : row 31=true := by decide +kernel
private theorem row37 : row 37=true := by decide +kernel
private theorem row41 : row 41=true := by decide +kernel
private theorem row43 : row 43=true := by decide +kernel
private theorem row47 : row 47=true := by decide +kernel
private theorem row53 : row 53=true := by decide +kernel
private theorem row59 : row 59=true := by decide +kernel
private theorem row61 : row 61=true := by decide +kernel
private theorem row67 : row 67=true := by decide +kernel
private theorem row71 : row 71=true := by decide +kernel
private theorem row73 : row 73=true := by decide +kernel
private theorem row79 : row 79=true := by decide +kernel
private theorem row83 : row 83=true := by decide +kernel
private theorem row89 : row 89=true := by decide +kernel
private theorem row97 : row 97=true := by decide +kernel
private theorem row101 : row 101=true := by decide +kernel
private theorem row103 : row 103=true := by decide +kernel
private theorem row107 : row 107=true := by decide +kernel
private theorem row109 : row 109=true := by decide +kernel
private theorem row113 : row 113=true := by decide +kernel
private theorem row127 : row 127=true := by decide +kernel
private theorem row131 : row 131=true := by decide +kernel
private theorem row137 : row 137=true := by decide +kernel
private theorem row139 : row 139=true := by decide +kernel
private theorem row149 : row 149=true := by decide +kernel
private theorem row151 : row 151=true := by decide +kernel
private theorem row157 : row 157=true := by decide +kernel
private theorem row163 : row 163=true := by decide +kernel
private theorem row167 : row 167=true := by decide +kernel
private theorem row173 : row 173=true := by decide +kernel
private theorem row179 : row 179=true := by decide +kernel
private theorem row181 : row 181=true := by decide +kernel
private theorem row191 : row 191=true := by decide +kernel
private theorem row193 : row 193=true := by decide +kernel
private theorem row197 : row 197=true := by decide +kernel
private theorem row199 : row 199=true := by decide +kernel
private theorem row211 : row 211=true := by decide +kernel
private theorem row223 : row 223=true := by decide +kernel
private theorem row227 : row 227=true := by decide +kernel
private theorem row229 : row 229=true := by decide +kernel
private theorem row233 : row 233=true := by decide +kernel
private theorem row239 : row 239=true := by decide +kernel
private theorem row241 : row 241=true := by decide +kernel
private theorem row251 : row 251=true := by decide +kernel

theorem allPairs : primes.all row=true := by
  simp only [primes,List.all_cons,List.all_nil,Bool.true_and,
    row2,row3,row5,row7,row11,row13,row17,row19,
    row23,row29,row31,row37,row41,row43,row47,row53,
    row59,row61,row67,row71,row73,row79,row83,row89,
    row97,row101,row103,row107,row109,row113,row127,row131,
    row137,row139,row149,row151,row157,row163,row167,row173,
    row179,row181,row191,row193,row197,row199,row211,row223,
    row227,row229,row233,row239,row241,row251]

#print axioms allPairs
end ErdosWoods.Three.PowerRemainder
