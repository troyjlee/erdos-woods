import Three.BeneluxScanBands

/-!
# Verification of the reverse-43 quotient search

The separate declarations let Lean check disjoint intervals in parallel.
Intervals are shorter at the bottom, where the lists are longest.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Search43.Scan

def Covers (start stop : ℕ) : Prop :=
  ∀ {c : ℕ}, start ≤ c → c < stop → ∃ lo hi, lo ≤ c ∧ c ≤ hi ∧ block lo hi = true

private theorem single {lo hi : ℕ} (h : block lo hi = true) : Covers lo (hi+1) :=
  fun l u => ⟨lo,hi,l,Nat.le_of_lt_succ u,h⟩

private theorem Covers.join {a b c : ℕ} (h : Covers a b) (k : Covers b c) : Covers a c := by
  intro d l u
  by_cases e : d < b
  · exact h l e
  · exact k (by omega) u

section
set_option maxRecDepth 400000
set_option maxHeartbeats 0

private theorem from2 : block 2 5 = true := by decide +kernel
private theorem from6 : block 6 9 = true := by decide +kernel
private theorem from10 : block 10 15 = true := by decide +kernel
private theorem from16 : block 16 22 = true := by decide +kernel
private theorem from23 : block 23 29 = true := by decide +kernel
private theorem from30 : block 30 39 = true := by decide +kernel
private theorem from40 : block 40 51 = true := by decide +kernel
private theorem from52 : block 52 66 = true := by decide +kernel
private theorem from67 : block 67 84 = true := by decide +kernel
private theorem from85 : block 85 105 = true := by decide +kernel
private theorem from106 : block 106 129 = true := by decide +kernel
private theorem from130 : block 130 157 = true := by decide +kernel
private theorem from158 : block 158 189 = true := by decide +kernel
private theorem from190 : block 190 225 = true := by decide +kernel
private theorem from226 : block 226 265 = true := by decide +kernel
private theorem from266 : block 266 309 = true := by decide +kernel
private theorem from310 : block 310 359 = true := by decide +kernel
private theorem from360 : block 360 414 = true := by decide +kernel
private theorem from415 : block 415 474 = true := by decide +kernel
private theorem from475 : block 475 539 = true := by decide +kernel
private theorem from540 : block 540 609 = true := by decide +kernel
private theorem from610 : block 610 684 = true := by decide +kernel
private theorem from685 : block 685 764 = true := by decide +kernel
private theorem from765 : block 765 854 = true := by decide +kernel
private theorem from855 : block 855 954 = true := by decide +kernel
private theorem from955 : block 955 1064 = true := by decide +kernel
private theorem from1065 : block 1065 1184 = true := by decide +kernel
private theorem from1185 : block 1185 1319 = true := by decide +kernel
private theorem from1320 : block 1320 1469 = true := by decide +kernel
private theorem from1470 : block 1470 1634 = true := by decide +kernel
private theorem from1635 : block 1635 1819 = true := by decide +kernel
private theorem from1820 : block 1820 2024 = true := by decide +kernel
private theorem from2025 : block 2025 2249 = true := by decide +kernel
private theorem from2250 : block 2250 2499 = true := by decide +kernel
private theorem from2500 : block 2500 2779 = true := by decide +kernel
private theorem from2780 : block 2780 3089 = true := by decide +kernel
private theorem from3090 : block 3090 3530 = true := by decide +kernel
end

theorem checked : Covers 2 3531 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (Covers.join (single from2)
            (single from6))
          (Covers.join (single from10)
            (single from16)))
        (Covers.join (Covers.join (single from23)
            (single from30))
          (Covers.join (single from40)
            (Covers.join (single from52)
              (single from67)))))
      (Covers.join (Covers.join (Covers.join (single from85)
            (single from106))
          (Covers.join (single from130)
            (single from158)))
        (Covers.join (Covers.join (single from190)
            (single from226))
          (Covers.join (single from266)
            (Covers.join (single from310)
              (single from360))))))
    (Covers.join (Covers.join (Covers.join (Covers.join (single from415)
            (single from475))
          (Covers.join (single from540)
            (single from610)))
        (Covers.join (Covers.join (single from685)
            (single from765))
          (Covers.join (single from855)
            (Covers.join (single from955)
              (single from1065)))))
      (Covers.join (Covers.join (Covers.join (single from1185)
            (single from1320))
          (Covers.join (single from1470)
            (Covers.join (single from1635)
              (single from1820))))
        (Covers.join (Covers.join (single from2025)
            (single from2250))
          (Covers.join (single from2500)
            (Covers.join (single from2780)
              (single from3090)))))))

#print axioms checked
end ErdosWoods.Three.Benelux.Search43.Scan
