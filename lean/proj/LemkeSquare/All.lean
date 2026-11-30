import LemkeSquare.Root_0_0
import LemkeSquare.Root_0_1
import LemkeSquare.Root_0_2
import LemkeSquare.Root_0_3
import LemkeSquare.Root_0_4
import LemkeSquare.Root_0_5
import LemkeSquare.Root_0_6
import LemkeSquare.Root_0_7
import LemkeSquare.Root_1_0
import LemkeSquare.Root_1_1
import LemkeSquare.Root_1_2
import LemkeSquare.Root_1_3
import LemkeSquare.Root_1_4
import LemkeSquare.Root_1_5
import LemkeSquare.Root_1_6
import LemkeSquare.Root_1_7
import LemkeSquare.Root_2_0
import LemkeSquare.Root_2_1
import LemkeSquare.Root_2_2
import LemkeSquare.Root_2_3
import LemkeSquare.Root_2_4
import LemkeSquare.Root_2_5
import LemkeSquare.Root_2_6
import LemkeSquare.Root_2_7
import LemkeSquare.Root_3_0
import LemkeSquare.Root_3_1
import LemkeSquare.Root_3_2
import LemkeSquare.Root_3_3
import LemkeSquare.Root_3_4
import LemkeSquare.Root_3_5
import LemkeSquare.Root_3_6
import LemkeSquare.Root_3_7
import LemkeSquare.Root_4_0
import LemkeSquare.Root_4_1
import LemkeSquare.Root_4_2
import LemkeSquare.Root_4_3
import LemkeSquare.Root_4_4
import LemkeSquare.Root_4_5
import LemkeSquare.Root_4_6
import LemkeSquare.Root_4_7
import LemkeSquare.Root_5_0
import LemkeSquare.Root_5_1
import LemkeSquare.Root_5_2
import LemkeSquare.Root_5_3
import LemkeSquare.Root_5_4
import LemkeSquare.Root_5_5
import LemkeSquare.Root_5_6
import LemkeSquare.Root_5_7
import LemkeSquare.Root_6_0
import LemkeSquare.Root_6_1
import LemkeSquare.Root_6_2
import LemkeSquare.Root_6_3
import LemkeSquare.Root_6_4
import LemkeSquare.Root_6_5
import LemkeSquare.Root_6_6
import LemkeSquare.Root_6_7
import LemkeSquare.Root_7_0
import LemkeSquare.Root_7_1
import LemkeSquare.Root_7_2
import LemkeSquare.Root_7_3
import LemkeSquare.Root_7_4
import LemkeSquare.Root_7_5
import LemkeSquare.Root_7_6
import LemkeSquare.Root_7_7
namespace Pebbling
/-- **π(L □ L) ≤ 96**: from every root, every configuration of at least 96 pebbles is solvable.
Kernel-checked weight-function certificates (column generation, 2026-11-30). -/
theorem lemke_square_le_96 : ∀ r, r < 64 → ∀ c : Nat → Nat, 95 < sumTo 64 c → Solvable lsqAdj r c
  | 0, _ => root_0_0
  | 1, _ => root_0_1
  | 2, _ => root_0_2
  | 3, _ => root_0_3
  | 4, _ => root_0_4
  | 5, _ => root_0_5
  | 6, _ => root_0_6
  | 7, _ => root_0_7
  | 8, _ => root_1_0
  | 9, _ => root_1_1
  | 10, _ => root_1_2
  | 11, _ => root_1_3
  | 12, _ => root_1_4
  | 13, _ => root_1_5
  | 14, _ => root_1_6
  | 15, _ => root_1_7
  | 16, _ => root_2_0
  | 17, _ => root_2_1
  | 18, _ => root_2_2
  | 19, _ => root_2_3
  | 20, _ => root_2_4
  | 21, _ => root_2_5
  | 22, _ => root_2_6
  | 23, _ => root_2_7
  | 24, _ => root_3_0
  | 25, _ => root_3_1
  | 26, _ => root_3_2
  | 27, _ => root_3_3
  | 28, _ => root_3_4
  | 29, _ => root_3_5
  | 30, _ => root_3_6
  | 31, _ => root_3_7
  | 32, _ => root_4_0
  | 33, _ => root_4_1
  | 34, _ => root_4_2
  | 35, _ => root_4_3
  | 36, _ => root_4_4
  | 37, _ => root_4_5
  | 38, _ => root_4_6
  | 39, _ => root_4_7
  | 40, _ => root_5_0
  | 41, _ => root_5_1
  | 42, _ => root_5_2
  | 43, _ => root_5_3
  | 44, _ => root_5_4
  | 45, _ => root_5_5
  | 46, _ => root_5_6
  | 47, _ => root_5_7
  | 48, _ => root_6_0
  | 49, _ => root_6_1
  | 50, _ => root_6_2
  | 51, _ => root_6_3
  | 52, _ => root_6_4
  | 53, _ => root_6_5
  | 54, _ => root_6_6
  | 55, _ => root_6_7
  | 56, _ => root_7_0
  | 57, _ => root_7_1
  | 58, _ => root_7_2
  | 59, _ => root_7_3
  | 60, _ => root_7_4
  | 61, _ => root_7_5
  | 62, _ => root_7_6
  | 63, _ => root_7_7
  | _ + 64, h => absurd h (by omega)
#print axioms lemke_square_le_96
end Pebbling
