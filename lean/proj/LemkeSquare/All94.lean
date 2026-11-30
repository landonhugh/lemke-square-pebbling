import LemkeSquare.All
import LemkeSquare.R94_Top
set_option maxRecDepth 100000
namespace Pebbling
theorem cert_0_1_bound93 : cert_0_1.bound ≤ 93 := by decide +kernel
theorem root94_0_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 1 c :=
  fun c h => Cert.sound lsqAdj cert_0_1 cert_0_1_check c (by have := cert_0_1_bound93; have hn : cert_0_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_2_bound93 : cert_0_2.bound ≤ 93 := by decide +kernel
theorem root94_0_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 2 c :=
  fun c h => Cert.sound lsqAdj cert_0_2 cert_0_2_check c (by have := cert_0_2_bound93; have hn : cert_0_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_3_bound93 : cert_0_3.bound ≤ 93 := by decide +kernel
theorem root94_0_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 3 c :=
  fun c h => Cert.sound lsqAdj cert_0_3 cert_0_3_check c (by have := cert_0_3_bound93; have hn : cert_0_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_4_bound93 : cert_0_4.bound ≤ 93 := by decide +kernel
theorem root94_0_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 4 c :=
  fun c h => Cert.sound lsqAdj cert_0_4 cert_0_4_check c (by have := cert_0_4_bound93; have hn : cert_0_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_5_bound93 : cert_0_5.bound ≤ 93 := by decide +kernel
theorem root94_0_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 5 c :=
  fun c h => Cert.sound lsqAdj cert_0_5 cert_0_5_check c (by have := cert_0_5_bound93; have hn : cert_0_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_6_bound93 : cert_0_6.bound ≤ 93 := by decide +kernel
theorem root94_0_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 6 c :=
  fun c h => Cert.sound lsqAdj cert_0_6 cert_0_6_check c (by have := cert_0_6_bound93; have hn : cert_0_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_0_7_bound93 : cert_0_7.bound ≤ 93 := by decide +kernel
theorem root94_0_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 7 c :=
  fun c h => Cert.sound lsqAdj cert_0_7 cert_0_7_check c (by have := cert_0_7_bound93; have hn : cert_0_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_0_bound93 : cert_1_0.bound ≤ 93 := by decide +kernel
theorem root94_1_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 8 c :=
  fun c h => Cert.sound lsqAdj cert_1_0 cert_1_0_check c (by have := cert_1_0_bound93; have hn : cert_1_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_1_bound93 : cert_1_1.bound ≤ 93 := by decide +kernel
theorem root94_1_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 9 c :=
  fun c h => Cert.sound lsqAdj cert_1_1 cert_1_1_check c (by have := cert_1_1_bound93; have hn : cert_1_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_2_bound93 : cert_1_2.bound ≤ 93 := by decide +kernel
theorem root94_1_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 10 c :=
  fun c h => Cert.sound lsqAdj cert_1_2 cert_1_2_check c (by have := cert_1_2_bound93; have hn : cert_1_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_3_bound93 : cert_1_3.bound ≤ 93 := by decide +kernel
theorem root94_1_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 11 c :=
  fun c h => Cert.sound lsqAdj cert_1_3 cert_1_3_check c (by have := cert_1_3_bound93; have hn : cert_1_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_4_bound93 : cert_1_4.bound ≤ 93 := by decide +kernel
theorem root94_1_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 12 c :=
  fun c h => Cert.sound lsqAdj cert_1_4 cert_1_4_check c (by have := cert_1_4_bound93; have hn : cert_1_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_5_bound93 : cert_1_5.bound ≤ 93 := by decide +kernel
theorem root94_1_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 13 c :=
  fun c h => Cert.sound lsqAdj cert_1_5 cert_1_5_check c (by have := cert_1_5_bound93; have hn : cert_1_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_6_bound93 : cert_1_6.bound ≤ 93 := by decide +kernel
theorem root94_1_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 14 c :=
  fun c h => Cert.sound lsqAdj cert_1_6 cert_1_6_check c (by have := cert_1_6_bound93; have hn : cert_1_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_1_7_bound93 : cert_1_7.bound ≤ 93 := by decide +kernel
theorem root94_1_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 15 c :=
  fun c h => Cert.sound lsqAdj cert_1_7 cert_1_7_check c (by have := cert_1_7_bound93; have hn : cert_1_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_0_bound93 : cert_2_0.bound ≤ 93 := by decide +kernel
theorem root94_2_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 16 c :=
  fun c h => Cert.sound lsqAdj cert_2_0 cert_2_0_check c (by have := cert_2_0_bound93; have hn : cert_2_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_1_bound93 : cert_2_1.bound ≤ 93 := by decide +kernel
theorem root94_2_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 17 c :=
  fun c h => Cert.sound lsqAdj cert_2_1 cert_2_1_check c (by have := cert_2_1_bound93; have hn : cert_2_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_2_bound93 : cert_2_2.bound ≤ 93 := by decide +kernel
theorem root94_2_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 18 c :=
  fun c h => Cert.sound lsqAdj cert_2_2 cert_2_2_check c (by have := cert_2_2_bound93; have hn : cert_2_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_3_bound93 : cert_2_3.bound ≤ 93 := by decide +kernel
theorem root94_2_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 19 c :=
  fun c h => Cert.sound lsqAdj cert_2_3 cert_2_3_check c (by have := cert_2_3_bound93; have hn : cert_2_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_4_bound93 : cert_2_4.bound ≤ 93 := by decide +kernel
theorem root94_2_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 20 c :=
  fun c h => Cert.sound lsqAdj cert_2_4 cert_2_4_check c (by have := cert_2_4_bound93; have hn : cert_2_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_5_bound93 : cert_2_5.bound ≤ 93 := by decide +kernel
theorem root94_2_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 21 c :=
  fun c h => Cert.sound lsqAdj cert_2_5 cert_2_5_check c (by have := cert_2_5_bound93; have hn : cert_2_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_6_bound93 : cert_2_6.bound ≤ 93 := by decide +kernel
theorem root94_2_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 22 c :=
  fun c h => Cert.sound lsqAdj cert_2_6 cert_2_6_check c (by have := cert_2_6_bound93; have hn : cert_2_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_2_7_bound93 : cert_2_7.bound ≤ 93 := by decide +kernel
theorem root94_2_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 23 c :=
  fun c h => Cert.sound lsqAdj cert_2_7 cert_2_7_check c (by have := cert_2_7_bound93; have hn : cert_2_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_0_bound93 : cert_3_0.bound ≤ 93 := by decide +kernel
theorem root94_3_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 24 c :=
  fun c h => Cert.sound lsqAdj cert_3_0 cert_3_0_check c (by have := cert_3_0_bound93; have hn : cert_3_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_1_bound93 : cert_3_1.bound ≤ 93 := by decide +kernel
theorem root94_3_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 25 c :=
  fun c h => Cert.sound lsqAdj cert_3_1 cert_3_1_check c (by have := cert_3_1_bound93; have hn : cert_3_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_2_bound93 : cert_3_2.bound ≤ 93 := by decide +kernel
theorem root94_3_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 26 c :=
  fun c h => Cert.sound lsqAdj cert_3_2 cert_3_2_check c (by have := cert_3_2_bound93; have hn : cert_3_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_3_bound93 : cert_3_3.bound ≤ 93 := by decide +kernel
theorem root94_3_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 27 c :=
  fun c h => Cert.sound lsqAdj cert_3_3 cert_3_3_check c (by have := cert_3_3_bound93; have hn : cert_3_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_4_bound93 : cert_3_4.bound ≤ 93 := by decide +kernel
theorem root94_3_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 28 c :=
  fun c h => Cert.sound lsqAdj cert_3_4 cert_3_4_check c (by have := cert_3_4_bound93; have hn : cert_3_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_5_bound93 : cert_3_5.bound ≤ 93 := by decide +kernel
theorem root94_3_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 29 c :=
  fun c h => Cert.sound lsqAdj cert_3_5 cert_3_5_check c (by have := cert_3_5_bound93; have hn : cert_3_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_6_bound93 : cert_3_6.bound ≤ 93 := by decide +kernel
theorem root94_3_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 30 c :=
  fun c h => Cert.sound lsqAdj cert_3_6 cert_3_6_check c (by have := cert_3_6_bound93; have hn : cert_3_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_3_7_bound93 : cert_3_7.bound ≤ 93 := by decide +kernel
theorem root94_3_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 31 c :=
  fun c h => Cert.sound lsqAdj cert_3_7 cert_3_7_check c (by have := cert_3_7_bound93; have hn : cert_3_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_0_bound93 : cert_4_0.bound ≤ 93 := by decide +kernel
theorem root94_4_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 32 c :=
  fun c h => Cert.sound lsqAdj cert_4_0 cert_4_0_check c (by have := cert_4_0_bound93; have hn : cert_4_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_1_bound93 : cert_4_1.bound ≤ 93 := by decide +kernel
theorem root94_4_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 33 c :=
  fun c h => Cert.sound lsqAdj cert_4_1 cert_4_1_check c (by have := cert_4_1_bound93; have hn : cert_4_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_2_bound93 : cert_4_2.bound ≤ 93 := by decide +kernel
theorem root94_4_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 34 c :=
  fun c h => Cert.sound lsqAdj cert_4_2 cert_4_2_check c (by have := cert_4_2_bound93; have hn : cert_4_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_3_bound93 : cert_4_3.bound ≤ 93 := by decide +kernel
theorem root94_4_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 35 c :=
  fun c h => Cert.sound lsqAdj cert_4_3 cert_4_3_check c (by have := cert_4_3_bound93; have hn : cert_4_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_4_bound93 : cert_4_4.bound ≤ 93 := by decide +kernel
theorem root94_4_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 36 c :=
  fun c h => Cert.sound lsqAdj cert_4_4 cert_4_4_check c (by have := cert_4_4_bound93; have hn : cert_4_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_5_bound93 : cert_4_5.bound ≤ 93 := by decide +kernel
theorem root94_4_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 37 c :=
  fun c h => Cert.sound lsqAdj cert_4_5 cert_4_5_check c (by have := cert_4_5_bound93; have hn : cert_4_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_6_bound93 : cert_4_6.bound ≤ 93 := by decide +kernel
theorem root94_4_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 38 c :=
  fun c h => Cert.sound lsqAdj cert_4_6 cert_4_6_check c (by have := cert_4_6_bound93; have hn : cert_4_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_4_7_bound93 : cert_4_7.bound ≤ 93 := by decide +kernel
theorem root94_4_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 39 c :=
  fun c h => Cert.sound lsqAdj cert_4_7 cert_4_7_check c (by have := cert_4_7_bound93; have hn : cert_4_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_0_bound93 : cert_5_0.bound ≤ 93 := by decide +kernel
theorem root94_5_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 40 c :=
  fun c h => Cert.sound lsqAdj cert_5_0 cert_5_0_check c (by have := cert_5_0_bound93; have hn : cert_5_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_1_bound93 : cert_5_1.bound ≤ 93 := by decide +kernel
theorem root94_5_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 41 c :=
  fun c h => Cert.sound lsqAdj cert_5_1 cert_5_1_check c (by have := cert_5_1_bound93; have hn : cert_5_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_2_bound93 : cert_5_2.bound ≤ 93 := by decide +kernel
theorem root94_5_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 42 c :=
  fun c h => Cert.sound lsqAdj cert_5_2 cert_5_2_check c (by have := cert_5_2_bound93; have hn : cert_5_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_3_bound93 : cert_5_3.bound ≤ 93 := by decide +kernel
theorem root94_5_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 43 c :=
  fun c h => Cert.sound lsqAdj cert_5_3 cert_5_3_check c (by have := cert_5_3_bound93; have hn : cert_5_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_4_bound93 : cert_5_4.bound ≤ 93 := by decide +kernel
theorem root94_5_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 44 c :=
  fun c h => Cert.sound lsqAdj cert_5_4 cert_5_4_check c (by have := cert_5_4_bound93; have hn : cert_5_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_5_bound93 : cert_5_5.bound ≤ 93 := by decide +kernel
theorem root94_5_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 45 c :=
  fun c h => Cert.sound lsqAdj cert_5_5 cert_5_5_check c (by have := cert_5_5_bound93; have hn : cert_5_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_6_bound93 : cert_5_6.bound ≤ 93 := by decide +kernel
theorem root94_5_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 46 c :=
  fun c h => Cert.sound lsqAdj cert_5_6 cert_5_6_check c (by have := cert_5_6_bound93; have hn : cert_5_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_5_7_bound93 : cert_5_7.bound ≤ 93 := by decide +kernel
theorem root94_5_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 47 c :=
  fun c h => Cert.sound lsqAdj cert_5_7 cert_5_7_check c (by have := cert_5_7_bound93; have hn : cert_5_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_0_bound93 : cert_6_0.bound ≤ 93 := by decide +kernel
theorem root94_6_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 48 c :=
  fun c h => Cert.sound lsqAdj cert_6_0 cert_6_0_check c (by have := cert_6_0_bound93; have hn : cert_6_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_1_bound93 : cert_6_1.bound ≤ 93 := by decide +kernel
theorem root94_6_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 49 c :=
  fun c h => Cert.sound lsqAdj cert_6_1 cert_6_1_check c (by have := cert_6_1_bound93; have hn : cert_6_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_2_bound93 : cert_6_2.bound ≤ 93 := by decide +kernel
theorem root94_6_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 50 c :=
  fun c h => Cert.sound lsqAdj cert_6_2 cert_6_2_check c (by have := cert_6_2_bound93; have hn : cert_6_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_3_bound93 : cert_6_3.bound ≤ 93 := by decide +kernel
theorem root94_6_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 51 c :=
  fun c h => Cert.sound lsqAdj cert_6_3 cert_6_3_check c (by have := cert_6_3_bound93; have hn : cert_6_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_4_bound93 : cert_6_4.bound ≤ 93 := by decide +kernel
theorem root94_6_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 52 c :=
  fun c h => Cert.sound lsqAdj cert_6_4 cert_6_4_check c (by have := cert_6_4_bound93; have hn : cert_6_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_5_bound93 : cert_6_5.bound ≤ 93 := by decide +kernel
theorem root94_6_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 53 c :=
  fun c h => Cert.sound lsqAdj cert_6_5 cert_6_5_check c (by have := cert_6_5_bound93; have hn : cert_6_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_6_bound93 : cert_6_6.bound ≤ 93 := by decide +kernel
theorem root94_6_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 54 c :=
  fun c h => Cert.sound lsqAdj cert_6_6 cert_6_6_check c (by have := cert_6_6_bound93; have hn : cert_6_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_6_7_bound93 : cert_6_7.bound ≤ 93 := by decide +kernel
theorem root94_6_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 55 c :=
  fun c h => Cert.sound lsqAdj cert_6_7 cert_6_7_check c (by have := cert_6_7_bound93; have hn : cert_6_7.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_0_bound93 : cert_7_0.bound ≤ 93 := by decide +kernel
theorem root94_7_0 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 56 c :=
  fun c h => Cert.sound lsqAdj cert_7_0 cert_7_0_check c (by have := cert_7_0_bound93; have hn : cert_7_0.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_1_bound93 : cert_7_1.bound ≤ 93 := by decide +kernel
theorem root94_7_1 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 57 c :=
  fun c h => Cert.sound lsqAdj cert_7_1 cert_7_1_check c (by have := cert_7_1_bound93; have hn : cert_7_1.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_2_bound93 : cert_7_2.bound ≤ 93 := by decide +kernel
theorem root94_7_2 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 58 c :=
  fun c h => Cert.sound lsqAdj cert_7_2 cert_7_2_check c (by have := cert_7_2_bound93; have hn : cert_7_2.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_3_bound93 : cert_7_3.bound ≤ 93 := by decide +kernel
theorem root94_7_3 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 59 c :=
  fun c h => Cert.sound lsqAdj cert_7_3 cert_7_3_check c (by have := cert_7_3_bound93; have hn : cert_7_3.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_4_bound93 : cert_7_4.bound ≤ 93 := by decide +kernel
theorem root94_7_4 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 60 c :=
  fun c h => Cert.sound lsqAdj cert_7_4 cert_7_4_check c (by have := cert_7_4_bound93; have hn : cert_7_4.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_5_bound93 : cert_7_5.bound ≤ 93 := by decide +kernel
theorem root94_7_5 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 61 c :=
  fun c h => Cert.sound lsqAdj cert_7_5 cert_7_5_check c (by have := cert_7_5_bound93; have hn : cert_7_5.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_6_bound93 : cert_7_6.bound ≤ 93 := by decide +kernel
theorem root94_7_6 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 62 c :=
  fun c h => Cert.sound lsqAdj cert_7_6 cert_7_6_check c (by have := cert_7_6_bound93; have hn : cert_7_6.n = 64 := rfl; rw [hn]; omega)
theorem cert_7_7_bound93 : cert_7_7.bound ≤ 93 := by decide +kernel
theorem root94_7_7 : ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj 63 c :=
  fun c h => Cert.sound lsqAdj cert_7_7 cert_7_7_check c (by have := cert_7_7_bound93; have hn : cert_7_7.n = 64 := rfl; rw [hn]; omega)
/-- **π(L □ L) ≤ 94**: from every root, every configuration of at least 94 pebbles is solvable.
Root (0,0): chunked branch-and-bound certificate (partial-strategy cuts); other roots: WFL certificates. -/
theorem lemke_square_le_94 : ∀ r, r < 64 → ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj r c
  | 0, _ => root_0_0_le_94
  | 1, _ => root94_0_1
  | 2, _ => root94_0_2
  | 3, _ => root94_0_3
  | 4, _ => root94_0_4
  | 5, _ => root94_0_5
  | 6, _ => root94_0_6
  | 7, _ => root94_0_7
  | 8, _ => root94_1_0
  | 9, _ => root94_1_1
  | 10, _ => root94_1_2
  | 11, _ => root94_1_3
  | 12, _ => root94_1_4
  | 13, _ => root94_1_5
  | 14, _ => root94_1_6
  | 15, _ => root94_1_7
  | 16, _ => root94_2_0
  | 17, _ => root94_2_1
  | 18, _ => root94_2_2
  | 19, _ => root94_2_3
  | 20, _ => root94_2_4
  | 21, _ => root94_2_5
  | 22, _ => root94_2_6
  | 23, _ => root94_2_7
  | 24, _ => root94_3_0
  | 25, _ => root94_3_1
  | 26, _ => root94_3_2
  | 27, _ => root94_3_3
  | 28, _ => root94_3_4
  | 29, _ => root94_3_5
  | 30, _ => root94_3_6
  | 31, _ => root94_3_7
  | 32, _ => root94_4_0
  | 33, _ => root94_4_1
  | 34, _ => root94_4_2
  | 35, _ => root94_4_3
  | 36, _ => root94_4_4
  | 37, _ => root94_4_5
  | 38, _ => root94_4_6
  | 39, _ => root94_4_7
  | 40, _ => root94_5_0
  | 41, _ => root94_5_1
  | 42, _ => root94_5_2
  | 43, _ => root94_5_3
  | 44, _ => root94_5_4
  | 45, _ => root94_5_5
  | 46, _ => root94_5_6
  | 47, _ => root94_5_7
  | 48, _ => root94_6_0
  | 49, _ => root94_6_1
  | 50, _ => root94_6_2
  | 51, _ => root94_6_3
  | 52, _ => root94_6_4
  | 53, _ => root94_6_5
  | 54, _ => root94_6_6
  | 55, _ => root94_6_7
  | 56, _ => root94_7_0
  | 57, _ => root94_7_1
  | 58, _ => root94_7_2
  | 59, _ => root94_7_3
  | 60, _ => root94_7_4
  | 61, _ => root94_7_5
  | 62, _ => root94_7_6
  | 63, _ => root94_7_7
  | _ + 64, h => absurd h (by omega)
#print axioms lemke_square_le_94
end Pebbling
