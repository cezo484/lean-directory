import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty hs
    simp only [addLiq, hs, ite_true, removeLiq, Nat.min_self, h0, h1, Nat.zero_add]
    constructor
    · rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · rw [hm]; simp
      · rw [Nat.mul_div_cancel_left _ hm]; exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · rw [hm]; simp
      · rw [Nat.mul_div_cancel_left _ hm]; exact Nat.le_refl _
  · simp only [addLiq, hs, ite_false, removeLiq]
    have hS : 0 < p.shares := Nat.pos_of_ne_zero hs
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (Nat.le_add_left _ _)
    rw [hmin]
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      have : m ≤ a0 * p.shares / p.r0 := by rw [← hm]; exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.div_mul_le_self _ _)
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      have : m ≤ a1 * p.shares / p.r1 := by rw [← hm]; exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.div_mul_le_self _ _)
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      omega
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      omega
