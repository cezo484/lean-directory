import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

private theorem step_lastReset_mono (sl sl' : SpendingLimit) (a t : Nat)
    (h : spendingLimitUse sl a t = .ok sl') : sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      simp only
      omega
  · split at h
    · cases h
    · cases h
      simp only
      omega

private theorem fold_lastReset_mono :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset := by
  intro uses
  induction uses with
  | nil =>
      intro sl sl' h
      simp only [List.foldlM_nil] at h
      injection h with h
      subst h
      omega
  | cons u rest ih =>
      intro sl sl' h
      simp only [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          change Except.error e = Except.ok sl' at h
          cases h
      | ok sl1 =>
          have h' : rest.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl1 = .ok sl' := by
            rw [hstep] at h
            exact h
          exact Nat.le_trans (step_lastReset_mono sl sl1 u.1 u.2 hstep) (ih sl1 sl' h')

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil => simp
  | cons u rest ih =>
      simp only [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          change Except.error e = Except.ok sl' at h
          cases h
      | ok sl1 =>
          have h' : rest.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl1 = .ok sl' := by
            rw [hstep] at h
            exact h
          have hmono := fold_lastReset_mono rest sl1 sl' h'
          have hstepmono := step_lastReset_mono sl sl1 u.1 u.2 hstep
          have h1same : sl1.lastReset = sl.lastReset := by omega
          have hspend : u.1 ≤ sl.remainingAmount ∧
              sl1.remainingAmount = sl.remainingAmount - u.1 := by
            unfold spendingLimitUse at hstep
            dsimp only at hstep
            by_cases hcond : (sl.periodSeconds > 0 && u.2 > sl.lastReset &&
                u.2 - sl.lastReset > sl.periodSeconds) = true
            · rw [if_pos hcond] at hstep
              by_cases hgt : u.1 > sl.amount
              · rw [if_pos hgt] at hstep
                cases hstep
              · rw [if_neg hgt] at hstep
                injection hstep with hstep
                have hc : sl.periodSeconds > 0 ∧ u.2 > sl.lastReset ∧
                    u.2 - sl.lastReset > sl.periodSeconds := by
                  simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcond
                have hpos : 0 < (u.2 - sl.lastReset) / sl.periodSeconds :=
                  Nat.div_pos (by omega) hc.1
                have hmul : 0 < (u.2 - sl.lastReset) / sl.periodSeconds *
                    sl.periodSeconds := Nat.mul_pos hpos hc.1
                have hlast := congrArg SpendingLimit.lastReset hstep
                simp only at hlast
                omega
            · rw [if_neg hcond] at hstep
              by_cases hgt : u.1 > sl.remainingAmount
              · rw [if_pos hgt] at hstep
                cases hstep
              · rw [if_neg hgt] at hstep
                injection hstep with hstep
                have hrem := congrArg SpendingLimit.remainingAmount hstep
                simp only at hrem
                constructor <;> omega
          have hrest := ih (sl := sl1) h' (by omega)
          simp only [List.map_cons, List.sum_cons]
          omega
