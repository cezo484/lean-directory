import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have hite : ∀ {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) (st : SvmState),
      (if c then f else g) st = if c then f st else g st := by
    intros; split <;> rfl
  have hb_ite : ∀ {α β : Type} (c : Prop) [Decidable c] (m1 m2 : SolanaM α) (g : α → SolanaM β),
      SolanaM.bind (if c then m1 else m2) g = if c then SolanaM.bind m1 g else SolanaM.bind m2 g := by
    intros; split <;> rfl
  have hb_pure : ∀ {α β : Type} (x : α) (g : α → SolanaM β), SolanaM.bind (SolanaM.pure x) g = g x := by
    intros; rfl
  have hb_fail : ∀ {α β : Type} (e : UInt64) (g : α → SolanaM β),
      SolanaM.bind (SolanaM.fail e) g = SolanaM.fail e := by
    intros; rfl
  have hb_assoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      SolanaM.bind (SolanaM.bind m f) g = SolanaM.bind m (fun x => SolanaM.bind (f x) g) := by
    intro _ _ _ m f g; funext st; simp only [SolanaM.bind]; cases m st <;> rfl
  have hb_ld8 : ∀ {β : Type} (q : UInt64) (g : UInt8 → SolanaM β),
      SolanaM.bind (rawLoadU8 q) g = fun st => g (st.readU8 q) st := by
    intros; rfl
  have hb_ld64 : ∀ {β : Type} (q : UInt64) (g : UInt64 → SolanaM β),
      SolanaM.bind (rawLoadU64 q) g = fun st => g (st.readU64 q) st := by
    intros; rfl
  simp only [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, bind, pure, SolanaM.require, loadU8, loadU64,
    hb_ite, hb_pure, hb_fail, hb_assoc] at h
  have key : ∀ x : UInt8, x = 0 ∨ x = 1 ∨ (x ≠ 0 ∧ x ≠ 1) := by
    intro x; by_cases h0 : x = 0
    · exact Or.inl h0
    · by_cases h1 : x = 1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  by_cases hl : ¬ 1 ≤ len
  · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  by_cases t0 : s.readU8 p = 0
  · by_cases e : len = 73
    · subst e
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
    · have e' : ¬ (73 : UInt64) = len := fun q => e q.symm
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  by_cases t1 : s.readU8 p = 1
  · by_cases e : len = 65
    · subst e
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
    · have e' : ¬ (65 : UInt64) = len := fun q => e q.symm
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  by_cases t2 : s.readU8 p = 2
  · rcases key (s.readU8 (p + 33)) with f1 | f1 | ⟨f1a, f1b⟩
    · rcases key (s.readU8 (p + 34)) with f2 | f2 | ⟨f2a, f2b⟩
      · rcases key (s.readU8 (p + 35)) with f3 | f3 | ⟨f3a, f3b⟩
        · by_cases e : len = 36
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (36 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · by_cases e : len = 68
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (68 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      · rcases key (s.readU8 (p + 43)) with f3 | f3 | ⟨f3a, f3b⟩
        · by_cases e : len = 44
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (44 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · by_cases e : len = 76
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (76 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
    · rcases key (s.readU8 (p + 42)) with f2 | f2 | ⟨f2a, f2b⟩
      · rcases key (s.readU8 (p + 43)) with f3 | f3 | ⟨f3a, f3b⟩
        · by_cases e : len = 44
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (44 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · by_cases e : len = 76
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (76 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      · rcases key (s.readU8 (p + 51)) with f3 | f3 | ⟨f3a, f3b⟩
        · by_cases e : len = 52
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (52 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · by_cases e : len = 84
          · subst e
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
            (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
          · have e' : ¬ (84 : UInt64) = len := fun q => e q.symm
            simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
        · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
    · simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  by_cases t3 : s.readU8 p = 3
  · by_cases e : len = 899
    · subst e
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
    · have e' : ¬ (899 : UInt64) = len := fun q => e q.symm
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  by_cases t4 : s.readU8 p = 4
  · by_cases e : len = 2
    · subst e
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
      (first | (obtain ⟨rfl, -⟩ := h) | (obtain ⟨-, rfl, -⟩ := h) | (obtain rfl := h) | skip) <;> simp [UInt64.add_assoc, *]
    · have e' : ¬ (2 : UInt64) = len := fun q => e q.symm
      simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
  simp [hb_ld8, hb_ld64, hite, SolanaM.pure, SolanaM.fail, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN, *] at h
