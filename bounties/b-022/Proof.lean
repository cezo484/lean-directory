import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Generic read-over-write for disjoint words, phrased over `Nat`.
  have RD : ∀ (st : SvmState) (a b v : UInt64),
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro st a b v hd ha hb
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have ha8 : (a + 8).toNat = a.toNat + 8 := by
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    have hb8 : (b + 8).toNat = b.toNat + 8 := by
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    apply SvmState.readU64_writeU64_disjoint
    · rcases hd with h1 | h1
      · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [ha8]; exact h1))
      · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hb8]; exact h1))
    · exact UInt64.le_iff_toNat_le.mpr (by rw [hmax]; omega)
    · exact UInt64.le_iff_toNat_le.mpr (by rw [hmax]; omega)
  -- Arithmetic facts about the addresses.
  have hTmax : target.toNat ≤ 2 ^ 64 - 256 := by
    have := UInt64.le_iff_toNat_le.mp htgt
    have hm : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hRmax : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp hrec
    have hm : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have addT : ∀ c : UInt64, c.toNat < 256 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := addT _ (by decide)
  have e80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := addT _ (by decide)
  have e88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := addT _ (by decide)
  have e40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := addT _ (by decide)
  have addO : ∀ c : UInt64, c.toNat < 64 →
      (target + ABI.accOwnerOffset + c).toNat = target.toNat + 40 + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, e40, Nat.mod_eq_of_lt (by omega)]
  have e48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := addO _ (by decide)
  have e56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := addO _ (by decide)
  have e64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := addO _ (by decide)
  have hdN : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hr8 : (recipient + ABI.accLamportsOffset + 8).toNat =
        (recipient + ABI.accLamportsOffset).toNat + 8 := by
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    have ht8 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
      rw [UInt64.toNat_add, h8, e88, Nat.mod_eq_of_lt (by omega)]
    rcases hdisj with h1 | h1
    · left; have := UInt64.le_iff_toNat_le.mp h1; rw [hr8, e40] at this; exact this
    · right; have := UInt64.le_iff_toNat_le.mp h1; rw [ht8] at this; exact this
  -- Run the program.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, _⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, _⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hadd] at h
            dsimp only at h
            rw [hspec.2.2.2] at h
            rw [hspec.2.1] at h
            simp only [LeanSVM.AccountView.setLamports, LeanSVM.rawStoreU64,
              LeanSVM.AccountView.dataLen, LeanSVM.rawLoadU64, LeanSVM.AccountView.dataPtr,
              LeanSVM.AccountView.ownerPtr] at h
            have key : ∀ s3 : SvmState,
                s3.readU64 (recipient + ABI.accLamportsOffset) =
                  s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) →
                s3.readU64 (target + ABI.accLamportsOffset) = 0 →
                s' = ((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
                  (target + ABI.accOwnerOffset) 0).writeU64 (target + ABI.accOwnerOffset + 8) 0).writeU64
                  (target + ABI.accOwnerOffset + 16) 0).writeU64 (target + ABI.accOwnerOffset + 24) 0 →
                (s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
                s'.readU64 (recipient + ABI.accLamportsOffset) =
                  s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
                s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
                ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0) := by
              intro s3 h3r h3t hs'
              subst hs'
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [RD, RD, RD, RD, RD]
                all_goals first | exact h3t | omega
              · rw [RD, RD, RD, RD, RD]
                all_goals first | exact h3r | omega
              · rw [RD, RD, RD, RD, SvmState.readU64_writeU64_same]
                all_goals omega
              · intro k hk
                have hk' : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have ek := addO k (by omega)
                rcases (show k.toNat < 8 ∨ (8 ≤ k.toNat ∧ k.toNat < 16) ∨
                    (16 ≤ k.toNat ∧ k.toNat < 24) ∨ (24 ≤ k.toNat ∧ k.toNat < 32) by omega)
                  with hc | hc | hc | hc
                · rw [CPI.mem_writeU64_outside_nat, CPI.mem_writeU64_outside_nat,
                    CPI.mem_writeU64_outside_nat, CPI.mem_writeU64_zero_inside]
                  all_goals omega
                · rw [CPI.mem_writeU64_outside_nat, CPI.mem_writeU64_outside_nat,
                    CPI.mem_writeU64_zero_inside]
                  all_goals omega
                · rw [CPI.mem_writeU64_outside_nat, CPI.mem_writeU64_zero_inside]
                  all_goals omega
                · rw [CPI.mem_writeU64_zero_inside]
                  all_goals omega
            have hs2r : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset))).readU64
                (recipient + ABI.accLamportsOffset) =
                s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) :=
              SvmState.readU64_writeU64_same _ _ _
            have hs2t : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset))).readU64
                (target + ABI.accLamportsOffset) = 0 := by
              rw [RD, SvmState.readU64_writeU64_same]
              all_goals omega
            split at h
            · injection h with _ h
              refine key _ ?_ ?_ h.symm
              · rw [RD]; exact hs2r
                all_goals omega
              · rw [RD]; exact hs2t
                all_goals omega
            · injection h with _ h
              exact key _ hs2r hs2t h.symm
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
