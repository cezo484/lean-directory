import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hRange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hp⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have key : ∀ (m : Mem) (a v : Nat),
      readByWidth (writeByWidth m a (v % 2 ^ (w.bytes * 8)) w) a w = v % 2 ^ (w.bytes * 8) := by
    intro m a v
    cases w with
    | byte =>
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
    | half =>
      simp only [readByWidth, writeByWidth, Width.bytes]
      unfold readU16
      show (writeU16 m a (v % 2 ^ (2 * 8))).read a % 256 +
          (writeU16 m a (v % 2 ^ (2 * 8))).read (a + 1) % 256 * 0x100 = v % 2 ^ (2 * 8)
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    | word =>
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
    | dword =>
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
  simp only [step, writable, if_true, sameAddr, hRange]
  rw [RegFile.get_set_self _ _ _ notFp]
  exact key _ _ _
