import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨next, hnext⟩ : ∃ next, AccountView.nextCursor authority state = .ok next state :=
    ⟨_, (nextCursor_ok_iff authority _ state state).mpr ⟨rfl, rfl⟩⟩
  have hskip : Input.skipAccounts next 0 state = .ok next state := by
    unfold Input.skipAccounts; rfl
  have hpk : ∀ p1 p2 : Ptr, pubkeyEq p1 p2 state =
      .ok (decide (readPubkey state p1 = readPubkey state p2)) state :=
    fun p1 p2 => (pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩
  simp only [SolanaM.runEntry, entrypoint, Input.numAccounts, Input.parse2, AccountView.requireNonDup,
    AccountView.requireWritable, AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
    requireKeyEq, AccountView.dataLen, loadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    SolanaM.require, rawLoadU8, rawLoadU64] at accepted
  by_cases hc : state.readU64 input = 2
  case neg =>
    simp [hc, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  simp [hc, second, hnext, hskip, hpk, SolanaM.fail, SolanaM.pure] at accepted
  by_cases h1 : state.readU64 next = 24
  case neg =>
    simp [h1, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  by_cases h2 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
  case neg =>
    simp [h1, h2, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  by_cases h3 : state.readU8 authority = ABI.nonDupMarker
  case neg =>
    simp [h1, h2, h3, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  by_cases h4 : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
  case pos =>
    simp [h1, h2, h3, h4, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  by_cases hs : state.readU8 (authority + ABI.accIsSignerOffset) = 0
  case pos =>
    simp [h1, h2, h3, h4, hs, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  refine ⟨hs, ?_⟩
  apply Classical.byContradiction; intro hk
  by_cases h5 : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
      readPubkey state (next + 8 + 24)
  case neg =>
    simp [h1, h2, h3, h4, hs, h5, hpk, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  by_cases h6 : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
  case neg =>
    simp [h1, h2, h3, h4, hs, h5, h6, hpk, SolanaM.fail, SolanaM.pure] at accepted
    exact absurd accepted.1 (by decide)
  simp [h1, h2, h3, h4, hs, h5, h6, hpk, SolanaM.fail, SolanaM.pure] at accepted
  have initialized' : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
  have hk' : ¬ readPubkey state (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := hk
  by_cases o1 : state.readU64 (next + 8) = 1
  case pos =>
    simp only [o1, ite_true] at accepted
    have rej := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
      (state.readU64 (next + 8 + 8)) (state.readU64 (next + 8 + 16)) state (by rw [initialized]; decide)
    simp only [SolanaM.runEntry] at rej
    revert accepted rej
    cases initializeQuota (Input.firstAccount input) authority (state.readU64 (next + 8 + 8))
      (state.readU64 (next + 8 + 16)) state with
    | ok u st => intro _ h; exact absurd rfl h.1
    | err c st =>
      simp only [SvmStep.err.injEq, Prod.mk.injEq]
      intro h hr; exact absurd h.1 hr.1
  by_cases o2 : state.readU64 (next + 8) = 2
  case pos =>
    have hr : ∀ a b, reserveQuota (Input.firstAccount input) authority a b state =
        .err Err.incorrectProgramId state := by
      intro a b
      simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized', hpk, hk']
    simp only [o2, ite_true] at accepted
    rw [if_neg (by decide), hr] at accepted
    simp at accepted
    exact absurd accepted.1 (by decide)
  simp [o1, o2, SolanaM.fail] at accepted
  exact absurd accepted.1 (by decide)
