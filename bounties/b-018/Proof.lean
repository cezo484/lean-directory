import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  let Inv : Proposal → Prop := fun q =>
    q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length)
  have hstepA : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      Inv q → proposalApprove ms q member now = .ok q' → Inv q' := by
    intro q q' member now hI h
    obtain ⟨hA, hR, hD, hP, _⟩ := hI
    obtain ⟨hA', hR', hD'⟩ :=
      LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
        ms q q' member now hA hR hD h
    have hvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
      ms q q' member now h).2
    refine ⟨hA', hR', hD', ?_, ?_⟩
    · have hmem : ∀ k, k ∈ q'.approved → k = member ∨ k ∈ q.approved := by
        intro k hk
        unfold proposalApprove at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).1 hk
        | _ => rw [hst] at h; cases h
      intro k hk
      rcases hmem k hk with rfl | hk'
      · exact hvote
      · exact hP k hk'
    · intro t ht
      exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
        ms q q' member now t h ht
  have hstepR : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      Inv q → proposalReject ms q member now = .ok q' → Inv q' := by
    intro q q' member now hI h
    obtain ⟨hA, hR, hD, hP, _⟩ := hI
    obtain ⟨hA', hR', hD'⟩ :=
      LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
        ms q q' member now hA hR hD h
    refine ⟨hA', hR', hD', ?_⟩
    unfold proposalReject at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active s =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        refine ⟨?_, ?_⟩
        · intro k hk
          exact hP k (LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk)
        · intro t ht
          dsimp only at ht
          split at ht
          · cases ht
          · cases ht
    | _ => rw [hst] at h; cases h
  have hfold : ∀ (vs : List (Bool × Pubkey × Int)) (q : Proposal), Inv q →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok p → Inv p := by
    intro vs
    induction vs with
    | nil =>
        intro q hq h
        simp only [List.foldlM_nil] at h
        cases h
        exact hq
    | cons v vs ih =>
        intro q hq h
        rw [List.foldlM_cons] at h
        cases hv : (if v.1 then proposalApprove ms q v.2.1 v.2.2
            else proposalReject ms q v.2.1 v.2.2) with
        | error e =>
            rw [hv] at h; cases h
        | ok q' =>
            rw [hv] at h
            apply ih q' _ h
            cases hb : v.1
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv
              exact hstepR q q' _ _ hq hv
            · simp only [hb, ↓reduceIte] at hv
              exact hstepA q q' _ _ hq hv
  have h0 : Inv p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨List.nodup_nil, List.nodup_nil, ?_, ?_, ?_⟩
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro t ht; cases ht
  obtain ⟨hA, -, -, hP, hT⟩ := hfold votes p0 h0 hrun
  exact ⟨hA, hP, hT ts happ⟩
