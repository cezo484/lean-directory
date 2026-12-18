import FoundraSpendQuota

namespace Foundra.SpendQuota.FrameB013

open LeanSVM LeanSVM.Verify

/-- `a` lies outside the 72-byte span starting at `B`. -/
def Out (B a : UInt64) : Prop := a.toNat < B.toNat ∨ B.toNat + 72 ≤ a.toNat

/-- Every byte outside the span is unchanged from `s` to `s'`. -/
def Inv (B : UInt64) (s s' : SvmState) : Prop := ∀ a, Out B a → s'.mem a = s.mem a

/-- Every run of `m` (successful or not) only touches bytes inside the span;
    successful runs also satisfy `Q` on their value. -/
def Safe {α : Type} (B : UInt64) (m : SolanaM α) (Q : α → Prop) : Prop :=
  ∀ s, match m s with
    | .ok a s' => Q a ∧ Inv B s s'
    | .err _ s' => Inv B s s'

theorem inv_refl {B : UInt64} {s : SvmState} : Inv B s s := fun _ _ => rfl

theorem inv_trans {B : UInt64} {s1 s2 s3 : SvmState} (h1 : Inv B s1 s2) (h2 : Inv B s2 s3) :
    Inv B s1 s3 := fun a ha => (h2 a ha).trans (h1 a ha)

theorem safe_bind {α β : Type} {B : UInt64} {m : SolanaM α} {f : α → SolanaM β}
    {Q : α → Prop} {R : β → Prop}
    (hm : Safe B m Q) (hf : ∀ a, Q a → Safe B (f a) R) : Safe B (m >>= f) R := by
  intro s
  have h := hm s
  show (match SolanaM.bind m f s with
    | .ok a s' => R a ∧ Inv B s s'
    | .err _ s' => Inv B s s')
  unfold SolanaM.bind
  cases hms : m s with
  | ok a s1 =>
    rw [hms] at h
    obtain ⟨hq, hi⟩ := h
    have h2 := hf a hq s1
    dsimp only
    cases hfs : f a s1 with
    | ok b s2 => rw [hfs] at h2; exact ⟨h2.1, inv_trans hi h2.2⟩
    | err c s2 => rw [hfs] at h2; exact inv_trans hi h2
  | err c s1 => rw [hms] at h; exact h

theorem safe_pure {α : Type} {B : UInt64} {Q : α → Prop} (a : α) (hq : Q a) :
    Safe B (Pure.pure a : SolanaM α) Q := fun _ => ⟨hq, inv_refl⟩

theorem safe_spure {α : Type} {B : UInt64} {Q : α → Prop} (a : α) (hq : Q a) :
    Safe B (SolanaM.pure a) Q := fun _ => ⟨hq, inv_refl⟩

theorem safe_fail {α : Type} {B : UInt64} {Q : α → Prop} (c : UInt64) :
    Safe B (SolanaM.fail c : SolanaM α) Q := fun _ => inv_refl

theorem safe_require {B : UInt64} (b : Bool) (c : UInt64) :
    Safe B (SolanaM.require b c) (fun _ => True) := by
  unfold SolanaM.require
  cases b
  · exact safe_fail c
  · exact safe_spure () trivial

theorem safe_ite {α : Type} {B : UInt64} {Q : α → Prop} {c : Prop} [Decidable c]
    {t e : SolanaM α} (ht : Safe B t Q) (he : Safe B e Q) : Safe B (if c then t else e) Q := by
  split
  · exact ht
  · exact he

theorem safe_load8 {B : UInt64} (p : Ptr) : Safe B (rawLoadU8 p) (fun _ => True) :=
  fun _ => ⟨trivial, inv_refl⟩

theorem safe_load64 {B : UInt64} (p : Ptr) : Safe B (rawLoadU64 p) (fun _ => True) :=
  fun _ => ⟨trivial, inv_refl⟩

theorem safe_of_pure {α : Type} {B : UInt64} {m : SolanaM α}
    (h : ∀ s, ∃ a, m s = .ok a s) : Safe B m (fun _ => True) := by
  intro s
  obtain ⟨a, ha⟩ := h s
  rw [ha]
  exact ⟨trivial, inv_refl⟩

theorem safe_weaken {α : Type} {B : UInt64} {m : SolanaM α} {Q : α → Prop}
    (h : Safe B m Q) : Safe B m (fun _ => True) := by
  intro s
  have hs := h s
  revert hs
  cases m s with
  | ok a s' => exact fun hs => ⟨trivial, hs.2⟩
  | err c s' => exact id

theorem safe_store64 {B : UInt64} (fits : B.toNat + 72 ≤ 2 ^ 64) (o v : UInt64)
    (ho : o.toNat + 8 ≤ 72) : Safe B (rawStoreU64 (B + o) v) (fun _ => True) := by
  intro s
  refine ⟨trivial, ?_⟩
  intro a ha
  have hp : (B + o).toNat = B.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  show (s.writeU64 (B + o) v).mem a = s.mem a
  apply mem_writeU64_outside_span s (B + o) a v (by omega)
  intro hin
  unfold inSpan at hin
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold Out at ha
  omega

theorem safe_skip_aux {B : UInt64} : ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
    Safe B (Input.skipAccounts c r) (fun _ => True) := by
  intro n
  induction n with
  | zero =>
    intro r c hr s
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure]
    exact ⟨trivial, inv_refl⟩
  | succ k ih =>
    intro r c hr s
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    have hr1 : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le]
      · have : (1 : UInt64).toNat = 1 := rfl
        omega
      · exact UInt64.le_iff_toNat_le.mpr (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind, AccountView.nextCursor_exact]
    exact ih (r - 1) _ hr1 s

theorem safe_skip {B : UInt64} (c : Ptr) (r : UInt64) :
    Safe B (Input.skipAccounts c r) (fun _ => True) :=
  safe_skip_aux r.toNat r c rfl

theorem safe_nextCursor {B : UInt64} (acc : AccountView) :
    Safe B (AccountView.nextCursor acc) (fun _ => True) :=
  safe_of_pure fun s => ⟨_, AccountView.nextCursor_exact acc s⟩

theorem safe_pubkeyEq {B : UInt64} (p1 p2 : Ptr) :
    Safe B (pubkeyEq p1 p2) (fun _ => True) :=
  safe_of_pure fun s => ⟨_, (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩⟩

theorem safe_parse2 (input : Ptr) (B : UInt64) :
    Safe B (Input.parse2 input) (fun r => r.1 = Input.firstAccount input) := by
  unfold Input.parse2 Input.numAccounts
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_nextCursor _) fun _ _ => ?_
  refine safe_bind (safe_nextCursor _) fun _ _ => ?_
  refine safe_bind (safe_skip _ _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  exact safe_pure _ rfl

theorem safe_reserve {B : UInt64} (a b c d e f : UInt64) :
    Safe B (reserve a b c d e f) (fun _ => True) := by
  unfold reserve
  dsimp only
  repeat' first
    | exact safe_fail _
    | exact safe_spure _ trivial
    | apply safe_ite

theorem safe_writeData {B : UInt64} (fits : B.toNat + 72 ≤ 2 ^ 64) (quota : AccountView)
    (hq : AccountView.dataPtr quota = B) (off v : UInt64) (ho : off.toNat + 8 ≤ 72) :
    Safe B (AccountView.writeDataU64 quota off v) (fun _ => True) := by
  unfold AccountView.writeDataU64
  have : quota + (ABI.accDataOffset + off) = B + off := by
    rw [← hq, ← UInt64.add_assoc]; rfl
  rw [this]
  exact safe_store64 fits off v ho

theorem safe_pubkeyCopy {B : UInt64} (fits : B.toNat + 72 ≤ 2 ^ 64) (src : Ptr) :
    Safe B (pubkeyCopy (B + authorityOffset) src) (fun _ => True) := by
  unfold pubkeyCopy
  have e1 : B + authorityOffset + 8 = B + 16 := by rw [UInt64.add_assoc]; rfl
  have e2 : B + authorityOffset + 16 = B + 24 := by rw [UInt64.add_assoc]; rfl
  have e3 : B + authorityOffset + 24 = B + 32 := by rw [UInt64.add_assoc]; rfl
  rw [e1, e2, e3]
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_store64 fits _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_store64 fits _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_store64 fits _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  exact safe_store64 fits _ _ (by decide)

theorem safe_initialize {B : UInt64} (fits : B.toNat + 72 ≤ 2 ^ 64) (quota authority : AccountView)
    (hq : AccountView.dataPtr quota = B) (x y : UInt64) :
    Safe B (initializeQuota quota authority x y) (fun _ => True) := by
  unfold initializeQuota AccountView.requireSigner AccountView.isSigner AccountView.readDataU64
  refine safe_bind (safe_bind (safe_bind (safe_load8 _) fun _ _ => safe_pure (Q := fun _ => True) _ trivial)
    fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (Q := fun _ => True) ?_ fun _ _ => ?_
  · rw [hq]; exact safe_pubkeyCopy fits _
  refine safe_bind (safe_writeData fits quota hq _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_writeData fits quota hq _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_writeData fits quota hq _ _ (by decide)) fun _ _ => ?_
  refine safe_bind (safe_writeData fits quota hq _ _ (by decide)) fun _ _ => ?_
  exact safe_writeData fits quota hq _ _ (by decide)

theorem safe_reserveQuota {B : UInt64} (fits : B.toNat + 72 ≤ 2 ^ 64) (quota authority : AccountView)
    (hq : AccountView.dataPtr quota = B) (x y : UInt64) :
    Safe B (reserveQuota quota authority x y) (fun _ => True) := by
  unfold reserveQuota AccountView.readDataU64 requireKeyEq
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_pubkeyEq _ _) fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_reserve _ _ _ _ _ _) fun r _ => ?_
  obtain ⟨total, following⟩ := r
  dsimp only
  refine safe_bind (safe_writeData fits quota hq _ _ (by decide)) fun _ _ => ?_
  exact safe_writeData fits quota hq _ _ (by decide)

theorem safe_entrypoint (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    Safe (AccountView.dataPtr (Input.firstAccount input)) (entrypoint input) (fun _ => True) := by
  unfold entrypoint
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_parse2 input _) fun r hr => ?_
  obtain ⟨quota, authority, ix, programId⟩ := r
  dsimp only at hr
  subst hr
  dsimp only
  unfold AccountView.requireNonDup AccountView.requireWritable AccountView.isWritable
    AccountView.requireSigner AccountView.isSigner requireKeyEq AccountView.dataLen loadU64
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_load8 _) fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_load8 _) fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_bind (safe_load8 _) fun _ _ => safe_pure (Q := fun _ => True) _ trivial)
    fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_bind (safe_load8 _) fun _ _ => safe_pure (Q := fun _ => True) _ trivial)
    fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_bind (safe_pubkeyEq _ _) fun _ _ => safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_require _ _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_bind (safe_load64 _) fun _ _ => ?_
  refine safe_ite (safe_initialize fits _ _ rfl _ _) (safe_ite (safe_reserveQuota fits _ _ rfl _ _) ?_)
  exact safe_fail _

end Foundra.SpendQuota.FrameB013

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have h := Foundra.SpendQuota.FrameB013.safe_entrypoint input fits state
  unfold SolanaM.runEntry at accepted
  revert h accepted
  cases entrypoint input state with
  | ok u s' =>
    intro accepted h
    cases accepted
    exact h.2 addr outside
  | err c s' =>
    intro accepted h
    cases accepted
    exact h addr outside
