import LeanGuard

namespace LeanGuard

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, encLE, decLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [h1, h2, ih]
    simp

private theorem takeN_eq {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    constructor
    · simp
    · simp [List.length_take, *]
  · contradiction

private theorem readLE_eq {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, hk, hnr⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnr
  obtain ⟨hbs, hklen⟩ := takeN_eq hk
  constructor
  · rw [hbs, ← hklen, encLE_decLE]
  · rw [← hklen]; exact decLE_lt k

private theorem done_eq {α} {a b : α} {r : Bytes} (h : done a r = some b) : b = a ∧ r = [] := by
  unfold done at h
  split at h
  · injection h with h; exact ⟨h.symm, by assumption⟩
  · contradiction

private theorem done_eq_some {α} {a b : α} {r : Bytes} :
    done a r = some b ↔ b = a ∧ r = [] := by
  constructor
  · exact done_eq
  · rintro ⟨rfl, rfl⟩; rfl

private theorem readLE_eq_some {w : Nat} {bs r : Bytes} {n : Nat} :
    readLE w bs = some (n, r) ↔ bs = encLE w n ++ r ∧ n < 256 ^ w := by
  constructor
  · exact readLE_eq
  · rintro ⟨rfl, hn⟩; exact readLE_encLE w n r hn

private theorem takeN_eq_some {w : Nat} {bs k r : Bytes} :
    takeN w bs = some (k, r) ↔ bs = k ++ r ∧ k.length = w := by
  constructor
  · exact takeN_eq
  · rintro ⟨rfl, hk⟩; rw [← hk]; exact takeN_append k r

private theorem decodeOptKey_eq {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    bs = (match k with | none => [0] | some key => 1 :: key) ++ r ∧
      ∀ key, k = some key → key.length = 32 := by
  unfold decodeOptKey at h
  split at h
  · injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, fun key hk => by contradiction⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨key, r'⟩, hk, hkr⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkr
    obtain ⟨hbs, hklen⟩ := takeN_eq hk
    refine ⟨?_, fun key' hk' => ?_⟩
    · simp [hbs]
    · injection hk' with hk'; rw [← hk']; exact hklen
  · contradiction

open LeanGuard in
theorem decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k <;> simp only [decodeOp] at h
  · unfold decodeSystem at h
    split at h
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists, done_eq_some, readLE_eq_some] at h
      obtain ⟨n, r, ⟨hr, hn⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · contradiction
  · unfold decodeToken at h
    split at h <;>
      try simp only [bind, Option.bind_eq_some_iff, Prod.exists, done_eq_some, readLE_eq_some] at h
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · obtain ⟨a, r, ⟨hr, ha⟩, d', r2, ⟨hr2, hd⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr, hr2]
      omega
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · obtain ⟨a, r, ⟨hr, ha⟩, d', r2, ⟨hr2, hd⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr, hr2]
      omega
    · obtain ⟨t, r, ⟨hr, ht⟩, key, r2, hkey, rfl, rfl⟩ := h
      obtain ⟨hbs, hklen⟩ := decodeOptKey_eq hkey
      cases key with
      | none => refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr, hbs] <;> omega
      | some key =>
        have hk := hklen key rfl
        refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr, hbs, hk] <;> omega
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · obtain ⟨a, r, ⟨hr, ha⟩, d', r2, ⟨hr2, hd⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr, hr2]
      omega
    · contradiction
  · unfold decodeComputeBudget at h
    split at h <;>
      try simp only [bind, Option.bind_eq_some_iff, Prod.exists, done_eq_some, readLE_eq_some] at h
    · obtain ⟨u, r, ⟨hr, hu⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · obtain ⟨p, r, ⟨hr, hp⟩, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hr]
      omega
    · contradiction
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he <;>
      try simp only [bind, Option.bind_eq_some_iff, Prod.exists, done_eq_some, readLE_eq_some,
        takeN_eq_some] at he
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := he
      exact ⟨rfl, ha, by simp [encodeOp, hr]⟩
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := he
      exact ⟨rfl, ha, by simp [encodeOp, hr]⟩
    · obtain ⟨ph, r, ⟨hr1, hph⟩, pay, r2, ⟨hr2, hpay⟩, salt, r3, ⟨hr3, hsalt⟩,
        n, r4, ⟨hr4, hn⟩, pr, r5, ⟨hr5, hpr⟩, pv, r6, ⟨hr6, hpv⟩, rfl, rfl⟩ := he
      refine ⟨rfl, ⟨hph, hpay, hsalt, ?_, hpv⟩, ?_⟩
      · rw [hpr]; omega
      · simp [encodeOp, hr1, hr2, hr3, hr4, hr5, hr6, hpr]
    · injection he with he; subst he
      exact ⟨rfl, trivial, rfl⟩
    · injection he with he; subst he
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨a, r, ⟨hr, ha⟩, rfl, rfl⟩ := he
      exact ⟨rfl, ha, by simp [encodeOp, hr]⟩
    · contradiction
  · unfold decodeAta at h
    split at h
    · injection h with h; subst h
      exact ⟨rfl, trivial, rfl⟩
    · contradiction
  · injection h with h; subst h
    exact ⟨rfl, trivial, rfl⟩

end LeanGuard
