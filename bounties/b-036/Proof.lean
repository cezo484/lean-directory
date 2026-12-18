import AmmMath.TickMath

namespace B036Aux
open AmmMath.TickMath

def cc : Nat → Nat
  | 0 => 0xfffcb933bd6fb800
  | 1 => 0xfff97272373d4000
  | 2 => 0xfff2e50f5f657000
  | 3 => 0xffe5caca7e10f000
  | 4 => 0xffcb9843d60f7000
  | 5 => 0xff973b41fa98e800
  | 6 => 0xff2ea16466c9b000
  | 7 => 0xfe5dee046a9a3800
  | 8 => 0xfcbe86c7900bb000
  | 9 => 0xf987a7253ac65800
  | 10 => 0xf3392b0822bb6000
  | 11 => 0xe7159475a2caf000
  | 12 => 0xd097f3bdfd2f2000
  | 13 => 0xa9f746462d9f8000
  | 14 => 0x70d869a156f31c00
  | 15 => 0x31be135f97ed3200
  | 16 => 0x9aa508b5b85a500
  | 17 => 0x5d6af8dedc582c
  | 18 => 0x2216e584f5fa
  | _ => 2 ^ 64

def genL : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | j, n+1 => (j, cc j) :: genL (j+1) n

theorem factors_eq : FACTORS = genL 1 18 := by decide

def Pd : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | a, j, n+1 => (if a % 2 = 1 then cc j else Q64) * Pd (a/2) (j+1) n

def cp : Nat → Nat → Nat
  | _, 0 => 1
  | j, k+1 => cc j * cp (j+1) k

theorem cc_le : ∀ i, i < 19 → cc i ≤ Q64 := by decide
theorem cp_pos : ∀ k, k < 19 → 0 < cp 0 k := by decide
theorem carry_ok : ∀ k, k < 19 → cc k * Q64 ^ k * 40000 ≤ cp 0 k * Q64 * 39999 := by decide

theorem step_set (r E e S c D : Nat) (hD : 0 < D) (hc : c ≤ D) (h1 : r*S ≤ E)
    (h2 : E ≤ (r+e)*S) :
    (r*c/D)*(D*S) ≤ E*c ∧ E*c ≤ (r*c/D + (e + 1))*(D*S) := by
  have hdm := Nat.div_add_mod (r*c) D
  have hm := Nat.mod_lt (r*c) hD
  have hec := Nat.mul_le_mul_left e hc
  generalize r*c/D = q at *
  generalize r*c%D = m at *
  constructor
  · calc q*(D*S) = (D*q)*S := by rw [Nat.mul_comm D q, Nat.mul_assoc]
      _ ≤ (r*c)*S := Nat.mul_le_mul_right _ (by omega)
      _ = (r*S)*c := by rw [Nat.mul_right_comm]
      _ ≤ E*c := Nat.mul_le_mul_right _ h1
  · have hx : D*q + D + e*D = D*(q + (e+1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm e D]; omega
    calc E*c ≤ ((r+e)*S)*c := Nat.mul_le_mul_right _ h2
      _ = (r*c + e*c)*S := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm r, Nat.mul_right_comm e]
      _ ≤ (D*q + D + e*D)*S := Nat.mul_le_mul_right _ (by omega)
      _ = (q + (e+1))*(D*S) := by rw [hx, Nat.mul_comm D, Nat.mul_assoc]

theorem step_unset (r E e S D : Nat) (h1 : r*S ≤ E) (h2 : E ≤ (r+e)*S) :
    r*(D*S) ≤ E*D ∧ E*D ≤ (r + (e + 1))*(D*S) := by
  constructor
  · calc r*(D*S) = (r*S)*D := by rw [Nat.mul_comm D S, Nat.mul_assoc]
      _ ≤ E*D := Nat.mul_le_mul_right _ h1
  · calc E*D ≤ ((r+e)*S)*D := Nat.mul_le_mul_right _ h2
      _ ≤ ((r+(e+1))*S)*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (r + (e + 1))*(D*S) := by rw [Nat.mul_comm D S, Nat.mul_assoc]

theorem sandwich (a : Nat) : ∀ n j r E e S, j + n ≤ 19 → r*S ≤ E → E ≤ (r+e)*S →
    applyBits a (genL j n) r * (Q64^n * S) ≤ E * Pd (a / 2^j) j n ∧
    E * Pd (a / 2^j) j n ≤ (applyBits a (genL j n) r + (e + n)) * (Q64^n * S) := by
  intro n
  induction n with
  | zero =>
    intro j r E e S _ h1 h2
    simp only [genL, applyBits, Pd, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]
    exact ⟨h1, h2⟩
  | succ n ih =>
    intro j r E e S hj h1 h2
    have hdiv : a / 2^j / 2 = a / 2^(j+1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hbit : a.testBit j = true ↔ a / 2^j % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp
    simp only [genL, applyBits, Pd]
    rw [hdiv, Nat.pow_succ, Nat.mul_assoc (Q64^n), ← Nat.mul_assoc E,
      show e + (n+1) = (e+1) + n by omega]
    by_cases hb : a.testBit j = true
    · rw [if_pos hb, if_pos (hbit.1 hb)]
      obtain ⟨s1, s2⟩ := step_set r E e S (cc j) Q64 (by decide) (cc_le j (by omega)) h1 h2
      exact ih (j+1) (mulShift r (cc j)) (E * cc j) (e+1) (Q64*S) (by omega) s1 s2
    · have hb' : ¬ (a / 2^j % 2 = 1) := fun h => hb (hbit.2 h)
      rw [if_neg hb, if_neg hb']
      obtain ⟨s1, s2⟩ := step_unset r E e S Q64 h1 h2
      exact ih (j+1) r (E * Q64) (e+1) (Q64*S) (by omega) s1 s2

theorem carry : ∀ n j a, a + 1 < 2^n →
    ∃ k, k < n ∧ Pd (a+1) j n * cp j k * Q64 = Pd a j n * cc (j+k) * Q64^k := by
  intro n
  induction n with
  | zero => intro j a h; simp at h
  | succ n ih =>
    intro j a h
    rw [Nat.pow_succ] at h
    by_cases ha : a % 2 = 0
    · refine ⟨0, by omega, ?_⟩
      simp only [Pd, cp, Nat.pow_zero, Nat.add_zero, Nat.mul_one]
      rw [if_pos (by omega : (a+1) % 2 = 1), if_neg (by omega),
        (by omega : (a+1)/2 = a/2)]
      ac_rfl
    · have hlt : a/2 + 1 < 2^n := by omega
      obtain ⟨k', hk', hk⟩ := ih (j+1) (a/2) hlt
      refine ⟨k'+1, by omega, ?_⟩
      simp only [Pd, cp]
      rw [if_neg (by omega : ¬ ((a+1) % 2 = 1)), if_pos (by omega : a % 2 = 1),
        (by omega : (a+1)/2 = a/2 + 1), (by omega : j + (k'+1) = (j+1) + k'), Nat.pow_succ]
      calc Q64 * Pd (a / 2 + 1) (j + 1) n * (cc j * cp (j + 1) k') * Q64
          = (cc j * Q64) * (Pd (a / 2 + 1) (j + 1) n * cp (j + 1) k' * Q64) := by ac_rfl
        _ = (cc j * Q64) * (Pd (a / 2) (j + 1) n * cc (j + 1 + k') * Q64 ^ k') := by rw [hk]
        _ = cc j * Pd (a / 2) (j + 1) n * cc (j + 1 + k') * (Q64 ^ k' * Q64) := by ac_rfl

theorem M_dec (a : Nat) (ha : a < 443636) : Pd (a+1) 0 19 * 40000 ≤ Pd a 0 19 * 39999 := by
  have h19 : (2:Nat)^19 = 524288 := by decide
  obtain ⟨k, hk, h⟩ := carry 19 0 a (by omega)
  rw [Nat.zero_add] at h
  have hck := carry_ok k hk
  have hpos : 0 < cp 0 k * Q64 := Nat.mul_pos (cp_pos k hk) (by decide)
  generalize Pd (a+1) 0 19 = M1 at *
  generalize Pd a 0 19 = M0 at *
  generalize cp 0 k = C at *
  generalize cc k = ck at *
  generalize Q64 ^ k = Qk at *
  generalize Q64 = Q at *
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc M1 * 40000 * (C * Q)
      = (M1 * C * Q) * 40000 := by ac_rfl
    _ = (M0 * ck * Qk) * 40000 := by rw [h]
    _ = M0 * (ck * Qk * 40000) := by ac_rfl
    _ ≤ M0 * (C * Q * 39999) := Nat.mul_le_mul_left _ hck
    _ = M0 * 39999 * (C * Q) := by ac_rfl

theorem ratio_sandwich (a : Nat) :
    ratioAtAbsTick a * Q64^18 ≤ Pd a 0 19 ∧ Pd a 0 19 ≤ (ratioAtAbsTick a + 18) * Q64^18 := by
  have hseed : (if a.testBit 0 then BIT0_FACTOR else Q64) = (if a % 2 = 1 then cc 0 else Q64) := by
    rw [Nat.testBit_zero]; by_cases h : a % 2 = 1 <;> simp [h, cc, BIT0_FACTOR]
  have := sandwich a 18 1 (if a.testBit 0 then BIT0_FACTOR else Q64)
    (if a.testBit 0 then BIT0_FACTOR else Q64) 0 1 (by omega)
    (Nat.le_of_eq (Nat.mul_one _)) (Nat.le_of_eq (by rw [Nat.add_zero, Nat.mul_one]))
  rw [← factors_eq, Nat.mul_one, Nat.zero_add, Nat.pow_one] at this
  have hP : Pd a 0 19 = (if a % 2 = 1 then cc 0 else Q64) * Pd (a/2) 1 18 := by rw [Pd]
  rw [hP, ← hseed]
  exact this

/- copies of the private helper lemmas of AmmMath.TickMath -/
theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

theorem applyBits_ge' (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r r' : Nat) (h : r' ≤ r) : applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono' _ _ _ h
    · exact Nat.le_trans (mulShift_le_self' _ _ hc) h

theorem applyBits_le' (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    simp only [applyBits]
    refine Nat.le_trans (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _) ?_
    split
    · exact mulShift_le_self' _ _ hc
    · exact Nat.le_refl _

theorem ratio_bounds (a : Nat) : 76162531 ≤ ratioAtAbsTick a ∧ ratioAtAbsTick a ≤ Q64 := by
  have hinit : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hinit' : (if a.testBit 0 then BIT0_FACTOR else Q64) ≤ Q64 := by
    split
    · unfold BIT0_FACTOR Q64; omega
    · exact Nat.le_refl _
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  constructor
  · have := applyBits_ge' a FACTORS factors_le' _ _ hinit
    unfold ratioAtAbsTick; omega
  · exact Nat.le_trans (applyBits_le' _ _ factors_le' _) hinit'

theorem ratio_dec (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a+1) + 2 ≤ ratioAtAbsTick a := by
  obtain ⟨s1, _⟩ := ratio_sandwich (a+1)
  obtain ⟨_, s0⟩ := ratio_sandwich a
  have hd := M_dec a ha
  have hlb := (ratio_bounds a).1
  have hX : 0 < Q64^18 := Nat.pow_pos (by decide)
  generalize Q64^18 = X at *
  generalize ratioAtAbsTick (a+1) = r1 at *
  generalize ratioAtAbsTick a = r0 at *
  have e1 : r1*X*40000 ≤ Pd (a+1) 0 19 * 40000 := Nat.mul_le_mul_right _ s1
  have e2 : Pd a 0 19 * 39999 ≤ (r0+18)*X*39999 := Nat.mul_le_mul_right _ s0
  generalize Pd (a+1) 0 19 = M1 at *
  generalize Pd a 0 19 = M0 at *
  have e3 : (r1*40000)*X ≤ ((r0+18)*39999)*X :=
    calc (r1*40000)*X = r1*X*40000 := Nat.mul_right_comm r1 40000 X
      _ ≤ (r0+18)*X*39999 := Nat.le_trans e1 (Nat.le_trans hd e2)
      _ = ((r0+18)*39999)*X := Nat.mul_right_comm (r0+18) X 39999
  have h4 := Nat.le_of_mul_le_mul_right e3 hX
  clear e1 e2 e3 s0 s1 hd
  omega

theorem div_lt (r0 r1 : Nat) (h : r1 + 2 ≤ r0) (h0 : r0 ≤ Q64) (h1 : 0 < r1) :
    U128_MAX / r0 < U128_MAX / r1 := by
  have hq : Q64 = 18446744073709551616 := rfl
  have hu : U128_MAX = 340282366920938463463374607431768211455 := rfl
  rw [hq] at h0
  rw [hu]
  have hr0 : 0 < r0 := by omega
  have hq0r0 := Nat.div_mul_le_self 340282366920938463463374607431768211455 r0
  have hlb : 18446744073709551615 ≤ 340282366920938463463374607431768211455 / r0 := by
    apply (Nat.le_div_iff_mul_le hr0).2
    have := Nat.mul_le_mul_left 18446744073709551615 h0
    omega
  generalize 340282366920938463463374607431768211455 / r0 = q0 at *
  have hm : (q0+1)*(r1+2) ≤ (q0+1)*r0 := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.add_mul q0 1 r0, Nat.one_mul] at hm
  apply (Nat.le_div_iff_mul_le h1).2
  generalize (q0+1)*r1 = P at *
  omega

theorem stepI (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t+1) := by
  unfold MIN_TICK at h1
  unfold MAX_TICK at h2
  by_cases ht : t < 0
  · unfold sqrtPriceAtTick
    rw [if_neg (by omega), if_neg (by omega), (by omega : t.natAbs = (t+1).natAbs + 1)]
    have := ratio_dec (t+1).natAbs (by omega)
    omega
  · by_cases h0 : t = 0
    · subst h0; decide
    · unfold sqrtPriceAtTick
      rw [if_pos (by omega), if_pos (by omega), (by omega : (t+1).natAbs = t.natAbs + 1)]
      exact div_lt _ _ (ratio_dec t.natAbs (by omega)) (ratio_bounds _).2
        (by have := (ratio_bounds (t.natAbs + 1)).1; omega)

theorem main (t t' : Int) (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have key : ∀ d : Nat, ∀ s : Int, MIN_TICK ≤ s → s + 1 + (d : Int) ≤ MAX_TICK →
      sqrtPriceAtTick s < sqrtPriceAtTick (s + 1 + (d : Int)) := by
    intro d
    induction d with
    | zero =>
      intro s hs hm
      rw [(by omega : s + 1 + ((0:Nat):Int) = s + 1)]
      exact stepI s hs (by omega)
    | succ d ih =>
      intro s hs hm
      have a1 := ih s hs (by omega)
      have a2 := stepI (s + 1 + (d:Int)) (by unfold MIN_TICK at *; omega) (by omega)
      rw [(by omega : s + 1 + ((d+1:Nat):Int) = s + 1 + (d:Int) + 1)]
      exact Nat.lt_trans a1 a2
  have := key (t' - t - 1).toNat t hlo (by omega)
  rwa [(by omega : t + 1 + ((t' - t - 1).toNat : Int) = t')] at this

end B036Aux

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  exact B036Aux.main t t' hlo hlt hhi
