import OMAReductions.R_oeis_a271620_R1

/-! Ho's Theorem 2: positions with two equal piles and even `v_2` spread have Grundy value `0`. -/

open OMA.S_oeis_a271620

private def EvenV2 (n : ℕ) : Prop :=
  ∃ k j : ℕ, n = 2 ^ (2 * k) * (2 * j + 1)

private def Z (p : Position) : Prop :=
  ∃ x y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ a s : ℕ, (s = 0 ∨ EvenV2 s) ∧
      ((p x = a ∧ p y = a ∧ p z = a + s) ∨
        (p x = a ∧ p y = a + s ∧ p z = a + s))

private def energy (p : Position) : ℕ :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

private lemma energy_decreases {p q : Position} (h : IsMove p q) : energy q < energy p := by
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := h
  have hpi : p i = q i + k := by omega
  have hlt : p j < q i := by omega
  have hmul : 2 * (k * p j) < 2 * (k * q i) := by
    simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hsq (u v : ℕ) : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by
    simp only [Nat.pow_two]
    have hc : u * v = v * u := Nat.mul_comm u v
    have hadd : (u + v) * (u + v) = u * u + u * v + (v * u + v * v) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hpair_raw : q i ^ 2 + (p j + k) ^ 2 < (q i + k) ^ 2 + p j ^ 2 := by
    rw [hsq, hsq]
    have h1 : q i * k = k * q i := Nat.mul_comm _ _
    have h2 : p j * k = k * p j := Nat.mul_comm _ _
    omega
  have hpair : q i ^ 2 + q j ^ 2 < p i ^ 2 + p j ^ 2 := by
    rwa [← hqj, ← hpi] at hpair_raw
  have heq {l : Fin 3} (hl1 : l ≠ i) (hl2 : l ≠ j) : q l = p l := hrest l hl1 hl2
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [Fin.ext_iff]; omega
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by simp only [Fin.ext_iff]; omega
  rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;> try exact absurd rfl hij
  · have h2 := heq (l := 2) (by decide) (by decide); simp only [energy]; rw [h2]; omega
  · have h1 := heq (l := 1) (by decide) (by decide); simp only [energy]; rw [h1]; omega
  · have h2 := heq (l := 2) (by decide) (by decide); simp only [energy]; rw [h2]; omega
  · have h0 := heq (l := 0) (by decide) (by decide); simp only [energy]; rw [h0]; omega
  · have h1 := heq (l := 1) (by decide) (by decide); simp only [energy]; rw [h1]; omega
  · have h0 := heq (l := 0) (by decide) (by decide); simp only [energy]; rw [h0]; omega

private lemma odd_part (n : ℕ) (hn : 0 < n) : ∃ e j : ℕ, n = 2 ^ e * (2 * j + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 0
    · obtain ⟨e, j, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨e + 1, j, ?_⟩
      calc n = (n / 2) * 2 := by omega
        _ = 2 ^ (e + 1) * (2 * j + 1) := by
          rw [he, pow_succ, Nat.mul_right_comm, Nat.mul_assoc]
    · exact ⟨0, n / 2, by simp; omega⟩

private lemma evenV2_or_half {d : ℕ} (hd : 0 < d) :
    EvenV2 d ∨ (2 ∣ d ∧ EvenV2 (d / 2)) := by
  obtain ⟨e, j, he⟩ := odd_part d hd
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨k, j, by rw [he, ← two_mul]⟩
  · have h2 : d = 2 * (2 ^ (2 * k) * (2 * j + 1)) := by
      rw [he, pow_succ', Nat.mul_assoc]
    exact Or.inr ⟨⟨_, h2⟩, k, j, by rw [h2, Nat.mul_div_right _ (by decide)]⟩

private lemma evenV2_div4 {s m : ℕ} (hs : EvenV2 s) (hsm : s = 2 * m) :
    4 ∣ s ∧ EvenV2 (s / 4) := by
  obtain ⟨k, j, hk⟩ := hs
  cases k with
  | zero =>
    have : 2 * m = 2 * j + 1 := by simpa [hk] using hsm.symm
    omega
  | succ k' =>
    have h4 : s = 4 * (2 ^ (2 * k') * (2 * j + 1)) := by
      rw [hk, show 2 * (k' + 1) = 2 + 2 * k' by omega, pow_add,
        show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_assoc]
    exact ⟨⟨_, h4⟩, k', j, by rw [h4, Nat.mul_div_right _ (by decide)]⟩

private lemma fin3_mem {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Fin 3) :
    w = x ∨ w = y ∨ w = z := by
  simp only [Fin.ext_iff] at hxy hxz hyz ⊢; omega

private def makeMove (q : Position) (i j : Fin 3) (k : ℕ) : Position :=
  fun l => if l = i then q i - k else if l = j then q j + k else q l

private lemma makeMove_isMove {q : Position} {i j : Fin 3} (hij : i ≠ j) {k : ℕ}
    (hk : 0 < k) (hle : q j + 2 * k ≤ q i) : IsMove q (makeMove q i j k) :=
  ⟨i, j, hij, k, hk, hle, by simp [makeMove], by simp [makeMove, hij.symm],
    fun l hi hj => by simp [makeMove, hi, hj]⟩

private lemma respond_low {q : Position} {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a s m : ℕ} (hs : EvenV2 s) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ s)
    (hqx : q x = a) (hqy : q y = a + m) (hqz : q z = a + s - m) :
    ∃ r, IsMove q r ∧ Z r := by
  have step (k : ℕ) (hk : 0 < k) (hle : 2 * k ≤ s - m) :
      IsMove q (makeMove q z x k) ∧
      makeMove q z x k x = a + k ∧ makeMove q z x k y = a + m ∧
      makeMove q z x k z = a + s - m - k :=
    ⟨makeMove_isMove hxz.symm hk (by omega), by simp [makeMove, hxz, hqx],
      by simp [makeMove, hyz, hxy.symm, hqy], by simp [makeMove, hqz]⟩
  by_cases h2m : s = 2 * m
  · obtain ⟨⟨t, ht⟩, hdiv4⟩ := evenV2_div4 hs h2m
    obtain ⟨hr, hx, hy, hz⟩ := step (s / 4) (by omega) (by omega)
    exact ⟨_, hr, x, z, y, hxz, hxy, hyz.symm, a + s / 4, s / 4, Or.inr hdiv4,
      Or.inl ⟨hx, by omega, by omega⟩⟩
  · by_cases h3m : s = 3 * m
    · obtain ⟨hr, hx, hy, hz⟩ := step m (by omega) (by omega)
      exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + m, 0, Or.inl rfl, Or.inl ⟨hx, hy, by omega⟩⟩
    · by_cases hlt : 3 * m < s
      · rcases evenV2_or_half (show 0 < s - 3 * m by omega) with h | ⟨⟨t, ht⟩, hhalf⟩
        · obtain ⟨hr, hx, hy, hz⟩ := step m (by omega) (by omega)
          exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + m, s - 3 * m, Or.inr h,
            Or.inl ⟨hx, hy, by omega⟩⟩
        · have hkpos : 0 < (s - m) / 2 := by omega
          obtain ⟨hr, hx, hy, hz⟩ := step ((s - m) / 2) hkpos (by omega)
          exact ⟨_, hr, y, x, z, hxy.symm, hyz, hxz, a + m, (s - 3 * m) / 2, Or.inr hhalf,
            Or.inr ⟨hy, by omega, by omega⟩⟩
      · rcases evenV2_or_half (show 0 < 3 * m - s by omega) with h | ⟨⟨t, ht⟩, hhalf⟩
        · obtain ⟨hr, hx, hy, hz⟩ := step (s - 2 * m) (by omega) (by omega)
          exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + s - 2 * m, 3 * m - s, Or.inr h,
            Or.inr ⟨by omega, by omega, by omega⟩⟩
        · have hkpos : 0 < (s - m) / 2 := by omega
          obtain ⟨hr, hx, hy, hz⟩ := step ((s - m) / 2) hkpos (by omega)
          exact ⟨_, hr, x, z, y, hxz, hxy, hyz.symm, a + (s - m) / 2, (3 * m - s) / 2, Or.inr hhalf,
            Or.inl ⟨hx, by omega, by omega⟩⟩

private lemma respond_high {q : Position} {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a s m : ℕ} (hs : EvenV2 s) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ s)
    (hqx : q x = a + m) (hqy : q y = a + s - m) (hqz : q z = a + s) :
    ∃ r, IsMove q r ∧ Z r := by
  have step (k : ℕ) (hk : 0 < k) (hle : 2 * k ≤ s - m) :
      IsMove q (makeMove q z x k) ∧
      makeMove q z x k x = a + m + k ∧ makeMove q z x k y = a + s - m ∧
      makeMove q z x k z = a + s - k :=
    ⟨makeMove_isMove hxz.symm hk (by omega), by simp [makeMove, hxz, hqx],
      by simp [makeMove, hyz, hxy.symm, hqy], by simp [makeMove, hqz]⟩
  by_cases h2m : s = 2 * m
  · obtain ⟨⟨t, ht⟩, hdiv4⟩ := evenV2_div4 hs h2m
    obtain ⟨hr, hx, hy, hz⟩ := step (s / 4) (by omega) (by omega)
    exact ⟨_, hr, y, x, z, hxy.symm, hyz, hxz, a + 2 * (s / 4), s / 4, Or.inr hdiv4,
      Or.inr ⟨by omega, by omega, by omega⟩⟩
  · by_cases h3m : s = 3 * m
    · obtain ⟨hr, hx, hy, hz⟩ := step m (by omega) (by omega)
      exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + 2 * m, 0, Or.inl rfl, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · by_cases hlt : 3 * m < s
      · rcases evenV2_or_half (show 0 < s - 3 * m by omega) with h | ⟨⟨t, ht⟩, hhalf⟩
        · obtain ⟨hr, hx, hy, hz⟩ := step m (by omega) (by omega)
          exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + 2 * m, s - 3 * m, Or.inr h,
            Or.inr ⟨by omega, by omega, by omega⟩⟩
        · have hkpos : 0 < (s - m) / 2 := by omega
          obtain ⟨hr, hx, hy, hz⟩ := step ((s - m) / 2) hkpos (by omega)
          exact ⟨_, hr, x, z, y, hxz, hxy, hyz.symm, a + m + (s - m) / 2, (s - 3 * m) / 2, Or.inr hhalf,
            Or.inl ⟨hx, by omega, by omega⟩⟩
      · rcases evenV2_or_half (show 0 < 3 * m - s by omega) with h | ⟨⟨t, ht⟩, hhalf⟩
        · obtain ⟨hr, hx, hy, hz⟩ := step (s - 2 * m) (by omega) (by omega)
          exact ⟨_, hr, x, y, z, hxy, hxz, hyz, a + s - m, 3 * m - s, Or.inr h,
            Or.inl ⟨by omega, hy, by omega⟩⟩
        · have hkpos : 0 < (s - m) / 2 := by omega
          obtain ⟨hr, hx, hy, hz⟩ := step ((s - m) / 2) hkpos (by omega)
          exact ⟨_, hr, y, x, z, hxy.symm, hyz, hxz, a + s - m, (3 * m - s) / 2, Or.inr hhalf,
            Or.inr ⟨hy, by omega, by omega⟩⟩

private lemma Z_response {p q : Position} (hp : Z p) (hpq : IsMove p q) :
    ∃ r, IsMove q r ∧ Z r := by
  obtain ⟨x, y, z, hxy, hxz, hyz, a, s, hs0, hp_shape⟩ := hp
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := hpq
  have hs_pos : 0 < s := by
    rcases hp_shape with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
      rcases fin3_mem hxy hxz hyz i with rfl | rfl | rfl <;>
      rcases fin3_mem hxy hxz hyz j with rfl | rfl | rfl <;> omega
  have hs : EvenV2 s := hs0.resolve_left (by omega)
  rcases hp_shape with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · have hi : i = z := by
      rcases fin3_mem hxy hxz hyz i with rfl | rfl | rfl
      · rcases fin3_mem hxy hxz hyz j with rfl | rfl | rfl <;> omega
      · rcases fin3_mem hxy hxz hyz j with rfl | rfl | rfl <;> omega
      · rfl
    subst hi
    rcases fin3_mem hxy hxz hyz j with rfl | rfl | rfl
    · exact respond_low hxy.symm hyz hxz (m := k) hs hk (by omega)
        (by rw [hrest y hyz hxy.symm, hy]) (by rw [hqj, hx]) (by rw [hqi, hz])
    · exact respond_low hxy hxz hyz (m := k) hs hk (by omega)
        (by rw [hrest x hxz hxy, hx]) (by rw [hqj, hy]) (by rw [hqi, hz])
    · exact absurd rfl hij
  · have hj : j = x := by
      rcases fin3_mem hxy hxz hyz j with rfl | rfl | rfl
      · rfl
      · rcases fin3_mem hxy hxz hyz i with rfl | rfl | rfl <;> omega
      · rcases fin3_mem hxy hxz hyz i with rfl | rfl | rfl <;> omega
    subst hj
    rcases fin3_mem hxy hxz hyz i with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact respond_high hxy hxz hyz (m := k) hs hk (by omega)
        (by rw [hqj, hx]) (by rw [hqi, hy]) (by rw [hrest z hyz.symm hxz.symm, hz])
    · exact respond_high hxz hxy hyz.symm (m := k) hs hk (by omega)
        (by rw [hqj, hx]) (by rw [hqi, hz]) (by rw [hrest y hyz hxy.symm, hy])

theorem OMA.solution : OMA.R_oeis_a271620_R1.H1 := by
  intro g hg
  have hZ : ∀ n : ℕ, ∀ p : Position, energy p = n → Z p → g p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hnp hp
      apply Nat.le_zero.mp
      apply (hg p).2
      intro q hpq
      obtain ⟨r, hqr, hrZ⟩ := Z_response hp hpq
      have hlt : energy r < n :=
        (energy_decreases hqr).trans ((energy_decreases hpq).trans_eq hnp)
      have hgr : g r = 0 := ih (energy r) hlt r rfl hrZ
      have hne := (hg q).1 r hqr
      omega
  intro k j
  refine hZ _ _ rfl ⟨0, 1, 2, by decide, by decide, by decide,
    0, 2 ^ (2 * k) * (2 * j + 1), Or.inr ⟨k, j, rfl⟩,
    Or.inl ⟨rfl, rfl, (Nat.zero_add _).symm⟩⟩
