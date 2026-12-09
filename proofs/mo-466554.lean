import OMAStatements.S_mo_466554
import Mathlib

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {a b : G} (hdvd : orderOf a ∣ orderOf b) :
    a ∈ Subgroup.zpowers b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := g) (y := a)).mpr (hg a)
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers (x := g) (y := b)).mpr (hg b)
  dsimp only at hi hj
  set N := orderOf g
  have hNa : orderOf a = N / N.gcd i := by
    rw [← hi, orderOf_pow]
  have hNb : orderOf b = N / N.gcd j := by
    rw [← hj, orderOf_pow]
  have ha_pos : 0 < orderOf a := orderOf_pos a
  have hmul_a : N.gcd i * orderOf a = N := by
    rw [hNa, Nat.mul_div_cancel' (Nat.gcd_dvd_left N i)]
  have hmul_b : N.gcd j * orderOf b = N := by
    rw [hNb, Nat.mul_div_cancel' (Nat.gcd_dvd_left N j)]
  obtain ⟨t, ht⟩ := hdvd
  have hdb_dvd_da : N.gcd j ∣ N.gcd i := by
    refine ⟨t, ?_⟩
    have h1 : N.gcd i * orderOf a = (N.gcd j * t) * orderOf a := by
      calc N.gcd i * orderOf a = N := hmul_a
        _ = N.gcd j * orderOf b := hmul_b.symm
        _ = N.gcd j * (orderOf a * t) := by rw [ht]
        _ = (N.gcd j * t) * orderOf a := by ring
    exact Nat.eq_of_mul_eq_mul_right ha_pos h1
  have hdb_dvd_i : N.gcd j ∣ i := hdb_dvd_da.trans (Nat.gcd_dvd_right N i)
  obtain ⟨k, hk⟩ := hdb_dvd_i
  have hbez : (N.gcd j : ℤ) = (N : ℤ) * Nat.gcdA N j + (j : ℤ) * Nat.gcdB N j :=
    Nat.gcd_eq_gcd_ab N j
  have hi_eq : (i : ℤ) = (N : ℤ) * (Nat.gcdA N j * k) + (j : ℤ) * (Nat.gcdB N j * k) := by
    have : (i : ℤ) = (N.gcd j : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [this, hbez]
    ring
  refine ⟨Nat.gcdB N j * k, ?_⟩
  change b ^ (Nat.gcdB N j * k) = a
  calc b ^ (Nat.gcdB N j * k)
      = (g ^ (j : ℤ)) ^ (Nat.gcdB N j * k) := by rw [← hj, zpow_natCast]
    _ = g ^ ((j : ℤ) * (Nat.gcdB N j * k)) := by rw [← zpow_mul]
    _ = (g ^ N) ^ (Nat.gcdA N j * k) * g ^ ((j : ℤ) * (Nat.gcdB N j * k)) := by
          rw [pow_orderOf_eq_one, one_zpow, one_mul]
    _ = g ^ ((N : ℤ) * (Nat.gcdA N j * k) + (j : ℤ) * (Nat.gcdB N j * k)) := by
          rw [zpow_add, zpow_mul g (N : ℤ), zpow_natCast]
    _ = g ^ (i : ℤ) := by rw [← hi_eq]
    _ = a := by rw [zpow_natCast, hi]

private lemma closure_pair_comm {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    ∀ x y : Subgroup.closure ({a, b} : Set G), x * y = y * x := by
  have hcomm_a : ∀ x ∈ Subgroup.closure ({a, b} : Set G), x * a = a * x := by
    intro x hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro u (rfl | rfl)
      · rfl
      · exact h.symm
    · simp
    · intro u v _ _ hu hv
      rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    · intro u _ hu
      have h1 : u⁻¹ * (a * u) * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by rw [hu]
      simpa [mul_assoc] using h1
  have hcomm_b : ∀ x ∈ Subgroup.closure ({a, b} : Set G), x * b = b * x := by
    intro x hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro u (rfl | rfl)
      · exact h
      · rfl
    · simp
    · intro u v _ _ hu hv
      rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    · intro u _ hu
      have h1 : u⁻¹ * (b * u) * u⁻¹ = u⁻¹ * (u * b) * u⁻¹ := by rw [hu]
      simpa [mul_assoc] using h1
  intro x y
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ y.2
  · rintro u (rfl | rfl)
    · exact hcomm_a x.1 x.2
    · exact hcomm_b x.1 x.2
  · simp
  · intro u v _ _ hu hv
    rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  · intro u _ hu
    have h1 : u⁻¹ * (x.1 * u) * u⁻¹ = u⁻¹ * (u * x.1) * u⁻¹ := by rw [hu]
    simpa [mul_assoc] using h1.symm

private lemma mul_pow_of_commutator_mem_center {G : Type*} [Group G] {x z c : G}
    (hc : c ∈ Subgroup.center G) (hcomm : z * x = c * x * z) :
    ∀ m : ℕ, (x * z) ^ m = c ^ (m * (m - 1) / 2) * x ^ m * z ^ m := by
  have hc_mul : ∀ g : G, g * c = c * g := fun g => Subgroup.mem_center_iff.mp hc g
  have hcpow_mul : ∀ (k : ℕ) (g : G), g * c ^ k = c ^ k * g := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc_mul, ← mul_assoc]
  have hzpow : ∀ m : ℕ, z ^ m * x = c ^ m * x * z ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc z ^ (m + 1) * x = z ^ m * (z * x) := by rw [pow_succ, mul_assoc]
        _ = z ^ m * (c * x * z) := by rw [hcomm]
        _ = (z ^ m * c) * x * z := by simp only [mul_assoc]
        _ = (c * z ^ m) * x * z := by rw [hc_mul]
        _ = c * (z ^ m * x) * z := by simp only [mul_assoc]
        _ = c * (c ^ m * x * z ^ m) * z := by rw [ih]
        _ = c ^ (m + 1) * x * z ^ (m + 1) := by rw [pow_succ', pow_succ]; simp only [mul_assoc]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_assoc (c ^ (m * (m - 1) / 2) * x ^ m) (z ^ m) (x * z),
      ← mul_assoc (z ^ m) x z, hzpow m]
    have h1 : c ^ (m * (m - 1) / 2) * x ^ m * (c ^ m * x * z ^ m * z) =
        c ^ (m * (m - 1) / 2 + m) * x ^ (m + 1) * z ^ (m + 1) := by
      rw [pow_add, pow_succ x m, pow_succ z m]
      calc c ^ (m * (m - 1) / 2) * x ^ m * (c ^ m * x * z ^ m * z)
          = c ^ (m * (m - 1) / 2) * (x ^ m * c ^ m) * x * (z ^ m * z) := by
              simp only [mul_assoc]
        _ = c ^ (m * (m - 1) / 2) * (c ^ m * x ^ m) * x * (z ^ m * z) := by
              rw [hcpow_mul]
        _ = c ^ (m * (m - 1) / 2) * c ^ m * (x ^ m * x) * (z ^ m * z) := by
              simp only [mul_assoc]
    rw [h1]
    have hdiv : m * (m - 1) / 2 + m = (m + 1) * (m + 1 - 1) / 2 := by
      rw [Nat.add_sub_cancel]
      rcases m with _ | m
      · rfl
      · rw [Nat.add_sub_cancel, ← Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
        congr 1
        ring
    rw [hdiv]

private lemma isCyclic_of_isPGroup_odd {G : Type*} [Group G] [Finite G]
    {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hP : IsPGroup q G)
    (hab : ∀ E : Subgroup G, (∀ a b : E, a * b = b * a) → IsCyclic E) :
    IsCyclic G := by
  suffices hcomm : ∀ a b : G, a * b = b * a by
    have htop : IsCyclic (⊤ : Subgroup G) :=
      hab ⊤ (fun a b => Subtype.ext (hcomm a.1 b.1))
    exact isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective
  by_contra hnotcomm
  set Z := Subgroup.center G
  have hZ_nontriv_quot : Nontrivial (G ⧸ Z) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnotcomm
    intro a b
    have ha : a ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      exact Subsingleton.elim _ _
    exact (Subgroup.mem_center_iff.mp ha b).symm
  have hP_quot : IsPGroup q (G ⧸ Z) := hP.to_quotient Z
  have hZ_quot_nontriv : Nontrivial (Subgroup.center (G ⧸ Z)) := hP_quot.center_nontrivial
  have hP_Zquot : IsPGroup q (Subgroup.center (G ⧸ Z)) := hP_quot.to_subgroup _
  have hq_dvd : q ∣ Nat.card (Subgroup.center (G ⧸ Z)) := by
    rcases hP_Zquot.card_eq_or_dvd with h1 | hdvd
    · exfalso
      exact (Finite.one_lt_card (α := Subgroup.center (G ⧸ Z))).ne' h1
    · exact hdvd
  obtain ⟨xbar, hxbar_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective xbar.1
  have hxZ : x ∉ Z := by
    intro hmem
    have h1 : xbar = 1 := by
      apply Subtype.ext
      rw [← hx]
      exact (QuotientGroup.eq_one_iff x).mpr hmem
    rw [h1, orderOf_one] at hxbar_ord
    exact hq.out.ne_one hxbar_ord.symm
  have hxqZ : x ^ q ∈ Z := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' Z) (x ^ q) = 1
    rw [map_pow]
    change (QuotientGroup.mk x : G ⧸ Z) ^ q = 1
    rw [hx]
    have h1 : xbar ^ q = 1 := by rw [← hxbar_ord, pow_orderOf_eq_one]
    exact congrArg Subtype.val h1
  have hxcomm : ∀ g : G, g * x * g⁻¹ * x⁻¹ ∈ Z := by
    intro g
    rw [← QuotientGroup.eq_one_iff]
    have hc : (QuotientGroup.mk g : G ⧸ Z) * xbar.1 = xbar.1 * QuotientGroup.mk g :=
      (Subgroup.mem_center_iff.mp xbar.2 (QuotientGroup.mk g))
    change (QuotientGroup.mk' Z) (g * x * g⁻¹ * x⁻¹) = 1
    simp only [map_mul, map_inv]
    change (QuotientGroup.mk g : G ⧸ Z) * QuotientGroup.mk x *
      (QuotientGroup.mk g)⁻¹ * (QuotientGroup.mk x)⁻¹ = 1
    rw [hx, hc]
    group
  have hcomm_pow_q : ∀ g : G, (g * x * g⁻¹ * x⁻¹) ^ q = 1 := by
    intro g
    set d := g * x * g⁻¹ * x⁻¹
    have hdZ : d ∈ Z := hxcomm g
    have hgx : g * x * g⁻¹ = d * x := by simp [d, mul_assoc]
    have hcomm_dx : Commute d x := (Subgroup.mem_center_iff.mp hdZ x).symm
    have h1 : x ^ q = d ^ q * x ^ q := by
      calc x ^ q = g * x ^ q * g⁻¹ := by
            have := Subgroup.mem_center_iff.mp hxqZ g
            rw [this]
            group
        _ = (g * x * g⁻¹) ^ q := by rw [conj_pow]
        _ = (d * x) ^ q := by rw [hgx]
        _ = d ^ q * x ^ q := hcomm_dx.mul_pow q
    exact mul_right_cancel (h1.symm.trans (one_mul (x ^ q)).symm)
  have hex_y : ∃ y : G, y * x ≠ x * y := by
    by_contra h
    push Not at h
    exact hxZ (Subgroup.mem_center_iff.mpr (fun g => h g))
  obtain ⟨y, hyx⟩ := hex_y
  have hyZ : y ∉ Z := fun hmem => hyx (Subgroup.mem_center_iff.mp hmem x).symm
  set c := y * x * y⁻¹ * x⁻¹
  have hcZ : c ∈ Z := hxcomm y
  have hc1 : c ≠ 1 := by
    intro h1
    apply hyx
    have h2 : c * (x * y) = 1 * (x * y) := by rw [h1]
    simpa [c, mul_assoc] using h2
  have hcq : c ^ q = 1 := hcomm_pow_q y
  have hcord : orderOf c = q := orderOf_eq_prime hcq hc1
  have hpow_q_mem_Z : ∀ u : G, u ^ q = 1 → u ∈ Z := by
    intro u huq
    set E := Subgroup.closure ({c, u} : Set G)
    have hcu : c * u = u * c := (Subgroup.mem_center_iff.mp hcZ u).symm
    have hE_cyc : IsCyclic E := hab E (closure_pair_comm hcu)
    have hcE : c ∈ E := Subgroup.subset_closure (by simp)
    have huE : u ∈ E := Subgroup.subset_closure (by simp)
    have hdvd : orderOf (⟨u, huE⟩ : E) ∣ orderOf (⟨c, hcE⟩ : E) := by
      rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hcord]
      exact orderOf_dvd_of_pow_eq_one huq
    have hmem := mem_zpowers_of_orderOf_dvd_of_isCyclic hdvd
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hu_eq : u = c ^ m := by
      have := congrArg Subtype.val hm
      simpa using this.symm
    rw [hu_eq]
    exact Z.zpow_mem hcZ m
  set D := Subgroup.closure ({x ^ q, y} : Set G)
  have hxqy : x ^ q * y = y * x ^ q := (Subgroup.mem_center_iff.mp hxqZ y).symm
  have hD_cyc : IsCyclic D := hab D (closure_pair_comm hxqy)
  have hxqD : x ^ q ∈ D := Subgroup.subset_closure (by simp)
  have hyD : y ∈ D := Subgroup.subset_closure (by simp)
  have hyqD : y ^ q ∈ D := D.pow_mem hyD q
  rcases lt_or_ge (orderOf (y ^ q)) (orderOf (x ^ q)) with hlt | hle
  · by_cases hyq1 : y ^ q = 1
    · exact hyZ (hpow_q_mem_Z y hyq1)
    · obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp hP) y
      obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.mp hP) (x ^ q)
      have ha2 : 2 ≤ a := by
        rcases a with _ | _ | a
        · simp at ha
          exact absurd (by simp [ha]) hyq1
        · simp at ha
          have : y ^ q = 1 := by rw [← ha, pow_orderOf_eq_one]
          exact absurd this hyq1
        · omega
      have hord_yq : orderOf (y ^ q) = q ^ (a - 1) := by
        rw [orderOf_pow, ha]
        have hq_dvd_qa : q ∣ q ^ a := dvd_pow_self q (by omega)
        rw [Nat.gcd_eq_right hq_dvd_qa]
        have hpow_eq : q ^ a = q ^ (a - 1) * q := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow_eq, Nat.mul_div_cancel _ hq.out.pos]
      rw [hord_yq, hb] at hlt
      have hab_lt : a - 1 < b :=
        (Nat.pow_lt_pow_iff_right hq.out.one_lt).mp hlt
      have ha_le_b : a ≤ b := by omega
      have hdvd : orderOf (⟨y, hyD⟩ : D) ∣ orderOf (⟨x ^ q, hxqD⟩ : D) := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, ha, hb]
        exact Nat.pow_dvd_pow q ha_le_b
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_orderOf_dvd_of_isCyclic hdvd)
      have hy_eq : y = (x ^ q) ^ m := by
        have := congrArg Subtype.val hm
        simpa using this.symm
      exact hyZ (hy_eq ▸ Z.zpow_mem hxqZ m)
  · obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp hP) (x ^ q)
    obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.mp hP) (y ^ q)
    rw [ha, hb] at hle
    have hab_le : a ≤ b := (Nat.pow_le_pow_iff_right hq.out.one_lt).mp hle
    have hdvd : orderOf (⟨x ^ q, hxqD⟩ : D) ∣ orderOf (⟨y ^ q, hyqD⟩ : D) := by
      rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, ha, hb]
      exact Nat.pow_dvd_pow q hab_le
    have hmem_D := mem_zpowers_of_orderOf_dvd_of_isCyclic hdvd
    obtain ⟨r, hr⟩ := (mem_powers_iff_mem_zpowers (x := (⟨y ^ q, hyqD⟩ : D))
      (y := (⟨x ^ q, hxqD⟩ : D))).mpr hmem_D
    have hxq_eq : (y ^ q) ^ r = x ^ q := by
      have := congrArg Subtype.val hr
      simpa using this
    set z := (y ^ r)⁻¹
    have hzq : z ^ q = (x ^ q)⁻¹ := by
      rw [show z = (y ^ r)⁻¹ from rfl, inv_pow, ← pow_mul, mul_comm r q, pow_mul, hxq_eq]
    set d := z * x * z⁻¹ * x⁻¹
    have hdZ : d ∈ Z := hxcomm z
    have hdq : d ^ q = 1 := hcomm_pow_q z
    have hcomm_zx : z * x = d * x * z := by simp [d, mul_assoc]
    have hxz_pow := mul_pow_of_commutator_mem_center hdZ hcomm_zx q
    have hq_odd : Odd q := hq.out.odd_of_ne_two hq2
    obtain ⟨t, ht⟩ := hq_odd
    have hdiv : q * (q - 1) / 2 = q * t := by
      have h1 : q - 1 = 2 * t := by omega
      rw [h1]
      have h2 : q * (2 * t) = (q * t) * 2 := by ring
      rw [h2, Nat.mul_div_cancel _ (by omega)]
    have hxz_q : (x * z) ^ q = 1 := by
      rw [hxz_pow, hdiv, pow_mul, hdq, one_pow, one_mul, hzq, mul_inv_cancel]
    have hxz_Z : x * z ∈ Z := hpow_q_mem_Z (x * z) hxz_q
    have hw_comm : y * (x * z) = (x * z) * y := Subgroup.mem_center_iff.mp hxz_Z y
    have hyr_comm : y * y ^ r = y ^ r * y := by rw [← pow_succ', ← pow_succ]
    apply hyx
    calc y * x = y * ((x * z) * y ^ r) := by simp [z, mul_assoc]
      _ = (y * (x * z)) * y ^ r := by group
      _ = ((x * z) * y) * y ^ r := by rw [hw_comm]
      _ = (x * z) * (y * y ^ r) := by group
      _ = (x * z) * (y ^ r * y) := by rw [hyr_comm]
      _ = ((x * z) * y ^ r) * y := by group
      _ = x * y := by simp [z, mul_assoc]

private lemma exists_common_eigenvector {K : Type*} [Field K] [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a)
    (ρ : G →* Module.End K V) :
    ∃ (v : V) (χ : G →* K), v ≠ 0 ∧ ∀ g : G, ρ g v = χ g • v := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) ∧ Module.finrank K W = m
  have hP_ex : ∃ m, P m :=
    ⟨Module.finrank K (⊤ : Submodule K V), ⊤, top_ne_bot, fun _ _ _ => trivial, rfl⟩
  let m := Nat.find hP_ex
  obtain ⟨W, hW_ne, hW_inv, hW_dim⟩ := Nat.find_spec hP_ex
  have hW_min : ∀ U : Submodule K V, U ≤ W → U ≠ ⊥ → (∀ g : G, ∀ u ∈ U, ρ g u ∈ U) → U = W := by
    intro U hUW hU_ne hU_inv
    have hle : m ≤ Module.finrank K U := Nat.find_min' hP_ex ⟨U, hU_ne, hU_inv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hUW (hW_dim.symm ▸ hle)
  have hW_nontriv : Nontrivial W := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  have hscalar : ∀ g : G, ∃ μ : K, ∀ w ∈ W, ρ g w = μ • w := by
    intro g
    let fg : Module.End K W := (ρ g).restrict (fun w hw => hW_inv g w hw)
    obtain ⟨μ, hμ⟩ := fg.exists_eigenvalue
    let U : Submodule K V := (fg.eigenspace μ).map W.subtype
    have hUW : U ≤ W := by
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    have hU_ne : U ≠ ⊥ := by
      obtain ⟨w, hw_eig, hw_ne⟩ := hμ.exists_hasEigenvector
      intro hbot
      have hmem : (w : V) ∈ U := ⟨w, hw_eig, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw_ne (Subtype.ext hmem)
    have hU_inv : ∀ h : G, ∀ u ∈ U, ρ h u ∈ U := by
      rintro h _ ⟨w, hw_eig, rfl⟩
      have hw_eq : ρ g w.1 = μ • w.1 := by
        have := Module.End.mem_eigenspace_iff.mp hw_eig
        exact congrArg Subtype.val this
      refine ⟨⟨ρ h w.1, hW_inv h w.1 w.2⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change ρ g (ρ h w.1) = μ • ρ h w.1
      have h1 : ρ g (ρ h w.1) = ρ h (ρ g w.1) := by
        change (ρ g * ρ h) w.1 = (ρ h * ρ g) w.1
        rw [← map_mul, ← map_mul, hcomm g h]
      rw [h1, hw_eq, map_smul]
    have hU_eq : U = W := hW_min U hUW hU_ne hU_inv
    refine ⟨μ, fun w hw => ?_⟩
    have hwU : w ∈ U := hU_eq.symm ▸ hw
    rcases hwU with ⟨w', hw'_eig, rfl⟩
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw'_eig)
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let χfun : G → K := fun g => (hscalar g).choose
  have hχ : ∀ g : G, ρ g v = χfun g • v := fun g => (hscalar g).choose_spec v hvW
  have hχ_one : χfun 1 = 1 := by
    apply smul_left_injective K hv0
    dsimp only
    rw [← hχ 1, map_one, Module.End.one_apply, one_smul]
  have hχ_mul : ∀ a b : G, χfun (a * b) = χfun a * χfun b := by
    intro a b
    apply smul_left_injective K hv0
    dsimp only
    rw [← hχ (a * b), map_mul, Module.End.mul_apply, hχ b, map_smul, hχ a, smul_smul, mul_comm]
  exact ⟨v, ⟨⟨χfun, hχ_one⟩, hχ_mul⟩, hv0, hχ⟩

private lemma sum_ne_zero_of_distinct_characters {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {G : Type*} [Group G] (ρ : G →* Module.End K V)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → V) (χ : ι → G →* K)
    (hv : ∀ i, v i ≠ 0)
    (heig : ∀ i g, ρ g (v i) = χ i g • v i)
    (hdist : Function.Injective χ) :
    ∑ i : ι, v i ≠ 0 := by
  classical
  have hind : ∀ s : Finset ι, ∀ c : ι → K,
      (∑ i ∈ s, c i • v i = 0) → ∀ i ∈ s, c i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ hi; exact absurd hi (Finset.notMem_empty _)
    | @insert a s ha ih =>
      intro c hsum
      rw [Finset.sum_insert ha] at hsum
      have hs0 : ∀ j ∈ s, c j = 0 := by
        intro j hj
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        have hχne : χ j ≠ χ a := fun h => hja (hdist h)
        have hex : ∃ g : G, χ j g ≠ χ a g := by
          by_contra hall
          push Not at hall
          exact hχne (DFunLike.ext _ _ hall)
        obtain ⟨g, hg⟩ := hex
        have hsub : ∑ i ∈ s, (c i * (χ i g - χ a g)) • v i = 0 := by
          have h1 : ρ g (c a • v a + ∑ i ∈ s, c i • v i) -
              χ a g • (c a • v a + ∑ i ∈ s, c i • v i) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_add, map_smul, heig a g, smul_smul, map_sum, smul_add, smul_smul,
            Finset.smul_sum] at h1
          have h2 : (c a * χ a g) • v a + ∑ i ∈ s, ρ g (c i • v i) -
              ((χ a g * c a) • v a + ∑ i ∈ s, χ a g • (c i • v i)) =
              ∑ i ∈ s, (c i * (χ i g - χ a g)) • v i := by
            rw [mul_comm (χ a g) (c a), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, heig i g, smul_smul, smul_smul, mul_sub, sub_smul, mul_comm (χ a g)]
          rw [← h2]
          exact h1
        have hj0 := ih (fun i => c i * (χ i g - χ a g)) hsub j hj
        exact (mul_eq_zero.mp hj0).resolve_right (sub_ne_zero.mpr hg)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hs_sum : ∑ j ∈ s, c j • v j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hs0 j hj, zero_smul]
        rw [hs_sum, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hv i)
      · exact hs0 i his
  intro hzero
  have h1 : ∑ i ∈ (Finset.univ : Finset ι), (1 : K) • v i = 0 := by
    simpa using hzero
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h10 := hind Finset.univ (fun _ => (1 : K)) h1 i₀ (Finset.mem_univ i₀)
  exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_466554.main := by
  classical
  intro k _ _ p n _ _ hn H hcop hirr
  dsimp only
  intro A _ hA_stable hA_ne _
  by_contra hno
  push Not at hno
  let K := AlgebraicClosure k
  let φ : k →+* K := algebraMap k K
  have hφ_inj : Function.Injective φ := φ.injective
  have hn_pos : 0 < n := by omega
  have hA_nontriv : Nontrivial A := by
    obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne
    exact ⟨⟨⟨x, hxA⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  let b := Module.finBasis k A
  let d := Module.finrank k A
  have hd_pos : 0 < d := Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  -- Step 1: Build the linear representation of H on K^d and show fixed-point-freeness over K.
  let conjA : H →* Module.End k A :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g.val.val * x.1 * (g.val⁻¹).val, hA_stable g x.1 x.2⟩
          map_add' := fun x y => by
            apply Subtype.ext
            simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r x => by
            apply Subtype.ext
            simp }
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (1 : Matrix (Fin n) (Fin n) k) * x.1 * (1 : Matrix (Fin n) (Fin n) k) = x.1
        simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (g₁.val * g₂.val).val * x.1 * ((g₁.val * g₂.val)⁻¹).val =
          g₁.val.val * (g₂.val.val * x.1 * (g₂.val⁻¹).val) * (g₁.val⁻¹).val
        rw [mul_inv_rev]
        simp [Matrix.mul_assoc] }
  let M : H →* Matrix (Fin d) (Fin d) k :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp conjA
  let M_K : H →* Matrix (Fin d) (Fin d) K :=
    (φ.mapMatrix).toMonoidHom.comp M
  let ρ : H →* Module.End K (Fin d → K) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) K ≃ₐ[K] Module.End K (Fin d → K)).toMonoidHom.comp M_K
  have hfree : ∀ g : H, g ≠ 1 → ∀ v : Fin d → K, v ≠ 0 → ρ g v ≠ v := by
    intro g hg v hv0 hfix
    have hmul0 : (M_K g - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_zero.mpr hfix
    have hdetK : (M_K g - 1).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul0⟩
    have hmap_sub : M_K g - 1 = φ.mapMatrix (M g - 1) := by
      change φ.mapMatrix (M g) - 1 = φ.mapMatrix (M g - 1)
      rw [map_sub, map_one]
    rw [hmap_sub, ← RingHom.map_det] at hdetK
    have hdetk : (M g - 1).det = 0 := hφ_inj (by rw [hdetK, map_zero])
    obtain ⟨u, hu0, humul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetk
    have humul' : (M g).mulVec u = u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at humul
      exact sub_eq_zero.mp humul
    let x : A := b.equivFun.symm u
    have hbx : b.equivFun x = u := b.equivFun.apply_symm_apply u
    have hx0 : x.1 ≠ 0 := by
      intro h0
      apply hu0
      have hx_eq : x = 0 := Subtype.ext h0
      rw [← hbx, hx_eq, map_zero]
    have hfixA : conjA g x = x := by
      apply b.equivFun.injective
      have h1 : b.equivFun (conjA g x) = (M g).mulVec (b.equivFun x) := by
        change (b.repr (conjA g x) : Fin d → k) =
          (LinearMap.toMatrix b b (conjA g)).mulVec (b.repr x)
        exact (LinearMap.toMatrix_mulVec_repr b b (conjA g) x).symm
      rw [h1, hbx, humul']
    exact hno x.1 x.2 hx0 g hg (congrArg Subtype.val hfixA)
  -- Step 2: Z(H) = 1 via Schur's lemma on K^n.
  have hcenter : ∀ z : H, z ∈ Subgroup.center H → z = 1 := by
    intro z hz
    by_contra hz1
    let Zmat : Matrix (Fin n) (Fin n) K := z.val.val.map φ
    haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Zmat)
    let W : Submodule K (Fin n → K) := Module.End.eigenspace (Matrix.toLin' Zmat) μ
    have hW_ne : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ
    have hW_inv : ∀ (g : H) (v : Fin n → K), v ∈ W → (g.val.val.map φ).mulVec v ∈ W := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change Zmat.mulVec ((g.val.val.map φ).mulVec v) = μ • ((g.val.val.map φ).mulVec v)
      have hcomm_mat : Zmat * (g.val.val.map φ) = (g.val.val.map φ) * Zmat := by
        have hzg : z * g = g * z := (Subgroup.mem_center_iff.mp hz g).symm
        have hmat : z.val.val * g.val.val = g.val.val * z.val.val := by
          have := congrArg (fun u : H => u.val.val) hzg
          simpa using this
        change φ.mapMatrix z.val.val * φ.mapMatrix g.val.val =
          φ.mapMatrix g.val.val * φ.mapMatrix z.val.val
        rw [← map_mul, ← map_mul, hmat]
      rw [Matrix.mulVec_mulVec, hcomm_mat, ← Matrix.mulVec_mulVec]
      change (g.val.val.map φ).mulVec (Matrix.toLin' Zmat v) = _
      rw [hv, Matrix.mulVec_smul]
    have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
    have hZ_eq : Zmat = μ • (1 : Matrix (Fin n) (Fin n) K) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hvW : v ∈ W := hW_top.symm ▸ trivial
      have hv_eq := Module.End.mem_eigenspace_iff.mp hvW
      rw [Matrix.toLin'_apply (μ • (1 : Matrix (Fin n) (Fin n) K)),
        Matrix.smul_mulVec, Matrix.one_mulVec]
      exact hv_eq
    obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne
    apply hno x hxA hx0 z hz1
    have hmap_eq : (z.val.val * x * (z.val⁻¹).val).map φ = x.map φ := by
      change φ.mapMatrix (z.val.val * x * (z.val⁻¹).val) = φ.mapMatrix x
      rw [map_mul, map_mul]
      change Zmat * φ.mapMatrix x * φ.mapMatrix (z.val⁻¹).val = φ.mapMatrix x
      have hzz : μ • φ.mapMatrix (z.val⁻¹).val = 1 := by
        have h1 : Zmat * φ.mapMatrix (z.val⁻¹).val = 1 := by
          change φ.mapMatrix z.val.val * φ.mapMatrix (z.val⁻¹).val = 1
          have hzinv : z.val.val * (z.val⁻¹).val = 1 := Units.mul_inv z.val
          rw [← map_mul, hzinv, map_one]
        rw [hZ_eq, Matrix.smul_mul, one_mul] at h1
        exact h1
      rw [hZ_eq, Matrix.smul_mul, one_mul, Matrix.smul_mul, ← Matrix.mul_smul, hzz, Matrix.mul_one]
    ext i j
    exact hφ_inj (congrFun (congrFun hmap_eq i) j)
  -- Step 3: H is not abelian.
  have hnot_ab : ¬ (∀ a b : H, a * b = b * a) := by
    intro hab
    have hall1 : ∀ g : H, g = 1 := fun g =>
      hcenter g (Subgroup.mem_center_iff.mpr fun h => hab h g)
    let e0 : Fin n → K := Pi.single ⟨0, hn_pos⟩ 1
    let e1 : Fin n → K := Pi.single ⟨1, by omega⟩ 1
    let W : Submodule K (Fin n → K) := Submodule.span K ({e0} : Set (Fin n → K))
    have hW_inv : ∀ (g : H) (v : Fin n → K), v ∈ W → (g.val.val.map φ).mulVec v ∈ W := by
      intro g v hv
      rw [hall1 g]
      have h1 : ((1 : H).val.val.map φ) = (1 : Matrix (Fin n) (Fin n) K) := by
        change φ.mapMatrix 1 = 1
        exact map_one _
      rw [h1, Matrix.one_mulVec]
      exact hv
    rcases hirr W hW_inv with hbot | htop
    · have he0_mem : e0 ∈ W := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at he0_mem
      have := congrFun he0_mem ⟨0, hn_pos⟩
      simp [e0] at this
    · have he1_mem : e1 ∈ W := htop.symm ▸ trivial
      rw [Submodule.mem_span_singleton] at he1_mem
      obtain ⟨c, hc⟩ := he1_mem
      have := congrFun hc ⟨1, by omega⟩
      simp [e0, e1] at this
  -- Step 4: Every abelian subgroup of H is cyclic.
  have hab_cyc : ∀ E : Subgroup H, (∀ a b : E, a * b = b * a) → IsCyclic E := by
    intro E hE_comm
    let ρE : E →* Module.End K (Fin d → K) := ρ.comp E.subtype
    obtain ⟨v, χ, hv0, hχ⟩ := exists_common_eigenvector hE_comm ρE
    have hχ_inj : Function.Injective χ := by
      rw [injective_iff_map_eq_one]
      intro g hg
      by_contra hg1
      have hg1' : (g : H) ≠ 1 := fun h => hg1 (Subtype.ext h)
      have hfix : ρ (g : H) v = v := by
        change ρE g v = v
        rw [hχ g, hg, one_smul]
      exact hfree (g : H) hg1' v hv0 hfix
    exact isCyclic_of_injective_ringHom χ hχ_inj
  -- Step 5: |H| is odd.
  have hodd : ¬ (2 ∣ Nat.card H) := by
    intro h2
    obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hneg_one : ∀ u : H, orderOf u = 2 → ρ u = -1 := by
      intro u hu_ord
      have hu1 : u ≠ 1 := by
        intro h
        rw [h, orderOf_one] at hu_ord
        omega
      have hu2 : u ^ 2 = 1 := by rw [← hu_ord, pow_orderOf_eq_one]
      apply LinearMap.ext
      intro v
      have h0 : ρ u (ρ u v + v) = ρ u v + v := by
        rw [map_add]
        have hsq : ρ u (ρ u v) = v := by
          change (ρ u * ρ u) v = v
          rw [← map_mul, ← sq, hu2, map_one, Module.End.one_apply]
        rw [hsq, add_comm]
      have hsum0 : ρ u v + v = 0 := by
        by_contra hne
        exact hfree u hu1 (ρ u v + v) hne h0
      exact eq_neg_of_add_eq_zero_left hsum0
    have hg_uniq : ∀ u : H, orderOf u = 2 → u = g := by
      intro u hu_ord
      have hug_rho : ρ (u * g) = 1 := by
        rw [map_mul, hneg_one u hu_ord, hneg_one g hg_ord]
        apply LinearMap.ext
        intro v
        simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply]
        exact neg_neg v
      have hug1 : u * g = 1 := by
        by_contra hne
        let v0 : Fin d → K := Pi.single ⟨0, hd_pos⟩ 1
        have hv0 : v0 ≠ 0 := by
          intro h
          have := congrFun h ⟨0, hd_pos⟩
          simp [v0] at this
        exact hfree (u * g) hne v0 hv0 (by rw [hug_rho, Module.End.one_apply])
      have hg2 : g * g = 1 := by rw [← sq, ← hg_ord, pow_orderOf_eq_one]
      calc u = u * (g * g) := by rw [hg2, mul_one]
        _ = (u * g) * g := by rw [mul_assoc]
        _ = g := by rw [hug1, one_mul]
    have hg_center : g ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro h
      have hconj_ord : orderOf (h * g * h⁻¹) = 2 := by
        have hg2 : g ^ 2 = 1 := by rw [← hg_ord, pow_orderOf_eq_one]
        have hconj2 : (h * g * h⁻¹) ^ 2 = 1 := by rw [conj_pow, hg2]; simp
        have hconj1 : h * g * h⁻¹ ≠ 1 := by
          intro h1
          have hg1' : g = 1 := by
            have := congrArg (fun u => h⁻¹ * u * h) h1
            simpa [mul_assoc] using this
          rw [hg1', orderOf_one] at hg_ord
          omega
        exact orderOf_eq_prime hconj2 hconj1
      have hconj_eq : h * g * h⁻¹ = g := hg_uniq (h * g * h⁻¹) hconj_ord
      calc h * g = (h * g * h⁻¹) * h := by group
        _ = g * h := by rw [hconj_eq]
    have hg1 : g = 1 := hcenter g hg_center
    rw [hg1, orderOf_one] at hg_ord
    omega
  -- Step 6: H is a Z-group (every Sylow subgroup is cyclic).
  have hZGroup : IsZGroup H := by
    refine ⟨fun q hq P => ?_⟩
    haveI : Fact q.Prime := ⟨hq⟩
    by_cases hq2 : q = 2
    · subst hq2
      rcases P.2.card_eq_or_dvd with h1 | hdvd
      · haveI : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
        exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
      · exact absurd (hdvd.trans P.card_subgroup_dvd_card) hodd
    · exact isCyclic_of_isPGroup_odd hq2 P.2 (fun E hE => by
        let E' : Subgroup H := E.map P.1.subtype
        have hE'_comm : ∀ a b : E', a * b = b * a := by
          rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
          apply Subtype.ext
          have := congrArg (fun u : E => u.1.1) (hE ⟨a, ha⟩ ⟨b, hb⟩)
          exact this
        have hE'_cyc : IsCyclic E' := hab_cyc E' hE'_comm
        let eqv := Subgroup.equivMapOfInjective E P.1.subtype P.1.subtype_injective
        exact isCyclic_of_surjective eqv.symm eqv.symm.surjective)
  -- Step 7: Use Mathlib's Z-group classification H ≃* N ⋊[ψ] Q and get a fixed vector!
  obtain ⟨N, Q, ψ, e, hQ_cyc, hN_cyc, -⟩ := (isZGroup_iff_exists_mulEquiv (G := H)).mp hZGroup
  have hQ_comm : ∀ a b : Q, a * b = b * a := (IsCyclic.commGroup (α := Q)).mul_comm
  have hN_comm : ∀ a b : N, a * b = b * a := (IsCyclic.commGroup (α := N)).mul_comm
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    have hcent : SemidirectProduct.inr k ∈ Subgroup.center (N ⋊[ψ] Q) := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply SemidirectProduct.ext
      · simp [hk]
      · simp [hQ_comm]
    have hcentH : e.symm (SemidirectProduct.inr k) ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro h
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Subgroup.mem_center_iff.mp hcent (e h)
    have h1 := hcenter _ hcentH
    have h2 : SemidirectProduct.inr k = (1 : N ⋊[ψ] Q) := by
      rw [← e.apply_symm_apply (SemidirectProduct.inr k), h1, map_one]
    have := congrArg SemidirectProduct.right h2
    simpa using this
  have hQ_nontriv : Nontrivial Q := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnot_ab
    intro a b
    apply e.injective
    rw [map_mul, map_mul]
    apply SemidirectProduct.ext
    · have ha : (e a).right = 1 := Subsingleton.elim _ _
      have hb : (e b).right = 1 := Subsingleton.elim _ _
      simp [ha, hb, hN_comm]
    · exact Subsingleton.elim _ _
  let l := (Nat.card Q).minFac
  have hl_prime : l.Prime := Nat.minFac_prime (Finite.one_lt_card (α := Q)).ne'
  haveI : Fact l.Prime := ⟨hl_prime⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' l (Nat.minFac_dvd (Nat.card Q))
  let ρ' : N ⋊[ψ] Q →* Module.End K (Fin d → K) := ρ.comp e.symm.toMonoidHom
  let ρN : N →* Module.End K (Fin d → K) := ρ'.comp SemidirectProduct.inl
  obtain ⟨v, χ, hv0, hχ⟩ := exists_common_eigenvector hN_comm ρN
  have hχ_inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    by_contra ha1
    have hne : e.symm (SemidirectProduct.inl a) ≠ 1 := by
      intro h
      have h2 : SemidirectProduct.inl a = (1 : N ⋊[ψ] Q) := by
        rw [← e.apply_symm_apply (SemidirectProduct.inl a), h, map_one]
      have := congrArg SemidirectProduct.left h2
      exact ha1 (by simpa using this)
    have hfix : ρ (e.symm (SemidirectProduct.inl a)) v = v := by
      change ρN a v = v
      rw [hχ a, ha, one_smul]
    exact hfree _ hne v hv0 hfix
  let vj : Fin l → (Fin d → K) := fun j => ρ' (SemidirectProduct.inr (y ^ (j : ℕ))) v
  let χj : Fin l → N →* K := fun j => χ.comp (ψ (y ^ (j : ℕ))⁻¹).toMonoidHom
  have hvj_ne : ∀ j : Fin l, vj j ≠ 0 := by
    intro j h0
    apply hv0
    have h1 : ρ' (SemidirectProduct.inr (y ^ (j : ℕ)))⁻¹ (vj j) = v := by
      change (ρ' (SemidirectProduct.inr (y ^ (j : ℕ)))⁻¹ *
        ρ' (SemidirectProduct.inr (y ^ (j : ℕ)))) v = v
      rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [h0, map_zero] at h1
    exact h1.symm
  have heig : ∀ (j : Fin l) (a : N), ρN a (vj j) = χj j a • vj j := by
    intro j a
    have hcomm_semi : (SemidirectProduct.inl a : N ⋊[ψ] Q) * SemidirectProduct.inr (y ^ (j : ℕ)) =
        SemidirectProduct.inr (y ^ (j : ℕ)) *
          SemidirectProduct.inl (ψ (y ^ (j : ℕ))⁻¹ a) := by
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
          map_one, MulAut.one_apply, mul_one, one_mul]
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
          SemidirectProduct.right_inr, one_mul, mul_one]
    change (ρ' (SemidirectProduct.inl a) * ρ' (SemidirectProduct.inr (y ^ (j : ℕ)))) v = _
    rw [← map_mul, hcomm_semi, map_mul, Module.End.mul_apply]
    have ha' : ρ' (SemidirectProduct.inl (ψ (y ^ (j : ℕ))⁻¹ a)) v =
        χj j a • v := hχ (ψ (y ^ (j : ℕ))⁻¹ a)
    rw [ha', map_smul]
  have hχj_inj : Function.Injective χj := by
    intro i j hij
    have hψ_eq : ψ (y ^ (i : ℕ))⁻¹ = ψ (y ^ (j : ℕ))⁻¹ := by
      apply MulEquiv.ext
      intro a
      have h1 : χj i a = χj j a := congrArg (fun f => f a) hij
      exact hχ_inj h1
    have hy_eq : (y ^ (i : ℕ))⁻¹ = (y ^ (j : ℕ))⁻¹ := hψ_inj hψ_eq
    have hy_eq' : y ^ (i : ℕ) = y ^ (j : ℕ) := inv_injective hy_eq
    have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf y] := pow_eq_pow_iff_modEq.mp hy_eq'
    rw [hy_ord] at hmod
    have hi_mod : (i : ℕ) % l = (i : ℕ) := Nat.mod_eq_of_lt i.isLt
    have hj_mod : (j : ℕ) % l = (j : ℕ) := Nat.mod_eq_of_lt j.isLt
    exact Fin.ext (by rw [← hi_mod, ← hj_mod]; exact hmod)
  have : Nonempty (Fin l) := ⟨⟨0, hl_prime.pos⟩⟩
  have : NeZero l := ⟨hl_prime.ne_zero⟩
  let w : Fin d → K := ∑ j : Fin l, vj j
  have hw0 : w ≠ 0 := sum_ne_zero_of_distinct_characters ρN vj χj hvj_ne heig hχj_inj
  let σ : Fin l ≃ Fin l := Equiv.addRight (1 : Fin l)
  have hw_fix : ρ' (SemidirectProduct.inr y) w = w := by
    rw [map_sum]
    refine Fintype.sum_equiv σ (fun j => ρ' (SemidirectProduct.inr y) (vj j)) vj fun j => ?_
    change (ρ' (SemidirectProduct.inr y) * ρ' (SemidirectProduct.inr (y ^ (j : ℕ)))) v =
      ρ' (SemidirectProduct.inr (y ^ (σ j : ℕ))) v
    rw [← map_mul, ← map_mul, ← pow_succ']
    congr 3
    have hσj : (σ j : ℕ) = ((j : ℕ) + 1) % l := by
      change ((j + 1 : Fin l) : ℕ) = ((j : ℕ) + 1) % l
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hl_prime.one_lt]
    rw [hσj]
    exact pow_eq_pow_iff_modEq.mpr (by rw [hy_ord]; exact (Nat.mod_modEq ((j : ℕ) + 1) l).symm)
  have hy_ne1 : e.symm (SemidirectProduct.inr y) ≠ 1 := by
    intro h
    have h2 : SemidirectProduct.inr y = (1 : N ⋊[ψ] Q) := by
      rw [← e.apply_symm_apply (SemidirectProduct.inr y), h, map_one]
    have hy1 : y = 1 := by
      have := congrArg SemidirectProduct.right h2
      simpa using this
    rw [hy1, orderOf_one] at hy_ord
    exact hl_prime.ne_one hy_ord.symm
  exact hfree (e.symm (SemidirectProduct.inr y)) hy_ne1 w hw0 hw_fix
