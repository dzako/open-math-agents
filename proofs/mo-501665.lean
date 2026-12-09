import OMAStatements.S_mo_501665

open scoped BigOperators

namespace OMA.S_mo_501665_Proof

/-! ### Piece 1: Finite-index subgroups of `Fin n → ℤ` are isomorphic to `Fin n → ℤ` -/

private lemma finite_index_iso (n : ℕ) (S : AddSubgroup (Fin n → ℤ)) (hS : S.index ≠ 0) :
    Nonempty (S ≃+ (Fin n → ℤ)) := by
  let N : Submodule ℤ (Fin n → ℤ) := S.toIntSubmodule
  obtain ⟨m, b⟩ := N.basisOfPid (Pi.basisFun ℤ (Fin n))
  have hm_le : m ≤ n := by
    have h1 : Module.finrank ℤ N = m := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 : Module.finrank ℤ (Fin n → ℤ) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    calc m = Module.finrank ℤ N := h1.symm
      _ ≤ Module.finrank ℤ (Fin n → ℤ) := Submodule.finrank_le N
      _ = n := h2
  have hn_le : n ≤ m := by
    let d : ℕ := S.index
    have hd : d ≠ 0 := hS
    have hmem : ∀ x : Fin n → ℤ, (d : ℤ) • x ∈ N := by
      intro x
      change (d : ℤ) • x ∈ S
      rw [natCast_zsmul]
      exact AddSubgroup.nsmul_index_mem S x
    let f : (Fin n → ℤ) →ₗ[ℤ] N :=
      { toFun := fun x => ⟨(d : ℤ) • x, hmem x⟩
        map_add' := fun x y => by ext i; simp; ring
        map_smul' := fun r x => by ext i; simp; ring }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      ext i
      have h1 : (d : ℤ) * x i = (d : ℤ) * y i := by
        have := congrFun (congrArg Subtype.val hxy) i
        simpa [f] using this
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd) h1
    have h1 : Module.finrank ℤ N = m := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 : Module.finrank ℤ (Fin n → ℤ) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    calc n = Module.finrank ℤ (Fin n → ℤ) := h2.symm
      _ ≤ Module.finrank ℤ N := LinearMap.finrank_le_finrank_of_injective hf_inj
      _ = m := h1
  have hmn : m = n := le_antisymm hm_le hn_le
  subst hmn
  exact ⟨b.equivFun.toAddEquiv⟩

/-! ### Piece 2: Finiteness and counting of subgroups of index `p^k` -/

private lemma finite_subgroups_of_index (n d : ℕ) (hd : 0 < d) :
    Finite {G : AddSubgroup (Fin n → ℤ) // G.index = d} := by
  have : NeZero d := ⟨ne_of_gt hd⟩
  let π : (Fin n → ℤ) →+ (Fin n → ZMod d) :=
    { toFun := fun v i => (v i : ZMod d)
      map_zero' := by ext i; simp
      map_add' := fun u v => by ext i; simp }
  have hker : ∀ (G : AddSubgroup (Fin n → ℤ)), G.index = d → π.ker ≤ G := by
    intro G hG x hx
    have hx' : ∀ i : Fin n, (d : ℤ) ∣ x i := by
      intro i
      have h0 : (x i : ZMod d) = 0 := congrFun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) d).mp h0
    let y : Fin n → ℤ := fun i => x i / (d : ℤ)
    have hdy : d • y = x := by
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, y]
      exact Int.mul_ediv_cancel' (hx' i)
    rw [← hdy, ← hG]
    exact AddSubgroup.nsmul_index_mem G y
  have hinj : Function.Injective (fun G : {G : AddSubgroup (Fin n → ℤ) // G.index = d} => G.1.map π) := by
    intro G₁ G₂ hEq
    ext1
    have h1 : (G₁.1.map π).comap π = G₁.1 := by
      rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr (hker G₁.1 G₁.2)]
    have h2 : (G₂.1.map π).comap π = G₂.1 := by
      rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr (hker G₂.1 G₂.2)]
    dsimp only at hEq
    rw [← h1, ← h2, hEq]
  exact Finite.of_injective _ hinj

private noncomputable def a (p n k : ℕ) : ℕ :=
  Nat.card {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ k}

private lemma a_zero_zero (p : ℕ) : a p 0 0 = 1 := by
  unfold a
  have huniq : Unique {G : AddSubgroup (Fin 0 → ℤ) // G.index = p ^ 0} :=
    { default := ⟨⊤, by simp⟩
      uniq := fun ⟨G, _⟩ => by
        ext x
        simp only [AddSubgroup.mem_top, iff_true]
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx]
        exact G.zero_mem }
  exact Nat.card_unique

private lemma a_zero_succ (p : ℕ) (hp : p.Prime) (k : ℕ) : a p 0 (k + 1) = 0 := by
  unfold a
  have hemp : IsEmpty {G : AddSubgroup (Fin 0 → ℤ) // G.index = p ^ (k + 1)} := by
    refine ⟨fun ⟨G, hG⟩ => ?_⟩
    have htop : G = ⊤ := by
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      rw [Subsingleton.elim x 0]
      exact G.zero_mem
    rw [htop, AddSubgroup.index_top] at hG
    have hgt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    omega
  exact Nat.card_eq_zero.mpr (Or.inl hemp)

private lemma index_zmultiples_nat (d : ℕ) (_hd : 0 < d) :
    (AddSubgroup.zmultiples (d : ℤ)).index = d := by
  have heq : (ℤ ⧸ AddSubgroup.zmultiples (d : ℤ)) ≃+ ZMod d :=
    Int.quotientZMultiplesNatEquivZMod d
  rw [AddSubgroup.index, Nat.card_congr heq.toEquiv, Nat.card_zmod]

private lemma int_subgroup_of_index (d : ℕ) (hd : 0 < d) (K : AddSubgroup ℤ) (hK : K.index = d) :
    K = AddSubgroup.zmultiples (d : ℤ) := by
  have hle : AddSubgroup.zmultiples (d : ℤ) ≤ K := by
    rw [AddSubgroup.zmultiples_le]
    have h := AddSubgroup.nsmul_index_mem K (1 : ℤ)
    simpa [hK] using h
  have hidx := index_zmultiples_nat d hd
  have hrel : (AddSubgroup.zmultiples (d : ℤ)).relIndex K = 1 := by
    have hmul := AddSubgroup.relIndex_mul_index hle
    rw [hK, hidx] at hmul
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa using hmul)
  have hge : K ≤ AddSubgroup.zmultiples (d : ℤ) :=
    (AddSubgroup.relIndex_eq_one (H := AddSubgroup.zmultiples (d : ℤ)) (K := K)).mp hrel
  exact le_antisymm hge hle

private lemma natCard_addMonoidHom_zmod (n d : ℕ) (hd : 0 < d) :
    Nat.card ((Fin n → ℤ) →+ ZMod d) = d ^ n := by
  have : NeZero d := ⟨ne_of_gt hd⟩
  let e : ((Fin n → ℤ) →+ ZMod d) ≃ (Fin n → ZMod d) :=
    { toFun := fun φ i => φ (Pi.single i 1)
      invFun := fun f =>
        { toFun := fun v => ∑ i : Fin n, (v i : ℤ) • f i
          map_zero' := by simp
          map_add' := fun u v => by
            simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
      left_inv := fun φ => by
        apply AddMonoidHom.ext
        intro v
        have hv : v = ∑ i : Fin n, (v i : ℤ) • Pi.single i (1 : ℤ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp only [map_sum, map_zsmul]
        rfl
      right_inv := fun f => by
        ext i
        simp [Pi.single_apply] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma a_succ_eq (p : ℕ) (hp : p.Prime) (n k : ℕ) :
    a p (n + 1) k = ∑ j ∈ Finset.range (k + 1), (p ^ n) ^ j * a p n (k - j) := by
  let π : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun v i => v i.succ
      map_zero' := by ext i; rfl
      map_add' := fun u v => by ext i; rfl }
  let ι : ℤ →+ (Fin (n + 1) → ℤ) :=
    { toFun := fun z => Fin.cons z 0
      map_zero' := by ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_add' := fun x y => by ext i; refine Fin.cases rfl (fun _ => by simp) i }
  have hπ_surj : Function.Surjective π := by
    intro q
    exact ⟨Fin.cons 0 q, by ext i; rfl⟩
  have hι_inj : Function.Injective ι := by
    intro x y h
    exact congrFun h 0
  have hker : π.ker = ι.range := by
    ext v
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      ext i
      refine Fin.cases rfl (fun j => ?_) i
      have := congrFun hv j
      simpa [ι, π] using this.symm
    · rintro ⟨z, rfl⟩
      ext j
      rfl
  have hidx_split : ∀ G : AddSubgroup (Fin (n + 1) → ℤ),
      G.index = (G.map π).index * (G.comap ι).index := by
    intro G
    have h1 : G.relIndex (G ⊔ π.ker) * (G ⊔ π.ker).index = G.index :=
      AddSubgroup.relIndex_mul_index le_sup_left
    have h2 : (G ⊔ π.ker).index = (G.map π).index := by
      rw [← AddSubgroup.comap_map_eq, AddSubgroup.index_comap_of_surjective _ hπ_surj]
    have h3 : G.relIndex (G ⊔ π.ker) = G.relIndex π.ker :=
      AddSubgroup.relIndex_sup_left π.ker G
    have h4 : G.relIndex π.ker = (G.comap ι).index := by
      rw [hker]
      let e : ℤ ≃+ ι.range := AddEquiv.ofBijective ι.rangeRestrict
        ⟨fun x y h => hι_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      have hsub : (G.addSubgroupOf ι.range).comap e.toAddMonoidHom = G.comap ι := by
        ext z
        rfl
      rw [AddSubgroup.relIndex, ← hsub, ← AddSubgroup.index_comap_of_surjective _ e.surjective]
      rfl
    rw [← h1, h2, h3, h4, mul_comm]
  let Fset (j : Fin (k + 1)) (Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}) :=
    {G : AddSubgroup (Fin (n + 1) → ℤ) // G.map π = Q.1 ∧ G.comap ι = AddSubgroup.zmultiples ((p ^ j.1 : ℕ) : ℤ)}
  have hfiber_equiv : ∀ (j : Fin (k + 1)) (Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}),
      Nonempty (Fset j Q ≃ (Q.1 →+ ZMod (p ^ j.1))) := by
    intro j Q
    let d : ℕ := p ^ j.1
    have hd : 0 < d := pow_pos hp.pos j.1
    let toFun : Fset j Q → (Q.1 →+ ZMod d) := fun ⟨G, hGπ, hGι⟩ =>
      { toFun := fun q =>
          have hq : q.1 ∈ G.map π := by rw [hGπ]; exact q.2
          (hq.choose 0 : ZMod d)
        map_zero' := by
          dsimp only
          have h0 : (0 : Fin n → ℤ) ∈ G.map π := by rw [hGπ]; exact Q.1.zero_mem
          have hπv : π h0.choose = 0 := h0.choose_spec.2
          have hmem : h0.choose ∈ π.ker := hπv
          rw [hker] at hmem
          rcases hmem with ⟨z, hz⟩
          have hz0 : z = h0.choose 0 := by
            have := congrFun hz 0
            simpa [ι] using this
          have hzK : z ∈ G.comap ι := by
            change ι z ∈ G
            rw [hz]
            exact h0.choose_spec.1
          rw [hGι, AddSubgroup.mem_zmultiples_iff] at hzK
          rcases hzK with ⟨m, hm⟩
          rw [zsmul_eq_mul] at hm
          change (h0.choose 0 : ZMod d) = 0
          rw [← hz0, ← hm]
          have hcast : ((m * (d : ℤ) : ℤ) : ZMod d) = 0 := by simp
          simpa [d] using hcast
        map_add' := fun q₁ q₂ => by
          have h1 : q₁.1 ∈ G.map π := by rw [hGπ]; exact q₁.2
          have h2 : q₂.1 ∈ G.map π := by rw [hGπ]; exact q₂.2
          have h12 : (q₁ + q₂).1 ∈ G.map π := by rw [hGπ]; exact (q₁ + q₂).2
          set v₁ := h1.choose
          set v₂ := h2.choose
          set v₁₂ := h12.choose
          have hdiff_G : v₁₂ - (v₁ + v₂) ∈ G :=
            G.sub_mem h12.choose_spec.1 (G.add_mem h1.choose_spec.1 h2.choose_spec.1)
          have hdiff_ker : v₁₂ - (v₁ + v₂) ∈ π.ker := by
            change π (v₁₂ - (v₁ + v₂)) = 0
            rw [map_sub, map_add, h12.choose_spec.2, h1.choose_spec.2, h2.choose_spec.2]
            exact sub_self _
          rw [hker] at hdiff_ker
          rcases hdiff_ker with ⟨z, hz⟩
          have hz0 : z = v₁₂ 0 - (v₁ 0 + v₂ 0) := by
            have := congrFun hz 0
            simpa [ι] using this
          have hzK : z ∈ G.comap ι := by
            change ι z ∈ G
            rwa [hz]
          rw [hGι, AddSubgroup.mem_zmultiples_iff] at hzK
          rcases hzK with ⟨m, hm⟩
          rw [zsmul_eq_mul] at hm
          have hzd : (d : ℤ) ∣ (v₁₂ 0 - (v₁ 0 + v₂ 0)) := ⟨m, by rw [← hz0, ← hm]; simp [d, mul_comm]⟩
          have heq : ((v₁₂ 0 - (v₁ 0 + v₂ 0) : ℤ) : ZMod d) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hzd
          push_cast at heq
          exact sub_eq_zero.mp heq }
    have toFun_spec : ∀ (G : Fset j Q) (v : Fin (n + 1) → ℤ) (hv : v ∈ G.1) (hq : π v ∈ Q.1),
        toFun G ⟨π v, hq⟩ = (v 0 : ZMod d) := by
      intro ⟨G, hGπ, hGι⟩ v hv hq
      have hmem : π v ∈ G.map π := by rw [hGπ]; exact hq
      set w := hmem.choose
      have hdiff_G : w - v ∈ G := G.sub_mem hmem.choose_spec.1 hv
      have hdiff_ker : w - v ∈ π.ker := by
        change π (w - v) = 0
        rw [map_sub, hmem.choose_spec.2, sub_self]
      rw [hker] at hdiff_ker
      rcases hdiff_ker with ⟨z, hz⟩
      have hz0 : z = w 0 - v 0 := by
        have := congrFun hz 0
        simpa [ι] using this
      have hzK : z ∈ G.comap ι := by
        change ι z ∈ G
        rwa [hz]
      rw [hGι, AddSubgroup.mem_zmultiples_iff] at hzK
      rcases hzK with ⟨m, hm⟩
      rw [zsmul_eq_mul] at hm
      have hzd : (d : ℤ) ∣ (w 0 - v 0) := ⟨m, by rw [← hz0, ← hm]; simp [d, mul_comm]⟩
      have heq : ((w 0 - v 0 : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hzd
      push_cast at heq
      exact sub_eq_zero.mp heq
    let invFun : (Q.1 →+ ZMod d) → Fset j Q := fun φ =>
      let G : AddSubgroup (Fin (n + 1) → ℤ) :=
        { carrier := {v | ∃ h : π v ∈ Q.1, (v 0 : ZMod d) = φ ⟨π v, h⟩}
          zero_mem' := ⟨by rw [map_zero]; exact Q.1.zero_mem, by
            have h0 : (⟨π 0, by rw [map_zero]; exact Q.1.zero_mem⟩ : Q.1) = 0 := by
              ext i; exact congrFun (map_zero π) i
            rw [h0, map_zero]
            simp⟩
          add_mem' := by
            rintro u v ⟨hu, hφu⟩ ⟨hv, hφv⟩
            refine ⟨by rw [map_add]; exact Q.1.add_mem hu hv, ?_⟩
            have : (⟨π (u + v), by rw [map_add]; exact Q.1.add_mem hu hv⟩ : Q.1) =
                ⟨π u, hu⟩ + ⟨π v, hv⟩ := by ext i; exact congrFun (map_add π u v) i
            rw [this, map_add]
            simp [hφu, hφv]
          neg_mem' := by
            rintro u ⟨hu, hφu⟩
            refine ⟨by rw [map_neg]; exact Q.1.neg_mem hu, ?_⟩
            have : (⟨π (-u), by rw [map_neg]; exact Q.1.neg_mem hu⟩ : Q.1) = -⟨π u, hu⟩ := by
              ext i; exact congrFun (map_neg π u) i
            rw [this, map_neg]
            simp [hφu] }
      have hGπ : G.map π = Q.1 := by
        ext q
        simp only [AddSubgroup.mem_map]
        constructor
        · rintro ⟨v, ⟨hv, _⟩, rfl⟩
          exact hv
        · intro hq
          have : NeZero d := ⟨ne_of_gt hd⟩
          obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := d) (φ ⟨q, hq⟩)
          refine ⟨Fin.cons z q, ⟨?_, ?_⟩, ?_⟩
          · change q ∈ Q.1; exact hq
          · change (z : ZMod d) = φ ⟨q, hq⟩; exact hz
          · ext i; rfl
      have hGι : G.comap ι = AddSubgroup.zmultiples (d : ℤ) := by
        ext z
        simp only [AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
        change (∃ h : (0 : Fin n → ℤ) ∈ Q.1, (z : ZMod d) = φ ⟨0, h⟩) ↔ ∃ m : ℤ, m • (d : ℤ) = z
        constructor
        · rintro ⟨_, hz⟩
          have h0 : φ ⟨0, Q.1.zero_mem⟩ = 0 := map_zero φ
          have hz0 : (z : ZMod d) = 0 := hz.trans h0
          obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp hz0
          exact ⟨m, by rw [zsmul_eq_mul]; simp [hm, mul_comm]⟩
        · rintro ⟨m, rfl⟩
          refine ⟨Q.1.zero_mem, ?_⟩
          have h0 : φ ⟨0, Q.1.zero_mem⟩ = 0 := map_zero φ
          rw [h0]
          simp
      ⟨G, hGπ, hGι⟩
    refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }⟩
    · intro G
      ext v
      constructor
      · rintro ⟨hvQ, hvφ⟩
        have hmem : π v ∈ G.1.map π := by rw [G.2.1]; exact hvQ
        rcases hmem with ⟨w, hwG, hπw⟩
        have hφw : toFun G ⟨π w, by rw [hπw]; exact hvQ⟩ = (w 0 : ZMod d) :=
          toFun_spec G w hwG (by rw [hπw]; exact hvQ)
        have hEq0 : (v 0 : ZMod d) = (w 0 : ZMod d) := by
          rw [hvφ]
          convert hφw using 2
          ext i
          exact congrFun hπw.symm i
        have hzd : (d : ℤ) ∣ (v 0 - w 0) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by push_cast; exact sub_eq_zero.mpr hEq0)
        rcases hzd with ⟨m, hm⟩
        have hdiff_in : v - w ∈ G.1 := by
          have hker_vw : v - w ∈ π.ker := by
            change π (v - w) = 0
            rw [map_sub, hπw, sub_self]
          rw [hker] at hker_vw
          rcases hker_vw with ⟨z, hz⟩
          have hz0 : z = v 0 - w 0 := by
            have := congrFun hz 0
            simpa [ι] using this
          rw [← hz]
          change z ∈ G.1.comap ι
          rw [G.2.2, AddSubgroup.mem_zmultiples_iff]
          exact ⟨m, by rw [zsmul_eq_mul, hz0, hm]; simp [d, mul_comm]⟩
        have hv_eq : v = (v - w) + w := by abel
        rw [hv_eq]
        exact G.1.add_mem hdiff_in hwG
      · intro hvG
        have hvQ : π v ∈ Q.1 := by rw [← G.2.1]; exact ⟨v, hvG, rfl⟩
        exact ⟨hvQ, (toFun_spec G v hvG hvQ).symm⟩
    · intro φ
      ext q
      have : NeZero d := ⟨ne_of_gt hd⟩
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := d) (φ q)
      have hvG : Fin.cons z q.1 ∈ (invFun φ).1 := ⟨q.2, hz⟩
      have hspec := toFun_spec (invFun φ) (Fin.cons z q.1) hvG q.2
      convert hspec.trans hz
      ext i
      rfl
  -- Fiber cardinality: Nat.card (Fset j Q) = (p ^ n) ^ j.1
  have hfiber_card : ∀ (j : Fin (k + 1)) (Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}),
      Nat.card (Fset j Q) = (p ^ n) ^ j.1 := by
    intro j Q
    obtain ⟨e1⟩ := hfiber_equiv j Q
    have hQne : Q.1.index ≠ 0 := by rw [Q.2]; exact pow_ne_zero _ hp.ne_zero
    obtain ⟨eQ⟩ := finite_index_iso n Q.1 hQne
    let e2 : (Q.1 →+ ZMod (p ^ j.1)) ≃ ((Fin n → ℤ) →+ ZMod (p ^ j.1)) :=
      { toFun := fun φ => φ.comp eQ.symm.toAddMonoidHom
        invFun := fun ψ => ψ.comp eQ.toAddMonoidHom
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp }
    rw [Nat.card_congr (e1.trans e2), natCard_addMonoidHom_zmod n (p ^ j.1) (pow_pos hp.pos j.1),
        ← pow_mul, mul_comm, pow_mul]
  -- Bijection from (Σ j, Σ Q, Fset j Q) to {G // G.index = p^k}
  let mapTo : (Σ j : Fin (k + 1), Σ Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}, Fset j Q) →
      {G : AddSubgroup (Fin (n + 1) → ℤ) // G.index = p ^ k} :=
    fun ⟨j, Q, ⟨G, hGπ, hGι⟩⟩ =>
      ⟨G, by
        rw [hidx_split G, hGπ, Q.2, hGι, index_zmultiples_nat (p ^ j.1) (pow_pos hp.pos j.1),
            ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]⟩
  have hbij : Function.Bijective mapTo := by
    constructor
    · rintro ⟨j₁, Q₁, ⟨G₁, hG₁π, hG₁ι⟩⟩ ⟨j₂, Q₂, ⟨G₂, hG₂π, hG₂ι⟩⟩ hEq
      have hG : G₁ = G₂ := congrArg Subtype.val hEq
      subst hG
      have hj_eq : j₁ = j₂ := by
        apply Fin.ext
        have h1 : (G₁.comap ι).index = p ^ j₁.1 := by
          rw [hG₁ι, index_zmultiples_nat _ (pow_pos hp.pos j₁.1)]
        have h2 : (G₁.comap ι).index = p ^ j₂.1 := by
          rw [hG₂ι, index_zmultiples_nat _ (pow_pos hp.pos j₂.1)]
        exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)
      subst hj_eq
      have hQ_eq : Q₁ = Q₂ := Subtype.ext (hG₁π.symm.trans hG₂π)
      subst hQ_eq
      rfl
    · rintro ⟨G, hG⟩
      have hmul : (G.map π).index * (G.comap ι).index = p ^ k := (hidx_split G).symm.trans hG
      have hdvd : (G.comap ι).index ∣ p ^ k := ⟨(G.map π).index, by linarith⟩
      obtain ⟨j, hj_le, hK_idx⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hQ_idx : (G.map π).index = p ^ (k - j) := by
        rw [hK_idx] at hmul
        have hpow : p ^ (k - j) * p ^ j = p ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) (hmul.trans hpow.symm)
      have hK_eq : G.comap ι = AddSubgroup.zmultiples (p ^ j : ℤ) :=
        int_subgroup_of_index (p ^ j) (pow_pos hp.pos j) (G.comap ι) hK_idx
      exact ⟨⟨⟨j, Nat.lt_succ_of_le hj_le⟩, ⟨G.map π, hQ_idx⟩, ⟨G, rfl, hK_eq⟩⟩, rfl⟩
  have hfin_Q : ∀ j : Fin (k + 1), Finite {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)} :=
    fun j => finite_subgroups_of_index n (p ^ (k - j.1)) (pow_pos hp.pos _)
  have hfin_F : ∀ (j : Fin (k + 1)) (Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}),
      Finite (Fset j Q) := by
    intro j Q
    obtain ⟨e1⟩ := hfiber_equiv j Q
    have hQne : Q.1.index ≠ 0 := by rw [Q.2]; exact pow_ne_zero _ hp.ne_zero
    obtain ⟨eQ⟩ := finite_index_iso n Q.1 hQne
    have : NeZero (p ^ j.1) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let e2 : (Q.1 →+ ZMod (p ^ j.1)) ≃ ((Fin n → ℤ) →+ ZMod (p ^ j.1)) :=
      { toFun := fun φ => φ.comp eQ.symm.toAddMonoidHom
        invFun := fun ψ => ψ.comp eQ.toAddMonoidHom
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp }
    have hfin_hom : Finite ((Fin n → ℤ) →+ ZMod (p ^ j.1)) := by
      have hc := natCard_addMonoidHom_zmod n (p ^ j.1) (pow_pos hp.pos j.1)
      exact Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
    exact Finite.of_equiv _ (e1.trans e2).symm
  unfold a
  rw [← Nat.card_congr (Equiv.ofBijective mapTo hbij)]
  have hinner : ∀ j : Fin (k + 1),
      Nat.card (Σ Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}, Fset j Q) =
      (p ^ n) ^ j.1 * Nat.card {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)} := by
    intro j
    have _ := hfin_Q j
    have _ := hfin_F j
    let _ := Fintype.ofFinite {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}
    rw [Nat.card_sigma]
    simp only [hfiber_card j, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, mul_comm]
  have _ : ∀ j : Fin (k + 1),
      Finite (Σ Q : {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j.1)}, Fset j Q) := by
    intro j
    have _ := hfin_Q j
    have _ := hfin_F j
    exact inferInstance
  rw [Nat.card_sigma]
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range (fun j => (p ^ n) ^ j * Nat.card {Q : AddSubgroup (Fin n → ℤ) // Q.index = p ^ (k - j)}) (k + 1)

/-! ### Piece 3: Power series `A(x) = 1 / F(x)` and `expand2` -/

private noncomputable def A (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (a p n k : ℚ))

private lemma coeff_A (p n k : ℕ) : PowerSeries.coeff k (A p n) = (a p n k : ℚ) :=
  PowerSeries.coeff_mk k _

private lemma F_mul_A (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) * A p n = 1 := by
  induction n with
  | zero =>
    ext k
    simp only [OMA.S_mo_501665.F, Finset.range_zero, Finset.prod_empty, Polynomial.coe_one, one_mul,
      coeff_A, PowerSeries.coeff_one]
    cases k with
    | zero => simp [a_zero_zero]
    | succ k => simp [a_zero_succ p hp k]
  | succ n ih =>
    have hF : OMA.S_mo_501665.F p (n + 1) =
        OMA.S_mo_501665.F p n * (1 - Polynomial.C ((p ^ n : ℕ) : ℚ) * Polynomial.X) := by
      simp [OMA.S_mo_501665.F, Finset.prod_range_succ]
    let q : ℚ := ((p ^ n : ℕ) : ℚ)
    let P_lin : Polynomial ℚ := 1 - Polynomial.C q * Polynomial.X
    let G : PowerSeries ℚ := PowerSeries.mk (fun j => q ^ j)
    have hA_succ : A p (n + 1) = G * A p n := by
      ext k
      rw [coeff_A, a_succ_eq p hp n k, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i G * PowerSeries.coeff j (A p n))]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [G, q, coeff_A]
    have hlin_G : (↑P_lin : PowerSeries ℚ) * G = 1 := by
      ext k
      simp only [P_lin]
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X, sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
      cases k with
      | zero =>
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
        simp [G]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp only [G, PowerSeries.coeff_mk]
        ring
    rw [hF, Polynomial.coe_mul, hA_succ]
    calc (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) * (↑P_lin : PowerSeries ℚ) * (G * A p n)
        = ((↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) * A p n) * ((↑P_lin : PowerSeries ℚ) * G) := by ring
      _ = 1 * 1 := by rw [ih, hlin_G]
      _ = 1 := one_mul 1

private lemma A_eq_invOfUnit (p : ℕ) (hp : p.Prime) (n : ℕ) :
    PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) = A p n := by
  have hconst : PowerSeries.constantCoeff (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) =
      (Units.mk0 (1 : ℚ) one_ne_zero : ℚ) := by
    rw [Polynomial.constantCoeff_coe, OMA.S_mo_501665.F, Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_prod]
  have hmul : (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) *
      PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) = 1 :=
    PowerSeries.mul_invOfUnit _ _ hconst
  calc PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)
      = 1 * PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) := (one_mul _).symm
    _ = (A p n * (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ)) *
        PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) := by
          rw [mul_comm (A p n), F_mul_A p hp n]
    _ = A p n * ((↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) *
        PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)) := mul_assoc _ _ _
    _ = A p n := by rw [hmul, mul_one]

private noncomputable def expand2 : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk (fun k => if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rfl
    · omega
    · rfl
  map_mul' f g := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            (if i % 2 = 0 then PowerSeries.coeff (i / 2) f else 0) *
            (if j % 2 = 0 then PowerSeries.coeff (j / 2) g else 0))]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => i % 2 = 0)]
      have hodd : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = 0),
          (if i % 2 = 0 then PowerSeries.coeff (i / 2) f else 0) *
          (if (k - i) % 2 = 0 then PowerSeries.coeff ((k - i) / 2) g else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        simp [hi.2]
      rw [hodd, add_zero]
      refine Finset.sum_nbij' (fun i => i / 2) (fun m => 2 * m) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      · intro i hi
        simp only [Finset.mem_filter] at hi
        omega
      · intro m _
        omega
      · intro i hi
        simp only [Finset.mem_filter] at hi
        have h2 : (k - i) % 2 = 0 := by omega
        have h4 : (k - i) / 2 = k / 2 - i / 2 := by omega
        simp [hi.2, h2, h4]
    · simp only [hk, ↓reduceIte]
      symm
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (if i % 2 = 0 then PowerSeries.coeff (i / 2) f else 0) *
        (if j % 2 = 0 then PowerSeries.coeff (j / 2) g else 0))]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      by_cases h1 : i % 2 = 0
      · have h2 : (k - i) % 2 ≠ 0 := by omega
        simp [h1, h2]
      · simp [h1]
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> ring

private lemma expand2_coe_poly (P : Polynomial ℚ) :
    expand2 (↑P : PowerSeries ℚ) = (↑(P.comp (Polynomial.X ^ 2)) : PowerSeries ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coe_add, map_add, ihp, ihq, Polynomial.coe_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.coe_mul, Polynomial.coe_C,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow]
    have hC : expand2 (PowerSeries.C c) = PowerSeries.C c := by
      ext k
      simp only [expand2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_C]
      cases k with
      | zero => simp
      | succ k => split_ifs <;> simp_all
    have hX : expand2 (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 2 := by
      ext k
      simp only [expand2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      split_ifs <;> first | rfl | omega
    rw [hC, hX, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X]

/-! ### Piece 4: Lattice identity, grouping by `G ⊔ H`, and final power series proof -/

private lemma index_inf_mul_sup {G : Type*} [AddCommGroup G] (H K : AddSubgroup G) :
    (H ⊓ K).index * (H ⊔ K).index = H.index * K.index := by
  have h1 : (H ⊓ K).relIndex H * H.index = (H ⊓ K).index :=
    AddSubgroup.relIndex_mul_index inf_le_left
  have h2 : (H ⊓ K).relIndex H = K.relIndex H := AddSubgroup.inf_relIndex_left H K
  have h3 : K.relIndex (H ⊔ K) = K.relIndex H := AddSubgroup.relIndex_sup_right H K
  have h4 : K.relIndex (H ⊔ K) * (H ⊔ K).index = K.index :=
    AddSubgroup.relIndex_mul_index le_sup_right
  calc (H ⊓ K).index * (H ⊔ K).index
      = ((H ⊓ K).relIndex H * H.index) * (H ⊔ K).index := by rw [h1]
    _ = (K.relIndex (H ⊔ K) * H.index) * (H ⊔ K).index := by rw [h2, ← h3]
    _ = H.index * (K.relIndex (H ⊔ K) * (H ⊔ K).index) := by ring
    _ = H.index * K.index := by rw [h4]

private noncomputable def b (p n r : ℕ) : ℕ :=
  Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ r}

private noncomputable def c (p n k : ℕ) : ℕ :=
  Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    (GH.1 ⊓ GH.2).index = p ^ k}

private lemma finite_pairs_inf_index (p : ℕ) (hp : p.Prime) (n k : ℕ) :
    Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      (GH.1 ⊓ GH.2).index = p ^ k} := by
  have hle : ∀ GH : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) // (GH.1 ⊓ GH.2).index = p ^ k},
      (∃ u ≤ k, GH.1.1.index = p ^ u) ∧ (∃ v ≤ k, GH.1.2.index = p ^ v) := by
    intro ⟨⟨G, H⟩, hGH⟩
    have hd1 : G.index ∣ p ^ k := hGH ▸ AddSubgroup.index_dvd_of_le inf_le_left
    have hd2 : H.index ∣ p ^ k := hGH ▸ AddSubgroup.index_dvd_of_le inf_le_right
    exact ⟨(Nat.dvd_prime_pow hp).mp hd1, (Nat.dvd_prime_pow hp).mp hd2⟩
  let toSig : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) // (GH.1 ⊓ GH.2).index = p ^ k} →
      (Σ u : Fin (k + 1), {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ u.1}) ×
      (Σ v : Fin (k + 1), {H : AddSubgroup (Fin n → ℤ) // H.index = p ^ v.1}) :=
    fun GH =>
      let hu := (hle GH).1
      let hv := (hle GH).2
      (⟨⟨hu.choose, Nat.lt_succ_of_le hu.choose_spec.1⟩, ⟨GH.1.1, hu.choose_spec.2⟩⟩,
       ⟨⟨hv.choose, Nat.lt_succ_of_le hv.choose_spec.1⟩, ⟨GH.1.2, hv.choose_spec.2⟩⟩)
  have hinj : Function.Injective toSig := by
    intro x y h
    ext1
    exact Prod.ext (congrArg (fun z => z.1.2.1) h) (congrArg (fun z => z.2.2.1) h)
  have _ : ∀ u : Fin (k + 1), Finite {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ u.1} :=
    fun u => finite_subgroups_of_index n (p ^ u.1) (pow_pos hp.pos _)
  exact Finite.of_injective toSig hinj

private lemma fiber_sup_equiv (p : ℕ) (hp : p.Prime) (n m r : ℕ)
    (S : AddSubgroup (Fin n → ℤ)) (hS : S.index = p ^ m) :
    Nonempty ({GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S ∧ (GH.1 ⊓ GH.2).relIndex S = p ^ r} ≃
      {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ r}) := by
  have hSne : S.index ≠ 0 := by rw [hS]; exact pow_ne_zero _ hp.ne_zero
  obtain ⟨e⟩ := finite_index_iso n S hSne
  let pull : AddSubgroup (Fin n → ℤ) → AddSubgroup (Fin n → ℤ) :=
    fun H => (H.addSubgroupOf S).map e.toAddMonoidHom
  let push : AddSubgroup (Fin n → ℤ) → AddSubgroup (Fin n → ℤ) :=
    fun K => (K.comap e.toAddMonoidHom).map S.subtype
  have hpull_push : ∀ K : AddSubgroup (Fin n → ℤ), pull (push K) = K := by
    intro K
    ext x
    simp only [pull, push, AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨s, ⟨t, ht, hst⟩, rfl⟩
      have hts : t = s := Subtype.ext hst
      rwa [← hts]
    · intro hx
      refine ⟨e.symm x, ⟨e.symm x, by simpa using hx, rfl⟩, e.apply_symm_apply x⟩
  have hpush_pull : ∀ H : AddSubgroup (Fin n → ℤ), H ≤ S → push (pull H) = H := by
    intro H hHS
    ext x
    simp only [pull, push, AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨s, ⟨t, ht, het⟩, rfl⟩
      have hts : t = s := e.injective het
      rwa [← hts]
    · intro hx
      exact ⟨⟨x, hHS hx⟩, ⟨⟨x, hHS hx⟩, hx, rfl⟩, rfl⟩
  have hpush_le : ∀ K : AddSubgroup (Fin n → ℤ), push K ≤ S := by
    intro K x hx
    rcases hx with ⟨s, _, rfl⟩
    exact s.2
  have hpull_sup : ∀ H₁ H₂ : AddSubgroup (Fin n → ℤ), H₁ ≤ S → H₂ ≤ S →
      pull (H₁ ⊔ H₂) = pull H₁ ⊔ pull H₂ := by
    intro H₁ H₂ h1 h2
    have hsub : (H₁ ⊔ H₂).addSubgroupOf S = H₁.addSubgroupOf S ⊔ H₂.addSubgroupOf S := by
      apply le_antisymm
      · intro s hs
        rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_sup] at hs
        rcases hs with ⟨x, hx, y, hy, hxy⟩
        rw [AddSubgroup.mem_sup]
        exact ⟨⟨x, h1 hx⟩, hx, ⟨y, h2 hy⟩, hy, Subtype.ext hxy⟩
      · exact sup_le (AddSubgroup.addSubgroupOf_mono S le_sup_left) (AddSubgroup.addSubgroupOf_mono S le_sup_right)
    simp only [pull, hsub, AddSubgroup.map_sup]
  have hpull_inf : ∀ H₁ H₂ : AddSubgroup (Fin n → ℤ),
      pull (H₁ ⊓ H₂) = pull H₁ ⊓ pull H₂ := by
    intro H₁ H₂
    have hsub : (H₁ ⊓ H₂).addSubgroupOf S = H₁.addSubgroupOf S ⊓ H₂.addSubgroupOf S := by
      ext s; rfl
    simp only [pull, hsub]
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨s, h1, rfl⟩, ⟨s, h2, rfl⟩⟩
    · rintro ⟨⟨s₁, h1, rfl⟩, ⟨s₂, h2, heq⟩⟩
      have h12 : s₁ = s₂ := e.injective heq.symm
      subst h12
      exact ⟨s₁, ⟨h1, h2⟩, rfl⟩
  have hpull_top : pull S = ⊤ := by
    ext x
    simp only [pull, AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_top, iff_true]
    exact ⟨e.symm x, (e.symm x).2, e.apply_symm_apply x⟩
  have hpull_idx : ∀ H : AddSubgroup (Fin n → ℤ), (pull H).index = H.relIndex S := by
    intro H
    rw [AddSubgroup.relIndex]
    have hcomap : (pull H).comap e.toAddMonoidHom = H.addSubgroupOf S := by
      ext s
      simp only [pull, AddSubgroup.mem_comap, AddSubgroup.mem_map]
      constructor
      · rintro ⟨t, ht, hte⟩
        rwa [← e.injective hte]
      · intro hs
        exact ⟨s, hs, rfl⟩
    rw [← hcomap, AddSubgroup.index_comap_of_surjective _ e.surjective]
  refine ⟨{
    toFun := fun ⟨⟨G, H⟩, hsup, hinf⟩ =>
      have hGS : G ≤ S := hsup ▸ le_sup_left
      have hHS : H ≤ S := hsup ▸ le_sup_right
      ⟨(pull G, pull H), by rw [← hpull_sup G H hGS hHS, hsup, hpull_top],
        by rw [← hpull_inf G H, hpull_idx, hinf]⟩
    invFun := fun ⟨⟨G', H'⟩, hsup', hinf'⟩ =>
      have h1 := hpush_le G'
      have h2 := hpush_le H'
      have hsup : push G' ⊔ push H' = S := by
        have hpull_eq : pull (push G' ⊔ push H') = pull S := by
          rw [hpull_sup _ _ h1 h2, hpull_push, hpull_push, hsup', hpull_top]
        have hle : push G' ⊔ push H' ≤ S := sup_le h1 h2
        rw [← hpush_pull (push G' ⊔ push H') hle, hpull_eq, hpush_pull S le_rfl]
      have hinf : (push G' ⊓ push H').relIndex S = p ^ r := by
        rw [← hpull_idx, hpull_inf, hpull_push, hpull_push, hinf']
      ⟨(push G', push H'), hsup, hinf⟩
    left_inv := fun ⟨⟨G, H⟩, hsup, _⟩ => by
      ext1
      exact Prod.ext (hpush_pull G (hsup ▸ le_sup_left)) (hpush_pull H (hsup ▸ le_sup_right))
    right_inv := fun ⟨⟨G', H'⟩, _, _⟩ => by
      ext1
      exact Prod.ext (hpull_push G') (hpull_push H') }⟩

private lemma c_eq_conv (p : ℕ) (hp : p.Prime) (n k : ℕ) :
    c p n k = ∑ m ∈ Finset.range (k + 1), a p n m * b p n (k - m) := by
  let Fset (m : Fin (k + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}) :=
    {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - m.1)}
  let mapTo : (Σ m : Fin (k + 1), Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) →
      {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) // (GH.1 ⊓ GH.2).index = p ^ k} :=
    fun ⟨m, S, ⟨GH, hsup, hrel⟩⟩ =>
      ⟨GH, by
        have hle : GH.1 ⊓ GH.2 ≤ S.1 := hsup ▸ inf_le_left.trans le_sup_left
        rw [← AddSubgroup.relIndex_mul_index hle, hrel, S.2, ← pow_add,
            Nat.sub_add_cancel (Nat.le_of_lt_succ m.2)]⟩
  have hbij : Function.Bijective mapTo := by
    constructor
    · rintro ⟨m₁, S₁, ⟨GH₁, hsup₁, _⟩⟩ ⟨m₂, S₂, ⟨GH₂, hsup₂, _⟩⟩ hEq
      have hGH : GH₁ = GH₂ := congrArg Subtype.val hEq
      subst hGH
      have hS : S₁.1 = S₂.1 := hsup₁.symm.trans hsup₂
      have hm : m₁ = m₂ := by
        apply Fin.ext
        have h1 : S₁.1.index = p ^ m₁.1 := S₁.2
        have h2 : S₁.1.index = p ^ m₂.1 := hS ▸ S₂.2
        exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)
      subst hm
      have hS' : S₁ = S₂ := Subtype.ext hS
      subst hS'
      rfl
    · rintro ⟨GH, hGH⟩
      have hle : GH.1 ⊓ GH.2 ≤ GH.1 ⊔ GH.2 := inf_le_left.trans le_sup_left
      have hdvd : (GH.1 ⊔ GH.2).index ∣ p ^ k := hGH ▸ AddSubgroup.index_dvd_of_le hle
      obtain ⟨m, hm_le, hS_idx⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hrel : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) = p ^ (k - m) := by
        have hmul := AddSubgroup.relIndex_mul_index hle
        rw [hGH, hS_idx] at hmul
        have hpow : p ^ (k - m) * p ^ m = p ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hm_le]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) (hmul.trans hpow.symm)
      exact ⟨⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ⟨GH.1 ⊔ GH.2, hS_idx⟩, ⟨GH, rfl, hrel⟩⟩, rfl⟩
  have hfin_S : ∀ m : Fin (k + 1), Finite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1} :=
    fun m => finite_subgroups_of_index n (p ^ m.1) (pow_pos hp.pos _)
  have hfin_F : ∀ (m : Fin (k + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}),
      Finite (Fset m S) := by
    intro m S
    obtain ⟨e⟩ := fiber_sup_equiv p hp n m.1 (k - m.1) S.1 S.2
    have _ : Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ (k - m.1)} := by
      have _ := finite_pairs_inf_index p hp n (k - m.1)
      let f : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
          GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ (k - m.1)} →
          {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
          (GH.1 ⊓ GH.2).index = p ^ (k - m.1)} := fun x => ⟨x.1, x.2.2⟩
      exact Finite.of_injective f (fun x y hxy => Subtype.ext (congrArg (fun z => z.1) hxy))
    exact Finite.of_equiv _ e.symm
  have hcard_F : ∀ (m : Fin (k + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}),
      Nat.card (Fset m S) = b p n (k - m.1) := by
    intro m S
    obtain ⟨e⟩ := fiber_sup_equiv p hp n m.1 (k - m.1) S.1 S.2
    exact Nat.card_congr e
  unfold c
  rw [← Nat.card_congr (Equiv.ofBijective mapTo hbij)]
  have _ : ∀ m : Fin (k + 1),
      Finite (Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) := by
    intro m
    have _ := hfin_S m
    have _ := hfin_F m
    exact inferInstance
  rw [Nat.card_sigma]
  have hinner : ∀ m : Fin (k + 1),
      Nat.card (Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) =
      a p n m.1 * b p n (k - m.1) := by
    intro m
    have _ := hfin_S m
    have _ := hfin_F m
    let _ := Fintype.ofFinite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}
    rw [Nat.card_sigma]
    simp only [hcard_F m, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, a]
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range (fun m => a p n m * b p n (k - m)) (k + 1)

private lemma a_sq_eq_conv (p : ℕ) (hp : p.Prime) (n k : ℕ) :
    ∑ u ∈ Finset.range (k + 1), a p n u * a p n (k - u) =
      ∑ m ∈ Finset.range (k / 2 + 1), a p n m * b p n (k - 2 * m) := by
  let Pset := {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    GH.1.index * GH.2.index = p ^ k}
  -- LHS = Nat.card Pset
  have hlhs : Nat.card Pset = ∑ u ∈ Finset.range (k + 1), a p n u * a p n (k - u) := by
    let mapL : (Σ u : Fin (k + 1),
        {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ u.1} ×
        {H : AddSubgroup (Fin n → ℤ) // H.index = p ^ (k - u.1)}) → Pset :=
      fun ⟨u, ⟨G, hG⟩, ⟨H, hH⟩⟩ =>
        ⟨(G, H), by rw [hG, hH, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ u.2)]⟩
    have hbijL : Function.Bijective mapL := by
      constructor
      · rintro ⟨u₁, ⟨G₁, hG₁⟩, ⟨H₁, hH₁⟩⟩ ⟨u₂, ⟨G₂, hG₂⟩, ⟨H₂, hH₂⟩⟩ hEq
        have hGH : (G₁, H₁) = (G₂, H₂) := congrArg Subtype.val hEq
        have hG : G₁ = G₂ := congrArg Prod.fst hGH
        have hH : H₁ = H₂ := congrArg Prod.snd hGH
        subst hG; subst hH
        have hu : u₁ = u₂ := by
          apply Fin.ext
          exact Nat.pow_right_injective hp.two_le (hG₁.symm.trans hG₂)
        subst hu
        rfl
      · rintro ⟨⟨G, H⟩, hGH⟩
        have hdvd : G.index ∣ p ^ k := ⟨H.index, hGH.symm⟩
        obtain ⟨u, hu_le, hG⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        have hH : H.index = p ^ (k - u) := by
          rw [hG] at hGH
          have hpow : p ^ u * p ^ (k - u) = p ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' hu_le]
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos u) (hGH.trans hpow.symm)
        exact ⟨⟨⟨u, Nat.lt_succ_of_le hu_le⟩, ⟨G, hG⟩, ⟨H, hH⟩⟩, rfl⟩
    have _ : ∀ u : Fin (k + 1),
        Finite ({G : AddSubgroup (Fin n → ℤ) // G.index = p ^ u.1} ×
          {H : AddSubgroup (Fin n → ℤ) // H.index = p ^ (k - u.1)}) := by
      intro u
      have _ := finite_subgroups_of_index n (p ^ u.1) (pow_pos hp.pos _)
      have _ := finite_subgroups_of_index n (p ^ (k - u.1)) (pow_pos hp.pos _)
      exact inferInstance
    rw [← Nat.card_congr (Equiv.ofBijective mapL hbijL), Nat.card_sigma]
    simp_rw [Nat.card_prod]
    exact Fin.sum_univ_eq_sum_range (fun u => a p n u * a p n (k - u)) (k + 1)
  -- RHS = Nat.card Pset
  have hrhs : Nat.card Pset = ∑ m ∈ Finset.range (k / 2 + 1), a p n m * b p n (k - 2 * m) := by
    let Fset (m : Fin (k / 2 + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}) :=
      {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - 2 * m.1)}
    let mapR : (Σ m : Fin (k / 2 + 1), Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) →
        Pset :=
      fun ⟨m, S, ⟨GH, hsup, hrel⟩⟩ =>
        ⟨GH, by
          have hle : GH.1 ⊓ GH.2 ≤ S.1 := hsup ▸ inf_le_left.trans le_sup_left
          rw [← index_inf_mul_sup, hsup, ← AddSubgroup.relIndex_mul_index hle, hrel, S.2,
              mul_assoc, ← pow_add, ← pow_add]
          congr 1
          omega⟩
    have hbijR : Function.Bijective mapR := by
      constructor
      · rintro ⟨m₁, S₁, ⟨GH₁, hsup₁, _⟩⟩ ⟨m₂, S₂, ⟨GH₂, hsup₂, _⟩⟩ hEq
        have hGH : GH₁ = GH₂ := congrArg Subtype.val hEq
        subst hGH
        have hS : S₁.1 = S₂.1 := hsup₁.symm.trans hsup₂
        have hm : m₁ = m₂ := by
          apply Fin.ext
          have h1 : S₁.1.index = p ^ m₁.1 := S₁.2
          have h2 : S₁.1.index = p ^ m₂.1 := hS ▸ S₂.2
          exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)
        subst hm
        have hS' : S₁ = S₂ := Subtype.ext hS
        subst hS'
        rfl
      · rintro ⟨GH, hGH⟩
        have hle : GH.1 ⊓ GH.2 ≤ GH.1 ⊔ GH.2 := inf_le_left.trans le_sup_left
        have hprod : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * ((GH.1 ⊔ GH.2).index * (GH.1 ⊔ GH.2).index) = p ^ k := by
          rw [← mul_assoc, AddSubgroup.relIndex_mul_index hle, index_inf_mul_sup, hGH]
        have hdvd_sq : (GH.1 ⊔ GH.2).index * (GH.1 ⊔ GH.2).index ∣ p ^ k :=
          ⟨(GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2), by linarith⟩
        have hdvd : (GH.1 ⊔ GH.2).index ∣ p ^ k :=
          dvd_trans (dvd_mul_right _ _) hdvd_sq
        obtain ⟨m, _, hS_idx⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        have h2m_le : 2 * m ≤ k := by
          rw [hS_idx, ← pow_add, ← two_mul] at hdvd_sq
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_sq
        have hrel : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) = p ^ (k - 2 * m) := by
          rw [hS_idx, ← pow_add, ← two_mul] at hprod
          have hpow : p ^ (k - 2 * m) * p ^ (2 * m) = p ^ k := by
            rw [← pow_add, Nat.sub_add_cancel h2m_le]
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (hprod.trans hpow.symm)
        exact ⟨⟨⟨m, by omega⟩, ⟨GH.1 ⊔ GH.2, hS_idx⟩, ⟨GH, rfl, hrel⟩⟩, rfl⟩
    have hfin_S : ∀ m : Fin (k / 2 + 1), Finite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1} :=
      fun m => finite_subgroups_of_index n (p ^ m.1) (pow_pos hp.pos _)
    have hfin_F : ∀ (m : Fin (k / 2 + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}),
        Finite (Fset m S) := by
      intro m S
      obtain ⟨e⟩ := fiber_sup_equiv p hp n m.1 (k - 2 * m.1) S.1 S.2
      have _ : Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
          GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ (k - 2 * m.1)} := by
        have _ := finite_pairs_inf_index p hp n (k - 2 * m.1)
        let f : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
            GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ (k - 2 * m.1)} →
            {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
            (GH.1 ⊓ GH.2).index = p ^ (k - 2 * m.1)} := fun x => ⟨x.1, x.2.2⟩
        exact Finite.of_injective f (fun x y hxy => Subtype.ext (congrArg (fun z => z.1) hxy))
      exact Finite.of_equiv _ e.symm
    have hcard_F : ∀ (m : Fin (k / 2 + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}),
        Nat.card (Fset m S) = b p n (k - 2 * m.1) := by
      intro m S
      obtain ⟨e⟩ := fiber_sup_equiv p hp n m.1 (k - 2 * m.1) S.1 S.2
      exact Nat.card_congr e
    rw [← Nat.card_congr (Equiv.ofBijective mapR hbijR)]
    have _ : ∀ m : Fin (k / 2 + 1),
        Finite (Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) := by
      intro m
      have _ := hfin_S m
      have _ := hfin_F m
      exact inferInstance
    rw [Nat.card_sigma]
    have hinner : ∀ m : Fin (k / 2 + 1),
        Nat.card (Σ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}, Fset m S) =
        a p n m.1 * b p n (k - 2 * m.1) := by
      intro m
      have _ := hfin_S m
      have _ := hfin_F m
      let _ := Fintype.ofFinite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ m.1}
      rw [Nat.card_sigma]
      simp only [hcard_F m, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card, a]
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range (fun m => a p n m * b p n (k - 2 * m)) (k / 2 + 1)
  exact hlhs.symm.trans hrhs

private noncomputable def B (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun r => (b p n r : ℚ))

private noncomputable def C (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (c p n k : ℚ))

private lemma main_proof : ∀ p : ℕ, p.Prime → ∀ n k : ℕ, 0 < n → 0 < k →
    PowerSeries.coeff (R := ℚ) k
        ((↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
          (PowerSeries.invOfUnit (↑(OMA.S_mo_501665.F p n) : PowerSeries ℚ)
            (Units.mk0 1 one_ne_zero)) ^ 3) =
      Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        (GH.1 ⊓ GH.2).relIndex ⊤ = p ^ k} := by
  intro p hp n k _ _
  have hCA : C p n = A p n * B p n := by
    ext r
    rw [C, PowerSeries.coeff_mk, c_eq_conv p hp n r, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (A p n) * PowerSeries.coeff j (B p n))]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [A, B]
  have hA2 : A p n ^ 2 = expand2 (A p n) * B p n := by
    ext r
    rw [sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (A p n) * PowerSeries.coeff j (A p n))]
    have hlhs : ∑ u ∈ Finset.range (r + 1), PowerSeries.coeff u (A p n) * PowerSeries.coeff (r - u) (A p n) =
        ((∑ u ∈ Finset.range (r + 1), a p n u * a p n (r - u) : ℕ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun u _ => by simp [coeff_A]
    rw [hlhs, a_sq_eq_conv p hp n r, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (expand2 (A p n)) * PowerSeries.coeff j (B p n))]
    push_cast
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun i => i % 2 = 0)]
    have hodd : ∑ i ∈ (Finset.range (r + 1)).filter (fun i => ¬ i % 2 = 0),
        PowerSeries.coeff i (expand2 (A p n)) * PowerSeries.coeff (r - i) (B p n) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [expand2, hi.2]
    rw [hodd, add_zero]
    refine Finset.sum_nbij' (fun i => i / 2) (fun m => 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter] at hi
      omega
    · intro m _
      omega
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have hsub : r - i = r - 2 * (i / 2) := by omega
      simp [expand2, hi.2, coeff_A, B, hsub]
  have hF2 : (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * expand2 (A p n) = 1 := by
    rw [← expand2_coe_poly, ← map_mul, F_mul_A p hp n, map_one]
  have hB : B p n = (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * A p n ^ 2 := by
    calc B p n
        = 1 * B p n := (one_mul _).symm
      _ = ((↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * expand2 (A p n)) * B p n := by
            rw [hF2]
      _ = (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * (expand2 (A p n) * B p n) :=
            mul_assoc _ _ _
      _ = (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * A p n ^ 2 := by
            rw [← hA2]
  have hC_eq : (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) * A p n ^ 3 = C p n := by
    rw [hCA, hB]
    ring
  rw [A_eq_invOfUnit p hp n, hC_eq, C, PowerSeries.coeff_mk]
  congr 1
  unfold c
  refine Nat.card_congr (Equiv.subtypeEquivRight fun GH => ?_)
  rw [AddSubgroup.relIndex_top_right]

end OMA.S_mo_501665_Proof

theorem OMA.solution : type_of% @OMA.S_mo_501665.main :=
  OMA.S_mo_501665_Proof.main_proof
