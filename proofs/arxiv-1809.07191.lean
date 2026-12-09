import OMAStatements.S_arxiv_1809_07191
import Mathlib

namespace OMA.S_arxiv_1809_07191

private lemma rat_den_div_mem (G : AddSubgroup ℚ) (q : ℚ) (hq : ∀ x ∈ G, q * x ∈ G) :
    ∀ x ∈ G, x / (q.den : ℚ) ∈ G := by
  intro x hx
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hgcd : Int.gcd q.num (q.den : ℤ) = 1 := by
    simpa [Int.gcd, Int.natAbs_natCast] using hcop
  have hbez := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
  rw [hgcd] at hbez
  have hbezQ : (1 : ℚ) = (q.num : ℚ) * (Int.gcdA q.num (q.den : ℤ) : ℚ) +
      (q.den : ℚ) * (Int.gcdB q.num (q.den : ℤ) : ℚ) := by
    exact_mod_cast hbez
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hxdiv : x / (q.den : ℚ) =
      (Int.gcdA q.num (q.den : ℤ) : ℚ) * (q * x) +
      (Int.gcdB q.num (q.den : ℤ) : ℚ) * x := by
    calc
      x / (q.den : ℚ) = ((1 : ℚ) * x) / (q.den : ℚ) := by rw [one_mul]
      _ = (((q.num : ℚ) * (Int.gcdA q.num (q.den : ℤ) : ℚ) +
            (q.den : ℚ) * (Int.gcdB q.num (q.den : ℤ) : ℚ)) * x) / (q.den : ℚ) := by
            rw [← hbezQ]
      _ = (Int.gcdA q.num (q.den : ℤ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ) * x) +
            (Int.gcdB q.num (q.den : ℤ) : ℚ) * x := by
            field_simp [hden0]
      _ = (Int.gcdA q.num (q.den : ℤ) : ℚ) * (q * x) +
            (Int.gcdB q.num (q.den : ℤ) : ℚ) * x := by rw [← hqeq]
  rw [hxdiv]
  have h1 : (Int.gcdA q.num (q.den : ℤ) : ℚ) * (q * x) ∈ G := by
    simpa [zsmul_eq_mul] using G.zsmul_mem (hq x hx) (Int.gcdA q.num (q.den : ℤ))
  have h2 : (Int.gcdB q.num (q.den : ℤ) : ℚ) * x ∈ G := by
    simpa [zsmul_eq_mul] using G.zsmul_mem hx (Int.gcdB q.num (q.den : ℤ))
  exact G.add_mem h1 h2

private lemma inv_nat_mem_closure (G : AddSubgroup ℚ) :
    ∀ d : ℕ, 0 < d → (∀ x ∈ G, x / (d : ℚ) ∈ G) →
      (d : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd_pos hdiv
    rcases Nat.eq_or_lt_of_le hd_pos with rfl | hd_gt1
    · simpa using (Subring.closure (invertedPrimes G)).one_mem
    · have hd_ne1 : d ≠ 1 := Nat.ne_of_gt hd_gt1
      set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd_ne1
      have hpd : p ∣ d := Nat.minFac_dvd d
      set k := d / p
      have hpk : p * k = d := Nat.mul_div_cancel' hpd
      have hp_pos : 0 < p := hp.pos
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, mul_zero] at hpk
          omega
        · exact hk_pos
      have hk_lt : k < d := Nat.div_lt_self hd_pos hp.one_lt
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hdiv_p1 : ∀ x ∈ G, x / (p : ℚ) ∈ G := by
        intro x hx
        have hxd : x / (d : ℚ) ∈ G := hdiv x hx
        have heq : x / (p : ℚ) = (k : ℚ) * (x / (d : ℚ)) := by
          have hdQ : (d : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hpk.symm
          rw [hdQ]
          field_simp [hp0, hk0]
        rw [heq]
        simpa [nsmul_eq_mul] using G.nsmul_mem hxd k
      have hdiv_pn : ∀ x ∈ G, ∀ n : ℕ, x / (p : ℚ) ^ n ∈ G := by
        intro x hx n
        induction n with
        | zero => simpa using hx
        | succ n ihn =>
          have heq : x / (p : ℚ) ^ (n + 1) = (x / (p : ℚ) ^ n) / (p : ℚ) := by
            rw [pow_succ, div_div]
          rw [heq]
          exact hdiv_p1 _ ihn
      have hp_mem : (p : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
        Subring.subset_closure ⟨p, hp, rfl, hdiv_pn⟩
      have hdiv_k : ∀ x ∈ G, x / (k : ℚ) ∈ G := by
        intro x hx
        have hxd : x / (d : ℚ) ∈ G := hdiv x hx
        have heq : x / (k : ℚ) = (p : ℚ) * (x / (d : ℚ)) := by
          have hdQ : (d : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hpk.symm
          rw [hdQ]
          field_simp [hp0, hk0]
        rw [heq]
        simpa [nsmul_eq_mul] using G.nsmul_mem hxd p
      have hk_mem : (k : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
        ih k hk_lt hk_pos hdiv_k
      have hd_inv : (d : ℚ)⁻¹ = (p : ℚ)⁻¹ * (k : ℚ)⁻¹ := by
        have hdQ : (d : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hpk.symm
        rw [hdQ, mul_inv]
      rw [hd_inv]
      exact (Subring.closure (invertedPrimes G)).mul_mem hp_mem hk_mem

private lemma end_apply_eq {G : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ G)
    (φ : AddMonoid.End G) (x : G) :
    (φ x : ℚ) = (φ ⟨1, h1⟩ : ℚ) * (x : ℚ) := by
  have hd_ne : ((x : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x : ℚ).den_nz
  have hrelG : (x : ℚ).den • x = (x : ℚ).num • (⟨1, h1⟩ : G) := by
    ext
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul, mul_one]
    rw [mul_comm]
    exact (Rat.mul_den_eq_num (x : ℚ))
  have hrelφ := congrArg φ hrelG
  rw [map_nsmul, map_zsmul] at hrelφ
  have hrelQ := congrArg (fun g : G => (g : ℚ)) hrelφ
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hrelQ
  have hxq : (x : ℚ) = ((x : ℚ).num : ℚ) / ((x : ℚ).den : ℚ) := (Rat.num_div_den (x : ℚ)).symm
  rw [hxq]
  field_simp [hd_ne]
  linarith [hrelQ]

end OMA.S_arxiv_1809_07191

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  let R : Subring ℚ :=
    { carrier := {q : ℚ | ∀ x ∈ G, q * x ∈ G}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [mul_assoc]
        exact ha _ (hb x hx)
      one_mem' := fun x hx => by simpa using hx
      add_mem' := fun {a b} ha hb x hx => by
        rw [add_mul]
        exact G.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => by simpa using G.zero_mem
      neg_mem' := fun {a} ha x hx => by
        rw [neg_mul]
        exact G.neg_mem (ha x hx) }
  have hEq : Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G) = R := by
    apply le_antisymm
    · rw [Subring.closure_le]
      intro r hr x hx
      rcases hr with ⟨p, _, rfl, hdiv⟩
      simpa [div_eq_mul_inv, mul_comm] using hdiv x hx 1
    · intro q hq
      have hdiv := OMA.S_arxiv_1809_07191.rat_den_div_mem G q hq
      have hden_pos : 0 < q.den := q.pos
      have hinv := OMA.S_arxiv_1809_07191.inv_nat_mem_closure G q.den hden_pos hdiv
      have hnum : (q.num : ℚ) ∈ Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G) := by
        simpa using (Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G)).intCast_mem q.num
      have hqeq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (Rat.num_div_den q).symm
      rw [hqeq]
      exact (Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G)).mul_mem hnum hinv
  let e1 : Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G) ≃+* R :=
    { toFun := fun q => ⟨q.1, hEq ▸ q.2⟩
      invFun := fun q => ⟨q.1, hEq.symm ▸ q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e2 : R ≃+* AddMonoid.End G :=
    { toFun := fun q =>
        { toFun := fun x => ⟨q.1 * x.1, q.2 x.1 x.2⟩
          map_zero' := Subtype.ext (mul_zero q.1)
          map_add' := fun x y => Subtype.ext (mul_add q.1 x.1 y.1) }
      invFun := fun φ =>
        ⟨(φ ⟨1, h1⟩ : ℚ), fun x hx => by
          have h := OMA.S_arxiv_1809_07191.end_apply_eq h1 φ ⟨x, hx⟩
          rw [← h]
          exact (φ ⟨x, hx⟩).2⟩
      left_inv := fun q => Subtype.ext (mul_one q.1)
      right_inv := fun φ => by
        ext x
        exact (OMA.S_arxiv_1809_07191.end_apply_eq h1 φ x).symm
      map_mul' := fun a b => by
        ext x
        exact mul_assoc a.1 b.1 x.1
      map_add' := fun a b => by
        ext x
        exact add_mul a.1 b.1 x.1 }
  exact ⟨e1.trans e2⟩
