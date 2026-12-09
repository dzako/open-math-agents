import OMAStatements.S_mo_177678
import Mathlib

open OMA.S_mo_177678
open FreeAbelianGroup

namespace OMA_mo_177678_proof

private lemma exists_nsmul_eq (y : Additive ℂˣ) (d : ℕ) (hd : 0 < d) :
    ∃ r : Additive ℂˣ, d • r = y := by
  let z : ℂ := ((Additive.toMul y : ℂˣ) : ℂ)
  have hz : z ≠ 0 := (Additive.toMul y).ne_zero
  let w : ℂ := Complex.exp (Complex.log z / (d : ℂ))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 w hw
  refine ⟨Additive.ofMul u, ?_⟩
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_ofMul]
  apply Units.ext
  change (w ^ d : ℂ) = z
  rw [show w ^ d = Complex.exp ((d : ℂ) * (Complex.log z / (d : ℂ))) from
    (Complex.exp_nat_mul (Complex.log z / (d : ℂ)) d).symm]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mul_div_cancel₀ _ hd0, Complex.exp_log hz]

private lemma exists_root_compat {Q : Type*} [AddCommGroup Q]
    (H : AddSubgroup Q) (f : H →+ Additive ℂˣ) (q : Q) :
    ∃ r : Additive ℂˣ, ∀ (n : ℤ) (hn : n • q ∈ H), f ⟨n • q, hn⟩ = n • r := by
  by_cases hex : ∃ d : ℕ, 0 < d ∧ (d : ℤ) • q ∈ H
  · classical
    let d : ℕ := Nat.find hex
    have hd_spec : 0 < d ∧ (d : ℤ) • q ∈ H := Nat.find_spec hex
    have hd_pos : 0 < d := hd_spec.1
    have hd_mem : (d : ℤ) • q ∈ H := hd_spec.2
    have hd_min : ∀ m < d, ¬ (0 < m ∧ (m : ℤ) • q ∈ H) := fun m hm => Nat.find_min hex hm
    obtain ⟨r, hr⟩ := exists_nsmul_eq (f ⟨(d : ℤ) • q, hd_mem⟩) d hd_pos
    refine ⟨r, ?_⟩
    intro n hn
    have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
    let k : ℤ := n / (d : ℤ)
    let m : ℤ := n % (d : ℤ)
    have hdiv : (d : ℤ) * k + m = n := Int.mul_ediv_add_emod n (d : ℤ)
    have hm_nonneg : 0 ≤ m := Int.emod_nonneg n hdZ.ne'
    have hm_lt : m < (d : ℤ) := Int.emod_lt_of_pos n hdZ
    have hm_mem : m • q ∈ H := by
      have h1 : m • q = n • q - k • ((d : ℤ) • q) := by
        rw [← mul_zsmul, sub_eq_add_neg, ← sub_zsmul]
        congr 1
        linarith
      rw [h1]
      exact H.sub_mem hn (H.zsmul_mem hd_mem k)
    have hm_zero : m = 0 := by
      have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      have hm_nat_lt : m.toNat < d := by omega
      have hnot := hd_min m.toNat hm_nat_lt
      have hm_nat_zero : m.toNat = 0 := by
        by_contra hne
        exact hnot ⟨Nat.pos_of_ne_zero hne, hm_nat.symm ▸ hm_mem⟩
      omega
    have hn_eq : n = k * (d : ℤ) := by linarith
    have hsub_eq : (⟨n • q, hn⟩ : H) = k • (⟨(d : ℤ) • q, hd_mem⟩ : H) := by
      apply Subtype.ext
      change n • q = k • ((d : ℤ) • q)
      rw [← mul_zsmul, hn_eq]
    rw [hsub_eq, map_zsmul, ← hr, ← natCast_zsmul, ← mul_zsmul, hn_eq]
  · refine ⟨0, ?_⟩
    intro n hn
    rw [zsmul_zero]
    by_cases hn0 : n = 0
    · subst hn0
      have : (⟨(0 : ℤ) • q, hn⟩ : H) = 0 := by
        apply Subtype.ext
        simp
      rw [this, map_zero]
    · exfalso
      apply hex
      refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
      rcases Int.natAbs_eq n with h | h
      · rw [← h]
        exact hn
      · have hneg : (n.natAbs : ℤ) = -n := by omega
        rw [hneg, neg_zsmul]
        exact H.neg_mem hn

private lemma mem_sup_closure_singleton {Q : Type*} [AddCommGroup Q]
    (H : AddSubgroup Q) (q : Q) {x : Q}
    (hx : x ∈ H ⊔ AddSubgroup.closure ({q} : Set Q)) :
    ∃ h : H, ∃ n : ℤ, h.1 + n • q = x := by
  rw [AddSubgroup.mem_sup] at hx
  rcases hx with ⟨h, hh, y, hy, hxy⟩
  rw [AddSubgroup.mem_closure_singleton] at hy
  rcases hy with ⟨n, rfl⟩
  exact ⟨⟨h, hh⟩, n, hxy⟩

private lemma extend_one {Q : Type*} [AddCommGroup Q]
    (H : AddSubgroup Q) (f : H →+ Additive ℂˣ) (q : Q) :
    ∃ g : (H ⊔ AddSubgroup.closure ({q} : Set Q) : AddSubgroup Q) →+ Additive ℂˣ,
      ∀ h : H, g ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = f h := by
  classical
  obtain ⟨r, hr⟩ := exists_root_compat H f q
  have hwd : ∀ (h₁ h₂ : H) (n₁ n₂ : ℤ),
      h₁.1 + n₁ • q = h₂.1 + n₂ • q → f h₁ + n₁ • r = f h₂ + n₂ • r := by
    intro h₁ h₂ n₁ n₂ heq
    have hdiff : (n₁ - n₂) • q = h₂.1 - h₁.1 := by
      rw [sub_zsmul]
      apply eq_sub_of_add_eq
      calc n₁ • q + -(n₂ • q) + h₁.1 = (h₁.1 + n₁ • q) - n₂ • q := by abel
        _ = (h₂.1 + n₂ • q) - n₂ • q := by rw [heq]
        _ = h₂.1 := by abel
    have hmem : (n₁ - n₂) • q ∈ H := by
      rw [hdiff]
      exact H.sub_mem h₂.2 h₁.2
    have hsub : (⟨(n₁ - n₂) • q, hmem⟩ : H) = h₂ - h₁ := by
      apply Subtype.ext
      exact hdiff
    have hf := hr (n₁ - n₂) hmem
    rw [hsub, map_sub, sub_zsmul] at hf
    have h1 : f h₁ + n₁ • r - (f h₂ + n₂ • r) = 0 := by
      calc f h₁ + n₁ • r - (f h₂ + n₂ • r)
          = (n₁ • r + -(n₂ • r)) - (f h₂ - f h₁) := by abel
        _ = 0 := by rw [← hf, sub_self]
    exact sub_eq_zero.mp h1
  let gfun : (H ⊔ AddSubgroup.closure ({q} : Set Q) : AddSubgroup Q) → Additive ℂˣ :=
    fun x =>
      let h := (mem_sup_closure_singleton H q x.2).choose
      let n := (mem_sup_closure_singleton H q x.2).choose_spec.choose
      f h + n • r
  have hgfun_eq : ∀ (x : (H ⊔ AddSubgroup.closure ({q} : Set Q) : AddSubgroup Q))
      (h : H) (n : ℤ), h.1 + n • q = x.1 → gfun x = f h + n • r := by
    intro x h n heq
    dsimp only [gfun]
    apply hwd
    exact (mem_sup_closure_singleton H q x.2).choose_spec.choose_spec.trans heq.symm
  refine ⟨{
    toFun := gfun
    map_zero' := by
      have h0 := hgfun_eq 0 0 0 (by simp)
      simpa using h0
    map_add' := by
      intro x y
      obtain ⟨hx, nx, hxe⟩ := mem_sup_closure_singleton H q x.2
      obtain ⟨hy, ny, hye⟩ := mem_sup_closure_singleton H q y.2
      have hxy : (hx + hy).1 + (nx + ny) • q = (x + y).1 := by
        change hx.1 + hy.1 + (nx + ny) • q = x.1 + y.1
        rw [add_zsmul, ← hxe, ← hye]
        abel
      rw [hgfun_eq (x + y) (hx + hy) (nx + ny) hxy, hgfun_eq x hx nx hxe, hgfun_eq y hy ny hye,
        map_add, add_zsmul]
      abel
  }, ?_⟩
  intro h
  have hh := hgfun_eq ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ h 0 (by simp)
  simpa using hh

private lemma extend_finset {Q : Type*} [AddCommGroup Q]
    (H : AddSubgroup Q) (f : H →+ Additive ℂˣ) (s : Finset Q) :
    ∃ g : (H ⊔ AddSubgroup.closure (s : Set Q) : AddSubgroup Q) →+ Additive ℂˣ,
      ∀ h : H, g ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = f h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hle : H ⊔ AddSubgroup.closure ((∅ : Finset Q) : Set Q) ≤ H := by
      simp
    refine ⟨f.comp (AddSubgroup.inclusion hle), ?_⟩
    intro h
    rfl
  | @insert q t hqt ih =>
    obtain ⟨g₁, hg₁⟩ := ih
    obtain ⟨g₂, hg₂⟩ := extend_one (H ⊔ AddSubgroup.closure (t : Set Q)) g₁ q
    have hle : H ⊔ AddSubgroup.closure ((insert q t : Finset Q) : Set Q) ≤
        (H ⊔ AddSubgroup.closure (t : Set Q)) ⊔ AddSubgroup.closure ({q} : Set Q) := by
      rw [Finset.coe_insert, Set.insert_eq, AddSubgroup.closure_union, sup_comm (AddSubgroup.closure {q}),
        sup_assoc]
    refine ⟨g₂.comp (AddSubgroup.inclusion hle), ?_⟩
    intro h
    change g₂ ⟨h.1, hle (AddSubgroup.mem_sup_left h.2)⟩ = f h
    have h1 := hg₂ ⟨h.1, AddSubgroup.mem_sup_left h.2⟩
    rw [h1, hg₁]

end OMA_mo_177678_proof

open OMA_mo_177678_proof

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  classical
  intro G _ _ K b hb
  dsimp only
  let j := (QuotientAddGroup.mk' (relations G)).comp
    (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G)))
  constructor
  · intro hker
    let Q := FreeAbelianGroup (G × G) ⧸ relations G
    have hwd : ∀ w₁ w₂ : FreeAbelianGroup (K × K), j w₁ = j w₂ →
        FreeAbelianGroup.lift b w₁ = FreeAbelianGroup.lift b w₂ := by
      intro w₁ w₂ heq
      have hsub : w₁ - w₂ ∈ j.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, heq, sub_self]
      have hsub2 : w₁ - w₂ ∈ (FreeAbelianGroup.lift b).ker := hker hsub
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hsub2
      exact hsub2
    let f₀ : j.range →+ Additive ℂˣ := {
      toFun := fun y => FreeAbelianGroup.lift b y.2.choose
      map_zero' := by
        have h0 : j (0 : j.range).2.choose = j 0 := by
          rw [(0 : j.range).2.choose_spec, map_zero]
          rfl
        rw [hwd _ 0 h0, map_zero]
      map_add' := fun x y => by
        have hadd : j (x + y).2.choose = j (x.2.choose + y.2.choose) := by
          rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]
          rfl
        rw [hwd _ _ hadd, map_add]
    }
    have hf₀_apply : ∀ w : FreeAbelianGroup (K × K),
        f₀ ⟨j w, w, rfl⟩ = FreeAbelianGroup.lift b w := by
      intro w
      dsimp only [f₀]
      exact hwd _ w (⟨j w, w, rfl⟩ : j.range).2.choose_spec
    let _ : Fintype G := Fintype.ofFinite G
    let s : Finset Q := Finset.univ.image
      (fun p : G × G => QuotientAddGroup.mk' (relations G) (of p))
    obtain ⟨g, hg⟩ := extend_finset j.range f₀ s
    have htop : ∀ x : Q, x ∈ j.range ⊔ AddSubgroup.closure (s : Set Q) := by
      intro x
      apply AddSubgroup.mem_sup_right
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (relations G) x
      induction w using FreeAbelianGroup.induction_on with
      | zero =>
        rw [map_zero]
        exact AddSubgroup.zero_mem _
      | of p =>
        apply AddSubgroup.subset_closure
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
      | neg p hp =>
        rw [map_neg]
        exact AddSubgroup.neg_mem _ hp
      | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add]
        exact AddSubgroup.add_mem _ hw₁ hw₂
    let f : Q →+ Additive ℂˣ := {
      toFun := fun x => g ⟨x, htop x⟩
      map_zero' := by
        have h0 : (⟨(0 : Q), htop 0⟩ :
            (j.range ⊔ AddSubgroup.closure (s : Set Q) : AddSubgroup Q)) = 0 := rfl
        rw [h0, map_zero]
      map_add' := fun x y => by
        have hadd : (⟨x + y, htop (x + y)⟩ :
            (j.range ⊔ AddSubgroup.closure (s : Set Q) : AddSubgroup Q)) =
            ⟨x, htop x⟩ + ⟨y, htop y⟩ := rfl
        rw [hadd, map_add]
    }
    let a : G × G → Additive ℂˣ := fun p => f (QuotientAddGroup.mk' (relations G) (of p))
    refine ⟨a, ?_, fun _ => 0, ?_⟩
    · intro x y z
      have hrel : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have hq : QuotientAddGroup.mk' (relations G)
          (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hrel
      have hf0 := congrArg f hq
      simp only [map_sub, map_add, map_zero, sub_eq_zero] at hf0
      exact hf0
    · intro x y
      have hjof : j (of (x, y)) = QuotientAddGroup.mk' (relations G) (of ((x : G), (y : G))) := by
        simp only [j, AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply]
      have hax : a ((x : G), (y : G)) = b (x, y) := by
        dsimp only [a]
        rw [← hjof]
        change g ⟨j (of (x, y)), htop (j (of (x, y)))⟩ = b (x, y)
        have h1 := hg ⟨j (of (x, y)), of (x, y), rfl⟩
        rw [h1, hf₀_apply]
        simp
      rw [hax]
      simp
  · rintro ⟨a, ha, c, hc⟩
    let c' : G → Additive ℂˣ := fun g => if h : g ∈ K then c ⟨g, h⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))
    have ha' : Cocycle a' := by
      intro x y z
      have h1 := ha x y z
      dsimp only [a']
      have h2 : (c' x + c' y - c' (x * y)) + (c' (x * y) + c' z - c' (x * y * z)) =
          (c' x + c' (y * z) - c' (x * (y * z))) + (c' y + c' z - c' (y * z)) := by
        rw [mul_assoc]
        abel
      calc a (x, y) - (c' x + c' y - c' (x * y)) +
            (a (x * y, z) - (c' (x * y) + c' z - c' (x * y * z)))
          = (a (x, y) + a (x * y, z)) -
            ((c' x + c' y - c' (x * y)) + (c' (x * y) + c' z - c' (x * y * z))) := by abel
        _ = (a (x, y * z) + a (y, z)) -
            ((c' x + c' (y * z) - c' (x * (y * z))) + (c' y + c' z - c' (y * z))) := by
            rw [h1, h2]
        _ = a (x, y * z) - (c' x + c' (y * z) - c' (x * (y * z))) +
            (a (y, z) - (c' y + c' z - c' (y * z))) := by abel
    have hrestrict : ∀ x y : K, a' ((x : G), (y : G)) = b (x, y) := by
      intro x y
      dsimp only [a', c']
      rw [dif_pos x.2, dif_pos y.2, dif_pos (K.mul_mem x.2 y.2)]
      have hxy : (⟨(x : G) * (y : G), K.mul_mem x.2 y.2⟩ : K) = x * y := rfl
      rw [hxy]
      have hsub := hc x y
      calc a ((x : G), (y : G)) - (c x + c y - c (x * y))
          = a ((x : G), (y : G)) - (a ((x : G), (y : G)) - b (x, y)) := by rw [hsub]
        _ = b (x, y) := by abel
    let φ : FreeAbelianGroup (G × G) →+ Additive ℂˣ := FreeAbelianGroup.lift a'
    have hrel_le : relations G ≤ φ.ker := by
      rw [relations, AddSubgroup.closure_le]
      rintro r ⟨x, y, z, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      simpa [φ, sub_eq_zero] using ha' x y z
    let ψ : FreeAbelianGroup (G × G) ⧸ relations G →+ Additive ℂˣ :=
      QuotientAddGroup.lift (relations G) φ hrel_le
    have hcomp : ∀ w : FreeAbelianGroup (K × K), ψ (j w) = FreeAbelianGroup.lift b w := by
      intro w
      induction w using FreeAbelianGroup.induction_on with
      | zero => simp
      | of p =>
        rcases p with ⟨x, y⟩
        have h1 : j (of (x, y)) = QuotientAddGroup.mk' (relations G) (of ((x : G), (y : G))) := by
          simp only [j, AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply]
        rw [h1]
        change φ (of ((x : G), (y : G))) = FreeAbelianGroup.lift b (of (x, y))
        simpa [φ] using hrestrict x y
      | neg p hp =>
        simp only [map_neg, hp]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [map_add, hw₁, hw₂]
    intro w hw
    rw [AddMonoidHom.mem_ker] at hw ⊢
    rw [← hcomp w, hw, map_zero]
