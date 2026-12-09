import OMAReductions.R_oeis_a229610_R1
namespace A229610Lower
open OMA.S_oeis_a229610

private def blocked : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d::ds => decide (1 < d ∧ d < n ∧ n % d = 0) && blocked (n+1) ds

private theorem blocked_spec {n : ℕ} {ds : List ℕ} (h : blocked n ds = true)
    {t : ℕ} (h₁ : n ≤ t) (h₂ : t < n + ds.length) : ¬ t.Prime := by
  induction ds generalizing n with
  | nil => simp at h₂; omega
  | cons d ds ih =>
    simp only [blocked, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : t = n
    · subst t
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.1.2.2) h.1.1 h.1.2.1
    · exact ih h.2 (by omega) (by simp at h₂; omega)

private theorem lowerStep {p lo : ℕ} {ds : List ℕ} (h : lo ≤ p)
    (hb : blocked (3*lo+1) ds = true) : 3*lo+1+ds.length ≤ step p := by
  obtain ⟨hp, hgt⟩ := OMA.R_oeis_a229610_R1.step_mem p
  by_contra hneg
  exact blocked_spec hb (by omega) (by omega) hp

private theorem stepEq {p q : ℕ} {ds : List ℕ} (hp : q.Prime)
    (hg : 3*p < q) (hl : 3*p+1+ds.length = q) (hb : blocked (3*p+1) ds = true) :
    step p = q := by
  have h := lowerStep (p := p) (le_refl p) hb
  rw [hl] at h
  exact le_antisymm (OMA.R_oeis_a229610_R1.step_upper hp hg) h

private theorem step2 : step 2 = 7 := stepEq (ds := []) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem step7 : step 7 = 23 := stepEq (ds := [2]) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem step3 : step 3 = 11 := stepEq (ds := [2]) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem step11 : step 11 = 37 := stepEq (ds := [2,5,2]) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem step5 : step 5 = 17 := stepEq (ds := [2]) (by decide +kernel) (by decide) (by decide) (by decide)

private theorem monoIter (s : ℕ) : Monotone (fun k : ℕ => step^[k] s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  have := (OMA.R_oeis_a229610_R1.step_mem (step^[k] s)).2
  omega

private theorem absent1 {s a p : ℕ} (hs : step s = a) (hn : p ≠ s) (h : p < a) :
    ∀ k : ℕ, p ≠ step^[k] s := by
  intro k he
  cases k with
  | zero => exact hn he
  | succ k =>
    have hb := monoIter s (show 1 ≤ k+1 by omega)
    change step s ≤ step^[k+1] s at hb
    omega

private theorem absent2 {s a b p : ℕ} (hs : step s = a) (ha : step a = b)
    (h₀ : p ≠ s) (h₁ : p ≠ a) (h₂ : p < b) : ∀ k : ℕ, p ≠ step^[k] s := by
  intro k he
  by_cases hk : k < 2
  · interval_cases k
    · exact h₀ he
    · exact h₁ (he.trans hs)
  · have hb := monoIter s (show 2 ≤ k by omega)
    change step (step s) ≤ step^[k] s at hb
    rw [hs, ha] at hb
    omega

private theorem least {ss : List ℕ} {a : ℕ} (ha : a.Prime)
    (hnew : ∀ s ∈ ss, ∀ k : ℕ, a ≠ step^[k] s)
    (hold : ∀ p : ℕ, p.Prime → p < a → ∃ s ∈ ss, ∃ k : ℕ, p = step^[k] s) :
    sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s} = a := by
  let S := {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s}
  have hm : a ∈ S := ⟨ha,hnew⟩
  change sInf S = a
  apply le_antisymm (csInf_le' hm)
  have hlo : sInf S ∈ S := Nat.sInf_mem ⟨a,hm⟩
  by_contra hh
  obtain ⟨s,hs,k,hk⟩ := hold _ hlo.1 (by omega)
  exact hlo.2 s hs k hk

private theorem starts1 : starts 1 = [2] := by
  change [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ([] : List ℕ), ∀ k : ℕ, p ≠ step^[k] s}] = [2]
  rw [least (a := 2) (by decide) (by simp) (fun p hp h => by have := hp.two_le; omega)]

private theorem starts2 : starts 2 = [2,3] := by
  rw [starts, starts1]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ([2] : List ℕ), ∀ k : ℕ, p ≠ step^[k] s} = 3 := by
    apply least (by decide)
    · simpa using absent1 step2 (p := 3) (by decide) (by decide)
    · intro p hp h
      have := hp.two_le
      have hp2 : p = 2 := by omega
      subst p
      exact ⟨2,by simp,0,rfl⟩
  rw [h]; rfl

private theorem starts3 : starts 3 = [2,3,5] := by
  rw [starts, starts2]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ([2,3] : List ℕ), ∀ k : ℕ, p ≠ step^[k] s} = 5 := by
    apply least (by decide)
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact absent1 step2 (by decide) (by decide)
      · exact absent1 step3 (by decide) (by decide)
    · intro p hp h
      have := hp.two_le
      interval_cases p
      · exact ⟨2,by simp,0,rfl⟩
      · exact ⟨3,by simp,0,rfl⟩
      · exact ((by decide : ¬ Nat.Prime 4) hp).elim
  rw [h]; rfl

private theorem starts4 : starts 4 = [2,3,5,13] := by
  rw [starts, starts3]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ([2,3,5] : List ℕ), ∀ k : ℕ, p ≠ step^[k] s} = 13 := by
    apply least (by decide)
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact absent2 step2 step7 (by decide) (by decide) (by decide)
      · exact absent2 step3 step11 (by decide) (by decide) (by decide)
      · exact absent1 step5 (by decide) (by decide)
    · intro p hp h
      have h₂ := hp.two_le
      have he : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
        have checked : ∀ t : Fin 13, t.val.Prime →
            t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 ∨ t.val = 11 := by decide +kernel
        exact checked ⟨p,h⟩ hp
      rcases he with rfl|rfl|rfl|rfl|rfl
      · exact ⟨2,by simp,0,rfl⟩
      · exact ⟨3,by simp,0,rfl⟩
      · exact ⟨5,by simp,0,rfl⟩
      · exact ⟨2,by simp,1,step2.symm⟩
      · exact ⟨3,by simp,1,step3.symm⟩
  rw [h]; rfl

private theorem start0 : T 0 0 = 2 := by simp [T,start,starts1]
private theorem start1 : T 1 0 = 3 := by simp [T,start,starts2]
private theorem start2 : T 2 0 = 5 := by simp [T,start,starts3]
private theorem start3 : T 3 0 = 13 := by simp [T,start,starts4]

end A229610Lower
namespace Nat
def powModDec02 (b e m : Nat) : Nat :=
  if e = 0 then 1 % m
  else
    let r := powModDec02 (b * b % m) (e / 2) m
    if e % 2 = 1 then r * b % m else r
termination_by e
decreasing_by omega

theorem powModDec02_def (b e m : Nat) : powModDec02 b e m = b ^ e % m := by
  fun_induction powModDec02 b e m with
  | case1 b => rw [Nat.pow_zero]
  | case2 b e hne r hodd ih =>
    subst r
    have hod : 2 * (e / 2) + 1 = e := by omega
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mod_mul_mod,
      ← Nat.pow_succ, Nat.succ_eq_add_one, hod]
  | case3 b e hne r heven ih =>
    subst r
    have hev : 2 * (e / 2) = e := by omega
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, hev]

end Nat


namespace A229610Upper
open OMA.S_oeis_a229610

private def prodPowers : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::fs => p^e * prodPowers fs

private theorem factorMem {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hp : List.Forall (fun t => t.1.Prime) fs) (hd : q ∣ prodPowers fs) :
    ∃ t ∈ fs, t.1 = q := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons t ts ih =>
    rcases t with ⟨p,e⟩
    rw [prodPowers] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hpp := (List.forall_cons _ _ _).mp hp
      exact ⟨(p,e),List.mem_cons_self,((Nat.prime_dvd_prime_iff_eq hq hpp.1).mp
        (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨z,hz,he⟩ := ih ((List.forall_cons _ _ _).mp hp).2 h
      exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

private theorem primeNil : List.Forall (fun t : ℕ × ℕ => t.1.Prime) [] :=
  List.forall_iff_forall_mem.mpr (by simp)

private theorem primeCons {t : ℕ × ℕ} {ts : List (ℕ × ℕ)} (h : t.1.Prime)
    (hs : List.Forall (fun t => t.1.Prime) ts) : List.Forall (fun t => t.1.Prime) (t::ts) :=
  (List.forall_cons _ _ _).mpr ⟨h,hs⟩

private def lucasOK (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (prodPowers fs = n-1 ∧ Nat.powModDec02 a (n-1) n = 1) &&
    fs.all (fun t => decide (Nat.powModDec02 a ((n-1)/t.1) n ≠ 1))

private theorem certify {n a : ℕ} {fs : List (ℕ × ℕ)} (hn : 1 < n)
    (hp : List.Forall (fun t => t.1.Prime) fs) (h : lucasOK n a fs = true) : n.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 < n) := ⟨hn⟩
  have myval (e : ℕ) : ((a : ZMod n) ^ e).val = Nat.powModDec02 a e n := by
    rw [Nat.powModDec02_def, ← Nat.cast_pow, ZMod.val_natCast]
  refine lucas_primality n (a : ZMod n) (ZMod.val_injective n ?_) ?_
  · rw [myval, ZMod.val_one]
    exact h.1.2
  · intro q hq hq' he
    obtain ⟨t,ht,heq⟩ := factorMem hq hp (h.1.1 ▸ hq')
    have hb := h.2 t ht
    simp only [heq] at hb
    apply hb
    rw [← myval, he, ZMod.val_one]

private theorem upper_step {j k x q : ℕ} (h : T j k ≤ x)
    (hp : q.Prime) (hq : 3*x < q) : T j (k+1) ≤ q := by
  rw [OMA.R_oeis_a229610_R1.succ_eq]
  exact OMA.R_oeis_a229610_R1.step_upper hp (by omega)

private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p53 : Nat.Prime 53 := by decide +kernel
private theorem p59 : Nat.Prime 59 := by decide +kernel
private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p67 : Nat.Prime 67 := by decide +kernel
private theorem p71 : Nat.Prime 71 := by decide +kernel
private theorem p73 : Nat.Prime 73 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p89 : Nat.Prime 89 := by decide +kernel
private theorem p97 : Nat.Prime 97 := by decide +kernel
private theorem p101 : Nat.Prime 101 := by decide +kernel
private theorem p103 : Nat.Prime 103 := by decide +kernel
private theorem p107 : Nat.Prime 107 := by decide +kernel
private theorem p109 : Nat.Prime 109 := by decide +kernel
private theorem p113 : Nat.Prime 113 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p131 : Nat.Prime 131 :=
  certify (a := 2) (fs := [(2,1), (5,1), (13,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certify (a := 3) (fs := [(2,3), (17,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (17,1)) p17 primeNil)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certify (a := 2) (fs := [(2,1), (3,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certify (a := 2) (fs := [(2,2), (37,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (37,1)) p37 primeNil)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certify (a := 6) (fs := [(2,1), (3,1), (5,2)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 primeNil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certify (a := 5) (fs := [(2,2), (3,1), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certify (a := 2) (fs := [(2,1), (3,4)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,4)) p3 primeNil)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certify (a := 5) (fs := [(2,1), (83,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (83,1)) p83 primeNil)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certify (a := 2) (fs := [(2,2), (43,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (43,1)) p43 primeNil)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certify (a := 2) (fs := [(2,1), (89,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (89,1)) p89 primeNil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certify (a := 2) (fs := [(2,2), (3,2), (5,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certify (a := 19) (fs := [(2,1), (5,1), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certify (a := 5) (fs := [(2,6), (3,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,1)) p3 primeNil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certify (a := 2) (fs := [(2,2), (7,2)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,2)) p7 primeNil)) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certify (a := 3) (fs := [(2,1), (3,2), (11,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 primeNil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (7,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certify (a := 3) (fs := [(2,1), (3,1), (37,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (37,1)) p37 primeNil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certify (a := 2) (fs := [(2,1), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (113,1)) p113 primeNil)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certify (a := 6) (fs := [(2,2), (3,1), (19,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certify (a := 3) (fs := [(2,3), (29,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (29,1)) p29 primeNil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certify (a := 7) (fs := [(2,1), (7,1), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certify (a := 7) (fs := [(2,4), (3,1), (5,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certify (a := 6) (fs := [(2,1), (5,3)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,3)) p5 primeNil)) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certify (a := 3) (fs := [(2,8)]) (by decide) (primeCons (t := (2,8)) p2 primeNil) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certify (a := 5) (fs := [(2,1), (131,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (131,1)) p131 primeNil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certify (a := 2) (fs := [(2,2), (67,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (67,1)) p67 primeNil)) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certify (a := 6) (fs := [(2,1), (3,3), (5,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certify (a := 5) (fs := [(2,2), (3,1), (23,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certify (a := 3) (fs := [(2,3), (5,1), (7,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certify (a := 3) (fs := [(2,1), (3,1), (47,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certify (a := 2) (fs := [(2,2), (73,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (73,1)) p73 primeNil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certify (a := 5) (fs := [(2,1), (3,2), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certify (a := 17) (fs := [(2,1), (5,1), (31,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (31,1)) p31 primeNil))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certify (a := 2) (fs := [(2,2), (79,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (79,1)) p79 primeNil)) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (11,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certify (a := 10) (fs := [(2,4), (3,1), (7,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 primeNil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certify (a := 2) (fs := [(2,1), (173,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (173,1)) p173 primeNil)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certify (a := 2) (fs := [(2,2), (3,1), (29,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certify (a := 7) (fs := [(2,1), (179,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (179,1)) p179 primeNil)) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certify (a := 6) (fs := [(2,1), (3,1), (61,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (61,1)) p61 primeNil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certify (a := 2) (fs := [(2,2), (3,1), (31,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 primeNil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certify (a := 2) (fs := [(2,1), (3,3), (7,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7,1)) p7 primeNil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certify (a := 5) (fs := [(2,1), (191,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (191,1)) p191 primeNil)) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certify (a := 5) (fs := [(2,2), (3,2), (11,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 primeNil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certify (a := 3) (fs := [(2,4), (5,2)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,2)) p5 primeNil)) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certify (a := 21) (fs := [(2,3), (3,1), (17,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certify (a := 2) (fs := [(2,1), (11,1), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (7,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certify (a := 7) (fs := [(2,1), (5,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certify (a := 5) (fs := [(2,4), (3,3)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,3)) p3 primeNil)) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certify (a := 15) (fs := [(2,1), (3,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (73,1)) p73 primeNil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certify (a := 2) (fs := [(2,1), (13,1), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certify (a := 3) (fs := [(2,6), (7,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (7,1)) p7 primeNil)) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certify (a := 13) (fs := [(2,3), (3,1), (19,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (11,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certify (a := 2) (fs := [(2,1), (233,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (233,1)) p233 primeNil)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certify (a := 13) (fs := [(2,1), (239,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (239,1)) p239 primeNil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certify (a := 3) (fs := [(2,1), (3,5)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 primeNil)) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certify (a := 2) (fs := [(2,1), (5,1), (7,2)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,2)) p7 primeNil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certify (a := 7) (fs := [(2,1), (3,1), (83,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 primeNil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certify (a := 5) (fs := [(2,1), (251,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (251,1)) p251 primeNil)) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certify (a := 2) (fs := [(2,2), (127,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (127,1)) p127 primeNil)) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certify (a := 3) (fs := [(2,3), (5,1), (13,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certify (a := 2) (fs := [(2,2), (3,3), (5,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certify (a := 2) (fs := [(2,1), (3,1), (7,1), (13,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certify (a := 2) (fs := [(2,2), (139,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (139,1)) p139 primeNil)) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certify (a := 3) (fs := [(2,3), (71,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (71,1)) p71 primeNil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certify (a := 5) (fs := [(2,6), (3,2)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,2)) p3 primeNil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certify (a := 2) (fs := [(2,1), (293,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (293,1)) p293 primeNil)) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certify (a := 3) (fs := [(2,4), (37,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (37,1)) p37 primeNil)) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certify (a := 7) (fs := [(2,1), (13,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certify (a := 3) (fs := [(2,1), (3,1), (101,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (101,1)) p101 primeNil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certify (a := 2) (fs := [(2,2), (3,2), (17,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certify (a := 3) (fs := [(2,3), (7,1), (11,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 primeNil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certify (a := 2) (fs := [(2,1), (3,1), (103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (103,1)) p103 primeNil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certify (a := 3) (fs := [(2,1), (3,2), (5,1), (7,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certify (a := 3) (fs := [(2,7), (5,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (5,1)) p5 primeNil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certify (a := 11) (fs := [(2,1), (3,1), (107,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (107,1)) p107 primeNil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certify (a := 5) (fs := [(2,1), (17,1), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certify (a := 2) (fs := [(2,2), (163,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (163,1)) p163 primeNil)) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certify (a := 2) (fs := [(2,1), (7,1), (47,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (11,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certify (a := 5) (fs := [(2,5), (3,1), (7,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 primeNil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certify (a := 5) (fs := [(2,1), (11,1), (31,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (31,1)) p31 primeNil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certify (a := 11) (fs := [(2,1), (359,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (359,1)) p359 primeNil)) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certify (a := 5) (fs := [(2,1), (7,1), (53,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (53,1)) p53 primeNil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certify (a := 2) (fs := [(2,2), (3,3), (7,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7,1)) p7 primeNil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certify (a := 6) (fs := [(2,3), (5,1), (19,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certify (a := 2) (fs := [(2,2), (193,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (193,1)) p193 primeNil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certify (a := 3) (fs := [(2,3), (101,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (101,1)) p101 primeNil)) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certify (a := 3) (fs := [(2,1), (3,4), (5,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certify (a := 2) (fs := [(2,2), (5,1), (41,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (41,1)) p41 primeNil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certify (a := 3) (fs := [(2,1), (3,1), (137,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (137,1)) p137 primeNil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certify (a := 2) (fs := [(2,1), (7,1), (59,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (59,1)) p59 primeNil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certify (a := 11) (fs := [(2,1), (419,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (419,1)) p419 primeNil)) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certify (a := 2) (fs := [(2,2), (3,1), (71,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (71,1)) p71 primeNil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certify (a := 3) (fs := [(2,3), (107,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (107,1)) p107 primeNil)) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certify (a := 2) (fs := [(2,1), (3,1), (11,1), (13,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certify (a := 3) (fs := [(2,4), (5,1), (11,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 primeNil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certify (a := 5) (fs := [(2,1), (443,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (443,1)) p443 primeNil)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certify (a := 7) (fs := [(2,1), (3,3), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certify (a := 3) (fs := [(2,5), (29,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (29,1)) p29 primeNil)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certify (a := 5) (fs := [(2,3), (3,2), (13,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certify (a := 2) (fs := [(2,1), (11,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certify (a := 3) (fs := [(2,3), (7,1), (17,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certify (a := 5) (fs := [(2,1), (3,1), (7,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certify (a := 6) (fs := [(2,1), (5,1), (97,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (97,1)) p97 primeNil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certify (a := 5) (fs := [(2,1), (491,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (491,1)) p491 primeNil)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certify (a := 6) (fs := [(2,1), (3,2), (5,1), (11,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certify (a := 7) (fs := [(2,2), (3,1), (83,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 primeNil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certify (a := 3) (fs := [(2,2), (11,1), (23,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certify (a := 2) (fs := [(2,1), (509,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (509,1)) p509 primeNil)) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certify (a := 10) (fs := [(2,2), (3,1), (5,1), (17,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certify (a := 14) (fs := [(2,1), (5,1), (103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (103,1)) p103 primeNil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certify (a := 5) (fs := [(2,3), (3,1), (43,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certify (a := 3) (fs := [(2,1), (3,1), (173,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (173,1)) p173 primeNil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certify (a := 3) (fs := [(2,3), (131,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (131,1)) p131 primeNil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certify (a := 7) (fs := [(2,1), (3,1), (5,2), (7,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certify (a := 2) (fs := [(2,2), (5,1), (53,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (53,1)) p53 primeNil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certify (a := 6) (fs := [(2,2), (3,1), (89,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (89,1)) p89 primeNil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certify (a := 3) (fs := [(2,1), (3,1), (181,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (181,1)) p181 primeNil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certify (a := 5) (fs := [(2,2), (3,1), (7,1), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certify (a := 5) (fs := [(2,1), (19,1), (29,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certify (a := 2) (fs := [(2,2), (277,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (277,1)) p277 primeNil)) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certify (a := 2) (fs := [(2,2), (3,2), (31,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (31,1)) p31 primeNil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certify (a := 11) (fs := [(2,3), (3,1), (47,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certify (a := 17) (fs := [(2,1), (5,2), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certify (a := 2) (fs := [(2,1), (593,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (593,1)) p593 primeNil)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certify (a := 11) (fs := [(2,4), (3,1), (5,2)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 primeNil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certify (a := 2) (fs := [(2,2), (3,1), (101,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (101,1)) p101 primeNil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certify (a := 5) (fs := [(2,1), (13,1), (47,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certify (a := 2) (fs := [(2,2), (307,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (307,1)) p307 primeNil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (41,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (41,1)) p41 primeNil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certify (a := 7) (fs := [(2,5), (3,1), (13,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certify (a := 2) (fs := [(2,2), (11,1), (29,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certify (a := 3) (fs := [(2,1), (3,2), (71,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (71,1)) p71 primeNil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certify (a := 2) (fs := [(2,1), (641,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (641,1)) p641 primeNil)) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certify (a := 6) (fs := [(2,3), (7,1), (23,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 primeNil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (43,1)) p43 primeNil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certify (a := 10) (fs := [(2,4), (3,4)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,4)) p3 primeNil)) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certify (a := 2) (fs := [(2,2), (5,2), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certify (a := 2) (fs := [(2,1), (653,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (653,1)) p653 primeNil)) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certify (a := 13) (fs := [(2,1), (659,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (659,1)) p659 primeNil)) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certify (a := 13) (fs := [(2,3), (3,1), (5,1), (11,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certify (a := 3) (fs := [(2,4), (5,1), (17,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certify (a := 5) (fs := [(2,1), (683,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (683,1)) p683 primeNil)) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (23,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certify (a := 13) (fs := [(2,1), (3,1), (233,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (233,1)) p233 primeNil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certify (a := 6) (fs := [(2,2), (3,1), (7,1), (17,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certify (a := 3) (fs := [(2,3), (179,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (179,1)) p179 primeNil)) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certify (a := 2) (fs := [(2,1), (5,2), (29,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certify (a := 2) (fs := [(2,2), (3,1), (11,2)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,2)) p11 primeNil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certify (a := 3) (fs := [(2,3), (5,1), (37,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (37,1)) p37 primeNil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certify (a := 11) (fs := [(2,1), (5,1), (151,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (151,1)) p151 primeNil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certify (a := 2) (fs := [(2,1), (761,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (761,1)) p761 primeNil)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certify (a := 5) (fs := [(2,1), (3,1), (257,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (257,1)) p257 primeNil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certify (a := 2) (fs := [(2,2), (3,2), (43,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certify (a := 5) (fs := [(2,1), (7,1), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certify (a := 3) (fs := [(2,6), (5,2)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (5,2)) p5 primeNil)) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certify (a := 3) (fs := [(2,1), (3,1), (271,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (271,1)) p271 primeNil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certify (a := 2) (fs := [(2,2), (409,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (409,1)) p409 primeNil)) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certify (a := 2) (fs := [(2,2), (3,1), (139,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (139,1)) p139 primeNil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (61,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (61,1)) p61 primeNil)))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certify (a := 5) (fs := [(2,1), (13,1), (71,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (71,1)) p71 primeNil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certify (a := 2) (fs := [(2,1), (3,1), (311,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (311,1)) p311 primeNil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certify (a := 3) (fs := [(2,5), (59,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (59,1)) p59 primeNil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certify (a := 2) (fs := [(2,2), (487,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (487,1)) p487 primeNil)) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certify (a := 2) (fs := [(2,2), (17,1), (29,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certify (a := 2) (fs := [(2,1), (23,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (23,1)) p23 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certify (a := 5) (fs := [(2,3), (3,1), (83,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 primeNil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certify (a := 5) (fs := [(2,1), (7,1), (11,1), (13,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certify (a := 2) (fs := [(2,1), (1013,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1013,1)) p1013 primeNil)) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certify (a := 5) (fs := [(2,1), (1031,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1031,1)) p1031 primeNil)) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certify (a := 5) (fs := [(2,1), (7,1), (149,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (149,1)) p149 primeNil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certify (a := 3) (fs := [(2,4), (7,1), (19,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (19,1)) p19 primeNil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certify (a := 5) (fs := [(2,1), (3,1), (367,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (367,1)) p367 primeNil))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certify (a := 2) (fs := [(2,2), (13,1), (43,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certify (a := 3) (fs := [(2,5), (71,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (71,1)) p71 primeNil)) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certify (a := 2) (fs := [(2,2), (11,1), (53,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (53,1)) p53 primeNil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certify (a := 7) (fs := [(2,2), (3,2), (5,1), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certify (a := 3) (fs := [(2,1), (3,1), (17,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certify (a := 5) (fs := [(2,1), (3,1), (397,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (397,1)) p397 primeNil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certify (a := 11) (fs := [(2,1), (11,1), (109,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (109,1)) p109 primeNil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certify (a := 5) (fs := [(2,1), (7,1), (173,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (173,1)) p173 primeNil))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certify (a := 2) (fs := [(2,2), (3,1), (7,1), (29,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 primeNil)))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certify (a := 5) (fs := [(2,1), (1223,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1223,1)) p1223 primeNil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certify (a := 2) (fs := [(2,1), (1229,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1229,1)) p1229 primeNil)) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certify (a := 2) (fs := [(2,1), (3,3), (47,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certify (a := 2) (fs := [(2,2), (7,2), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,2)) p7 (primeCons (t := (13,1)) p13 primeNil))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certify (a := 2) (fs := [(2,2), (3,2), (71,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (71,1)) p71 primeNil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certify (a := 2) (fs := [(2,1), (1289,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1289,1)) p1289 primeNil)) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certify (a := 2) (fs := [(2,2), (5,1), (131,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (131,1)) p131 primeNil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certify (a := 2) (fs := [(2,2), (3,1), (223,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (223,1)) p223 primeNil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certify (a := 2) (fs := [(2,2), (673,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (673,1)) p673 primeNil)) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certify (a := 2) (fs := [(2,1), (19,1), (71,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (71,1)) p71 primeNil))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certify (a := 7) (fs := [(2,1), (5,1), (271,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (271,1)) p271 primeNil))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certify (a := 5) (fs := [(2,3), (3,1), (113,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certify (a := 3) (fs := [(2,1), (3,2), (151,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (151,1)) p151 primeNil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certify (a := 6) (fs := [(2,2), (3,1), (229,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (229,1)) p229 primeNil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certify (a := 3) (fs := [(2,6), (43,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (43,1)) p43 primeNil)) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certify (a := 6) (fs := [(2,1), (3,2), (5,1), (31,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (31,1)) p31 primeNil)))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,2), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (19,1)) p19 primeNil)))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certify (a := 2) (fs := [(2,2), (5,1), (11,1), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certify (a := 5) (fs := [(2,1), (3,1), (13,1), (37,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (37,1)) p37 primeNil)))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certify (a := 5) (fs := [(2,1), (1451,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1451,1)) p1451 primeNil)) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certify (a := 2) (fs := [(2,1), (13,1), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certify (a := 5) (fs := [(2,1), (1511,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1511,1)) p1511 primeNil)) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certify (a := 2) (fs := [(2,2), (3,1), (11,1), (23,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certify (a := 7) (fs := [(2,4), (3,1), (5,1), (13,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certify (a := 3) (fs := [(2,1), (3,1), (17,1), (31,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (31,1)) p31 primeNil)))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certify (a := 2) (fs := [(2,1), (3,3), (59,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (59,1)) p59 primeNil))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certify (a := 2) (fs := [(2,1), (1601,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1601,1)) p1601 primeNil)) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certify (a := 3) (fs := [(2,3), (401,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (401,1)) p401 primeNil)) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certify (a := 6) (fs := [(2,2), (3,1), (269,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (269,1)) p269 primeNil))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certify (a := 2) (fs := [(2,1), (17,1), (97,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (97,1)) p97 primeNil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,2), (11,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certify (a := 3) (fs := [(2,8), (13,1)]) (by decide) (primeCons (t := (2,8)) p2 (primeCons (t := (13,1)) p13 primeNil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certify (a := 5) (fs := [(2,1), (3,1), (557,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (557,1)) p557 primeNil))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certify (a := 22) (fs := [(2,5), (3,1), (5,1), (7,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certify (a := 2) (fs := [(2,1), (5,1), (337,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (337,1)) p337 primeNil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certify (a := 7) (fs := [(2,7), (3,3)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,3)) p3 primeNil)) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certify (a := 2) (fs := [(2,1), (3,1), (11,1), (53,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (53,1)) p53 primeNil)))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certify (a := 5) (fs := [(2,1), (41,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certify (a := 2) (fs := [(2,1), (3,2), (197,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (197,1)) p197 primeNil))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certify (a := 2) (fs := [(2,2), (7,1), (127,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (127,1)) p127 primeNil))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (7,1), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 primeNil))))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certify (a := 5) (fs := [(2,3), (3,3), (17,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (17,1)) p17 primeNil))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certify (a := 5) (fs := [(2,4), (3,1), (7,1), (11,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 primeNil)))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certify (a := 2) (fs := [(2,2), (5,2), (37,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (37,1)) p37 primeNil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certify (a := 2) (fs := [(2,2), (3,2), (103,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (103,1)) p103 primeNil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certify (a := 3) (fs := [(2,4), (5,1), (47,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certify (a := 5) (fs := [(2,1), (7,1), (269,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (269,1)) p269 primeNil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certify (a := 2) (fs := [(2,2), (13,1), (73,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (73,1)) p73 primeNil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certify (a := 3) (fs := [(2,2), (5,1), (191,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (191,1)) p191 primeNil))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,2), (13,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (131,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (131,1)) p131 primeNil)))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certify (a := 2) (fs := [(2,1), (1973,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (1973,1)) p1973 primeNil)) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certify (a := 6) (fs := [(2,1), (3,1), (661,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (661,1)) p661 primeNil))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certify (a := 3) (fs := [(2,5), (5,3)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (5,3)) p5 primeNil)) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certify (a := 5) (fs := [(2,1), (2003,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2003,1)) p2003 primeNil)) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certify (a := 2) (fs := [(2,2), (17,1), (59,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (59,1)) p59 primeNil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certify (a := 3) (fs := [(2,3), (509,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (509,1)) p509 primeNil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certify (a := 5) (fs := [(2,1), (2063,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2063,1)) p2063 primeNil)) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certify (a := 7) (fs := [(2,1), (5,1), (7,1), (61,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (61,1)) p61 primeNil)))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certify (a := 2) (fs := [(2,2), (1087,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (1087,1)) p1087 primeNil)) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certify (a := 3) (fs := [(2,1), (3,2), (13,1), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (19,1)) p19 primeNil)))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certify (a := 7) (fs := [(2,5), (3,1), (47,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certify (a := 3) (fs := [(2,1), (3,2), (251,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (251,1)) p251 primeNil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certify (a := 3) (fs := [(2,1), (3,1), (761,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (761,1)) p761 primeNil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certify (a := 7) (fs := [(2,1), (2399,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2399,1)) p2399 primeNil)) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certify (a := 2) (fs := [(2,2), (3,1), (401,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (401,1)) p401 primeNil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certify (a := 3) (fs := [(2,4), (7,1), (43,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 primeNil))))) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certify (a := 13) (fs := [(2,1), (2459,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2459,1)) p2459 primeNil)) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certify (a := 2) (fs := [(2,2), (3,2), (137,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (137,1)) p137 primeNil))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certify (a := 2) (fs := [(2,1), (3,2), (277,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (277,1)) p277 primeNil))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certify (a := 2) (fs := [(2,1), (3,2), (281,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (281,1)) p281 primeNil))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certify (a := 3) (fs := [(2,1), (3,1), (853,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (853,1)) p853 primeNil))) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certify (a := 2) (fs := [(2,2), (1297,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (1297,1)) p1297 primeNil)) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certify (a := 17) (fs := [(2,3), (3,1), (7,1), (31,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (31,1)) p31 primeNil)))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certify (a := 3) (fs := [(2,3), (659,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (659,1)) p659 primeNil)) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certify (a := 5) (fs := [(2,1), (11,1), (241,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (241,1)) p241 primeNil))) (by decide +kernel)
private theorem p5333 : Nat.Prime 5333 :=
  certify (a := 2) (fs := [(2,2), (31,1), (43,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (43,1)) p43 primeNil))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certify (a := 11) (fs := [(2,1), (5,2), (107,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (107,1)) p107 primeNil))) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  certify (a := 3) (fs := [(2,1), (3,2), (7,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (43,1)) p43 primeNil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certify (a := 2) (fs := [(2,2), (3,1), (463,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (463,1)) p463 primeNil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certify (a := 5) (fs := [(2,1), (3,1), (937,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (937,1)) p937 primeNil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certify (a := 3) (fs := [(2,3), (7,1), (101,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (101,1)) p101 primeNil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certify (a := 2) (fs := [(2,1), (3,1), (947,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (947,1)) p947 primeNil))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certify (a := 2) (fs := [(2,2), (1429,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (1429,1)) p1429 primeNil)) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certify (a := 2) (fs := [(2,1), (23,1), (127,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (23,1)) p23 (primeCons (t := (127,1)) p127 primeNil))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certify (a := 5) (fs := [(2,1), (7,1), (419,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (419,1)) p419 primeNil))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certify (a := 2) (fs := [(2,2), (3,2), (163,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (163,1)) p163 primeNil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certify (a := 11) (fs := [(2,1), (2939,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2939,1)) p2939 primeNil)) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certify (a := 5) (fs := [(2,1), (13,1), (227,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (227,1)) p227 primeNil))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certify (a := 2) (fs := [(2,1), (41,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (73,1)) p73 primeNil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certify (a := 2) (fs := [(2,1), (3,2), (337,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (337,1)) p337 primeNil))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certify (a := 3) (fs := [(2,3), (761,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (761,1)) p761 primeNil)) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certify (a := 7) (fs := [(2,1), (7,1), (449,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (449,1)) p449 primeNil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certify (a := 10) (fs := [(2,6), (3,2), (11,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 primeNil))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,2), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (43,1)) p43 primeNil)))) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certify (a := 5) (fs := [(2,1), (17,1), (193,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (193,1)) p193 primeNil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certify (a := 13) (fs := [(2,1), (3299,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3299,1)) p3299 primeNil)) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certify (a := 3) (fs := [(2,1), (3,2), (367,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (367,1)) p367 primeNil))) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certify (a := 2) (fs := [(2,1), (3329,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3329,1)) p3329 primeNil)) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certify (a := 5) (fs := [(2,4), (3,1), (139,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (139,1)) p139 primeNil))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certify (a := 3) (fs := [(2,4), (421,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (421,1)) p421 primeNil)) (by decide +kernel)
private theorem p6997 : Nat.Prime 6997 :=
  certify (a := 5) (fs := [(2,2), (3,1), (11,1), (53,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (53,1)) p53 primeNil)))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certify (a := 2) (fs := [(2,1), (11,2), (29,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,2)) p11 (primeCons (t := (29,1)) p29 primeNil))) (by decide +kernel)
private theorem p7069 : Nat.Prime 7069 :=
  certify (a := 2) (fs := [(2,2), (3,1), (19,1), (31,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (31,1)) p31 primeNil)))) (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 :=
  certify (a := 10) (fs := [(2,3), (3,1), (13,1), (23,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certify (a := 2) (fs := [(2,2), (3,3), (67,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (67,1)) p67 primeNil))) (by decide +kernel)
private theorem p7283 : Nat.Prime 7283 :=
  certify (a := 2) (fs := [(2,1), (11,1), (331,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (331,1)) p331 primeNil))) (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 :=
  certify (a := 2) (fs := [(2,2), (3,1), (7,1), (89,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (89,1)) p89 primeNil)))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certify (a := 6) (fs := [(2,3), (5,1), (11,1), (17,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 :=
  certify (a := 2) (fs := [(2,2), (3,1), (631,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (631,1)) p631 primeNil))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (127,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (127,1)) p127 primeNil)))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certify (a := 2) (fs := [(2,1), (3821,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3821,1)) p3821 primeNil)) (by decide +kernel)
private theorem p7673 : Nat.Prime 7673 :=
  certify (a := 3) (fs := [(2,3), (7,1), (137,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (137,1)) p137 primeNil))) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  certify (a := 2) (fs := [(2,2), (3,1), (11,1), (61,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (61,1)) p61 primeNil)))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certify (a := 3) (fs := [(2,4), (11,1), (47,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certify (a := 6) (fs := [(2,2), (3,2), (233,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (233,1)) p233 primeNil))) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  certify (a := 5) (fs := [(2,1), (41,1), (103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (103,1)) p103 primeNil))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certify (a := 3) (fs := [(2,1), (3,2), (479,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (479,1)) p479 primeNil))) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  certify (a := 2) (fs := [(2,1), (5,1), (17,1), (53,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (53,1)) p53 primeNil)))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certify (a := 3) (fs := [(2,1), (3,2), (5,1), (101,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (101,1)) p101 primeNil)))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certify (a := 5) (fs := [(2,2), (3,1), (773,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (773,1)) p773 primeNil))) (by decide +kernel)
private theorem p9341 : Nat.Prime 9341 :=
  certify (a := 2) (fs := [(2,2), (5,1), (467,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (467,1)) p467 primeNil))) (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 :=
  certify (a := 2) (fs := [(2,1), (17,1), (277,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (277,1)) p277 primeNil))) (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 :=
  certify (a := 2) (fs := [(2,1), (5,1), (13,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (73,1)) p73 primeNil)))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certify (a := 3) (fs := [(2,3), (7,1), (173,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (173,1)) p173 primeNil))) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,1), (163,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (163,1)) p163 primeNil)))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certify (a := 10) (fs := [(2,2), (3,3), (7,1), (13,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certify (a := 2) (fs := [(2,1), (3,3), (11,1), (17,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p10133 : Nat.Prime 10133 :=
  certify (a := 2) (fs := [(2,2), (17,1), (149,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (149,1)) p149 primeNil))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certify (a := 7) (fs := [(2,1), (5,1), (13,1), (79,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (79,1)) p79 primeNil)))) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  certify (a := 19) (fs := [(2,1), (5,1), (1039,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1039,1)) p1039 primeNil))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certify (a := 2) (fs := [(2,2), (3,3), (97,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (97,1)) p97 primeNil))) (by decide +kernel)
private theorem p10607 : Nat.Prime 10607 :=
  certify (a := 5) (fs := [(2,1), (5303,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5303,1)) p5303 primeNil)) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (359,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (359,1)) p359 primeNil)))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certify (a := 2) (fs := [(2,2), (2713,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (2713,1)) p2713 primeNil)) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certify (a := 2) (fs := [(2,1), (5,1), (1117,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1117,1)) p1117 primeNil))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certify (a := 10) (fs := [(2,3), (3,1), (7,1), (67,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (67,1)) p67 primeNil)))) (by decide +kernel)
private theorem p11497 : Nat.Prime 11497 :=
  certify (a := 7) (fs := [(2,3), (3,1), (479,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (479,1)) p479 primeNil))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certify (a := 7) (fs := [(2,1), (3,1), (5,2), (7,1), (11,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 primeNil))))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certify (a := 3) (fs := [(2,3), (31,1), (47,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certify (a := 7) (fs := [(2,4), (3,2), (5,1), (17,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certify (a := 2) (fs := [(2,2), (3163,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3163,1)) p3163 primeNil)) (by decide +kernel)
private theorem p12703 : Nat.Prime 12703 :=
  certify (a := 3) (fs := [(2,1), (3,1), (29,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 (primeCons (t := (73,1)) p73 primeNil)))) (by decide +kernel)
private theorem p13063 : Nat.Prime 13063 :=
  certify (a := 5) (fs := [(2,1), (3,1), (7,1), (311,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (311,1)) p311 primeNil)))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certify (a := 5) (fs := [(2,1), (41,1), (163,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (163,1)) p163 primeNil))) (by decide +kernel)
private theorem p13451 : Nat.Prime 13451 :=
  certify (a := 2) (fs := [(2,1), (5,2), (269,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (269,1)) p269 primeNil))) (by decide +kernel)
private theorem p13457 : Nat.Prime 13457 :=
  certify (a := 3) (fs := [(2,4), (29,2)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (29,2)) p29 primeNil)) (by decide +kernel)
private theorem p13499 : Nat.Prime 13499 :=
  certify (a := 6) (fs := [(2,1), (17,1), (397,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (397,1)) p397 primeNil))) (by decide +kernel)
private theorem p13537 : Nat.Prime 13537 :=
  certify (a := 7) (fs := [(2,5), (3,2), (47,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (47,1)) p47 primeNil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certify (a := 2) (fs := [(2,1), (11,1), (619,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (619,1)) p619 primeNil))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certify (a := 2) (fs := [(2,1), (11,1), (631,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (631,1)) p631 primeNil))) (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 :=
  certify (a := 3) (fs := [(2,3), (7,1), (251,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (251,1)) p251 primeNil))) (by decide +kernel)
private theorem p14221 : Nat.Prime 14221 :=
  certify (a := 2) (fs := [(2,2), (3,2), (5,1), (79,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (79,1)) p79 primeNil)))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certify (a := 19) (fs := [(2,1), (3,1), (7,4)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,4)) p7 primeNil))) (by decide +kernel)
private theorem p14561 : Nat.Prime 14561 :=
  certify (a := 6) (fs := [(2,5), (5,1), (7,1), (13,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 primeNil)))) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  certify (a := 2) (fs := [(2,2), (5,1), (11,1), (67,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (67,1)) p67 primeNil)))) (by decide +kernel)
private theorem p15031 : Nat.Prime 15031 :=
  certify (a := 3) (fs := [(2,1), (3,2), (5,1), (167,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (167,1)) p167 primeNil)))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certify (a := 11) (fs := [(2,4), (3,3), (5,1), (7,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 primeNil)))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certify (a := 12) (fs := [(2,1), (3,4), (5,1), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 primeNil)))) (by decide +kernel)
private theorem p15607 : Nat.Prime 15607 :=
  certify (a := 3) (fs := [(2,1), (3,3), (17,2)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (17,2)) p17 primeNil))) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certify (a := 2) (fs := [(2,2), (17,1), (239,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (239,1)) p239 primeNil))) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certify (a := 3) (fs := [(2,1), (3,1), (2753,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2753,1)) p2753 primeNil))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certify (a := 2) (fs := [(2,2), (3,1), (1381,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1381,1)) p1381 primeNil))) (by decide +kernel)
private theorem p16619 : Nat.Prime 16619 :=
  certify (a := 2) (fs := [(2,1), (7,1), (1187,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (1187,1)) p1187 primeNil))) (by decide +kernel)
private theorem p17209 : Nat.Prime 17209 :=
  certify (a := 14) (fs := [(2,3), (3,2), (239,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (239,1)) p239 primeNil))) (by decide +kernel)
private theorem p17971 : Nat.Prime 17971 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (599,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (599,1)) p599 primeNil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certify (a := 3) (fs := [(2,1), (3,1), (3037,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3037,1)) p3037 primeNil))) (by decide +kernel)
private theorem p18269 : Nat.Prime 18269 :=
  certify (a := 2) (fs := [(2,2), (4567,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (4567,1)) p4567 primeNil)) (by decide +kernel)
private theorem p18341 : Nat.Prime 18341 :=
  certify (a := 3) (fs := [(2,2), (5,1), (7,1), (131,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (131,1)) p131 primeNil)))) (by decide +kernel)
private theorem p19031 : Nat.Prime 19031 :=
  certify (a := 11) (fs := [(2,1), (5,1), (11,1), (173,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (173,1)) p173 primeNil)))) (by decide +kernel)
private theorem p19219 : Nat.Prime 19219 :=
  certify (a := 2) (fs := [(2,1), (3,1), (3203,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3203,1)) p3203 primeNil))) (by decide +kernel)
private theorem p19267 : Nat.Prime 19267 :=
  certify (a := 3) (fs := [(2,1), (3,1), (13,2), (19,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (19,1)) p19 primeNil)))) (by decide +kernel)
private theorem p19577 : Nat.Prime 19577 :=
  certify (a := 3) (fs := [(2,3), (2447,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (2447,1)) p2447 primeNil)) (by decide +kernel)
private theorem p19661 : Nat.Prime 19661 :=
  certify (a := 2) (fs := [(2,2), (5,1), (983,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (983,1)) p983 primeNil))) (by decide +kernel)
private theorem p20143 : Nat.Prime 20143 :=
  certify (a := 5) (fs := [(2,1), (3,3), (373,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (373,1)) p373 primeNil))) (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 :=
  certify (a := 2) (fs := [(2,2), (5119,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5119,1)) p5119 primeNil)) (by decide +kernel)
private theorem p20639 : Nat.Prime 20639 :=
  certify (a := 11) (fs := [(2,1), (17,1), (607,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (607,1)) p607 primeNil))) (by decide +kernel)
private theorem p20807 : Nat.Prime 20807 :=
  certify (a := 5) (fs := [(2,1), (101,1), (103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (101,1)) p101 (primeCons (t := (103,1)) p103 primeNil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certify (a := 11) (fs := [(2,1), (3,1), (3547,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3547,1)) p3547 primeNil))) (by decide +kernel)
private theorem p21851 : Nat.Prime 21851 :=
  certify (a := 6) (fs := [(2,1), (5,2), (19,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (19,1)) p19 (primeCons (t := (23,1)) p23 primeNil)))) (by decide +kernel)
private theorem p22031 : Nat.Prime 22031 :=
  certify (a := 7) (fs := [(2,1), (5,1), (2203,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (2203,1)) p2203 primeNil))) (by decide +kernel)
private theorem p22111 : Nat.Prime 22111 :=
  certify (a := 6) (fs := [(2,1), (3,1), (5,1), (11,1), (67,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (67,1)) p67 primeNil))))) (by decide +kernel)
private theorem p22669 : Nat.Prime 22669 :=
  certify (a := 2) (fs := [(2,2), (3,1), (1889,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1889,1)) p1889 primeNil))) (by decide +kernel)
private theorem p22853 : Nat.Prime 22853 :=
  certify (a := 2) (fs := [(2,2), (29,1), (197,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (197,1)) p197 primeNil))) (by decide +kernel)
private theorem p23053 : Nat.Prime 23053 :=
  certify (a := 2) (fs := [(2,2), (3,1), (17,1), (113,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (113,1)) p113 primeNil)))) (by decide +kernel)
private theorem p23269 : Nat.Prime 23269 :=
  certify (a := 6) (fs := [(2,2), (3,1), (7,1), (277,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (277,1)) p277 primeNil)))) (by decide +kernel)
private theorem p23279 : Nat.Prime 23279 :=
  certify (a := 7) (fs := [(2,1), (103,1), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (103,1)) p103 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p23773 : Nat.Prime 23773 :=
  certify (a := 5) (fs := [(2,2), (3,1), (7,1), (283,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (283,1)) p283 primeNil)))) (by decide +kernel)
private theorem p24439 : Nat.Prime 24439 :=
  certify (a := 6) (fs := [(2,1), (3,1), (4073,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (4073,1)) p4073 primeNil))) (by decide +kernel)
private theorem p25463 : Nat.Prime 25463 :=
  certify (a := 5) (fs := [(2,1), (29,1), (439,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (439,1)) p439 primeNil))) (by decide +kernel)
private theorem p25633 : Nat.Prime 25633 :=
  certify (a := 5) (fs := [(2,5), (3,2), (89,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (89,1)) p89 primeNil))) (by decide +kernel)
private theorem p26437 : Nat.Prime 26437 :=
  certify (a := 5) (fs := [(2,2), (3,1), (2203,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2203,1)) p2203 primeNil))) (by decide +kernel)
private theorem p26879 : Nat.Prime 26879 :=
  certify (a := 13) (fs := [(2,1), (89,1), (151,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (89,1)) p89 (primeCons (t := (151,1)) p151 primeNil))) (by decide +kernel)
private theorem p26987 : Nat.Prime 26987 :=
  certify (a := 2) (fs := [(2,1), (103,1), (131,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (103,1)) p103 (primeCons (t := (131,1)) p131 primeNil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certify (a := 7) (fs := [(2,1), (13619,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13619,1)) p13619 primeNil)) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certify (a := 5) (fs := [(2,1), (13883,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13883,1)) p13883 primeNil)) (by decide +kernel)
private theorem p28277 : Nat.Prime 28277 :=
  certify (a := 2) (fs := [(2,2), (7069,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7069,1)) p7069 primeNil)) (by decide +kernel)
private theorem p28477 : Nat.Prime 28477 :=
  certify (a := 2) (fs := [(2,2), (3,2), (7,1), (113,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (113,1)) p113 primeNil)))) (by decide +kernel)
private theorem p28843 : Nat.Prime 28843 :=
  certify (a := 2) (fs := [(2,1), (3,1), (11,1), (19,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (19,1)) p19 (primeCons (t := (23,1)) p23 primeNil))))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certify (a := 2) (fs := [(2,2), (7237,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7237,1)) p7237 primeNil)) (by decide +kernel)
private theorem p29483 : Nat.Prime 29483 :=
  certify (a := 2) (fs := [(2,1), (14741,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (14741,1)) p14741 primeNil)) (by decide +kernel)
private theorem p29629 : Nat.Prime 29629 :=
  certify (a := 7) (fs := [(2,2), (3,2), (823,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (823,1)) p823 primeNil))) (by decide +kernel)
private theorem p29641 : Nat.Prime 29641 :=
  certify (a := 7) (fs := [(2,3), (3,1), (5,1), (13,1), (19,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (19,1)) p19 primeNil))))) (by decide +kernel)
private theorem p30047 : Nat.Prime 30047 :=
  certify (a := 5) (fs := [(2,1), (83,1), (181,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (83,1)) p83 (primeCons (t := (181,1)) p181 primeNil))) (by decide +kernel)
private theorem p30089 : Nat.Prime 30089 :=
  certify (a := 3) (fs := [(2,3), (3761,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3761,1)) p3761 primeNil)) (by decide +kernel)
private theorem p30109 : Nat.Prime 30109 :=
  certify (a := 2) (fs := [(2,2), (3,1), (13,1), (193,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (193,1)) p193 primeNil)))) (by decide +kernel)
private theorem p31177 : Nat.Prime 31177 :=
  certify (a := 7) (fs := [(2,3), (3,2), (433,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (433,1)) p433 primeNil))) (by decide +kernel)
private theorem p31319 : Nat.Prime 31319 :=
  certify (a := 7) (fs := [(2,1), (7,1), (2237,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (2237,1)) p2237 primeNil))) (by decide +kernel)
private theorem p31699 : Nat.Prime 31699 :=
  certify (a := 2) (fs := [(2,1), (3,3), (587,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (587,1)) p587 primeNil))) (by decide +kernel)
private theorem p31729 : Nat.Prime 31729 :=
  certify (a := 7) (fs := [(2,4), (3,1), (661,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (661,1)) p661 primeNil))) (by decide +kernel)
private theorem p32009 : Nat.Prime 32009 :=
  certify (a := 3) (fs := [(2,3), (4001,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (4001,1)) p4001 primeNil)) (by decide +kernel)
private theorem p32057 : Nat.Prime 32057 :=
  certify (a := 3) (fs := [(2,3), (4007,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (4007,1)) p4007 primeNil)) (by decide +kernel)
private theorem p32507 : Nat.Prime 32507 :=
  certify (a := 2) (fs := [(2,1), (16253,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (16253,1)) p16253 primeNil)) (by decide +kernel)
private theorem p32533 : Nat.Prime 32533 :=
  certify (a := 2) (fs := [(2,2), (3,1), (2711,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2711,1)) p2711 primeNil))) (by decide +kernel)
private theorem p32563 : Nat.Prime 32563 :=
  certify (a := 2) (fs := [(2,1), (3,5), (67,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (67,1)) p67 primeNil))) (by decide +kernel)
private theorem p32887 : Nat.Prime 32887 :=
  certify (a := 3) (fs := [(2,1), (3,4), (7,1), (29,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 primeNil)))) (by decide +kernel)
private theorem p32941 : Nat.Prime 32941 :=
  certify (a := 2) (fs := [(2,2), (3,3), (5,1), (61,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (61,1)) p61 primeNil)))) (by decide +kernel)
private theorem p33029 : Nat.Prime 33029 :=
  certify (a := 2) (fs := [(2,2), (23,1), (359,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (23,1)) p23 (primeCons (t := (359,1)) p359 primeNil))) (by decide +kernel)
private theorem p33247 : Nat.Prime 33247 :=
  certify (a := 5) (fs := [(2,1), (3,2), (1847,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (1847,1)) p1847 primeNil))) (by decide +kernel)
private theorem p33757 : Nat.Prime 33757 :=
  certify (a := 2) (fs := [(2,2), (3,1), (29,1), (97,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 (primeCons (t := (97,1)) p97 primeNil)))) (by decide +kernel)
private theorem p35053 : Nat.Prime 35053 :=
  certify (a := 2) (fs := [(2,2), (3,1), (23,1), (127,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (23,1)) p23 (primeCons (t := (127,1)) p127 primeNil)))) (by decide +kernel)
private theorem p35279 : Nat.Prime 35279 :=
  certify (a := 29) (fs := [(2,1), (31,1), (569,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (569,1)) p569 primeNil))) (by decide +kernel)
private theorem p35797 : Nat.Prime 35797 :=
  certify (a := 2) (fs := [(2,2), (3,1), (19,1), (157,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (157,1)) p157 primeNil)))) (by decide +kernel)
private theorem p35897 : Nat.Prime 35897 :=
  certify (a := 3) (fs := [(2,3), (7,1), (641,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (641,1)) p641 primeNil))) (by decide +kernel)
private theorem p36107 : Nat.Prime 36107 :=
  certify (a := 2) (fs := [(2,1), (7,1), (2579,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (2579,1)) p2579 primeNil))) (by decide +kernel)
private theorem p36653 : Nat.Prime 36653 :=
  certify (a := 2) (fs := [(2,2), (7,2), (11,1), (17,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,2)) p7 (primeCons (t := (11,1)) p11 (primeCons (t := (17,1)) p17 primeNil)))) (by decide +kernel)
private theorem p36683 : Nat.Prime 36683 :=
  certify (a := 2) (fs := [(2,1), (18341,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (18341,1)) p18341 primeNil)) (by decide +kernel)
private theorem p38791 : Nat.Prime 38791 :=
  certify (a := 6) (fs := [(2,1), (3,2), (5,1), (431,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (431,1)) p431 primeNil)))) (by decide +kernel)
private theorem p38993 : Nat.Prime 38993 :=
  certify (a := 3) (fs := [(2,4), (2437,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (2437,1)) p2437 primeNil)) (by decide +kernel)
private theorem p39323 : Nat.Prime 39323 :=
  certify (a := 2) (fs := [(2,1), (19661,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19661,1)) p19661 primeNil)) (by decide +kernel)
private theorem p39581 : Nat.Prime 39581 :=
  certify (a := 2) (fs := [(2,2), (5,1), (1979,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1979,1)) p1979 primeNil))) (by decide +kernel)
private theorem p39607 : Nat.Prime 39607 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (23,1), (41,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 (primeCons (t := (41,1)) p41 primeNil))))) (by decide +kernel)
private theorem p39671 : Nat.Prime 39671 :=
  certify (a := 7) (fs := [(2,1), (5,1), (3967,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (3967,1)) p3967 primeNil))) (by decide +kernel)
private theorem p40099 : Nat.Prime 40099 :=
  certify (a := 3) (fs := [(2,1), (3,1), (41,1), (163,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (41,1)) p41 (primeCons (t := (163,1)) p163 primeNil)))) (by decide +kernel)
private theorem p40111 : Nat.Prime 40111 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (191,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (191,1)) p191 primeNil))))) (by decide +kernel)
private theorem p41413 : Nat.Prime 41413 :=
  certify (a := 6) (fs := [(2,2), (3,1), (7,1), (17,1), (29,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (29,1)) p29 primeNil))))) (by decide +kernel)
private theorem p41539 : Nat.Prime 41539 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (23,1), (43,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 (primeCons (t := (43,1)) p43 primeNil))))) (by decide +kernel)
private theorem p42101 : Nat.Prime 42101 :=
  certify (a := 2) (fs := [(2,2), (5,2), (421,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (421,1)) p421 primeNil))) (by decide +kernel)
private theorem p42719 : Nat.Prime 42719 :=
  certify (a := 19) (fs := [(2,1), (13,1), (31,1), (53,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (31,1)) p31 (primeCons (t := (53,1)) p53 primeNil)))) (by decide +kernel)
private theorem p44851 : Nat.Prime 44851 :=
  certify (a := 10) (fs := [(2,1), (3,1), (5,2), (13,1), (23,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (23,1)) p23 primeNil))))) (by decide +kernel)
private theorem p45191 : Nat.Prime 45191 :=
  certify (a := 11) (fs := [(2,1), (5,1), (4519,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (4519,1)) p4519 primeNil))) (by decide +kernel)
private theorem p45307 : Nat.Prime 45307 :=
  certify (a := 2) (fs := [(2,1), (3,3), (839,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (839,1)) p839 primeNil))) (by decide +kernel)
private theorem p46307 : Nat.Prime 46307 :=
  certify (a := 2) (fs := [(2,1), (13,2), (137,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,2)) p13 (primeCons (t := (137,1)) p137 primeNil))) (by decide +kernel)
private theorem p46747 : Nat.Prime 46747 :=
  certify (a := 2) (fs := [(2,1), (3,2), (7,2), (53,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (53,1)) p53 primeNil)))) (by decide +kernel)
private theorem p47659 : Nat.Prime 47659 :=
  certify (a := 2) (fs := [(2,1), (3,1), (13,2), (47,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (47,1)) p47 primeNil)))) (by decide +kernel)
private theorem p50929 : Nat.Prime 50929 :=
  certify (a := 11) (fs := [(2,4), (3,1), (1061,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1061,1)) p1061 primeNil))) (by decide +kernel)
private theorem p51977 : Nat.Prime 51977 :=
  certify (a := 3) (fs := [(2,3), (73,1), (89,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (73,1)) p73 (primeCons (t := (89,1)) p89 primeNil))) (by decide +kernel)
private theorem p52237 : Nat.Prime 52237 :=
  certify (a := 6) (fs := [(2,2), (3,2), (1451,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (1451,1)) p1451 primeNil))) (by decide +kernel)
private theorem p52253 : Nat.Prime 52253 :=
  certify (a := 2) (fs := [(2,2), (13063,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13063,1)) p13063 primeNil)) (by decide +kernel)
private theorem p52433 : Nat.Prime 52433 :=
  certify (a := 3) (fs := [(2,4), (29,1), (113,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p52817 : Nat.Prime 52817 :=
  certify (a := 3) (fs := [(2,4), (3301,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3301,1)) p3301 primeNil)) (by decide +kernel)
private theorem p53233 : Nat.Prime 53233 :=
  certify (a := 5) (fs := [(2,4), (3,1), (1109,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1109,1)) p1109 primeNil))) (by decide +kernel)
private theorem p54787 : Nat.Prime 54787 :=
  certify (a := 2) (fs := [(2,1), (3,1), (23,1), (397,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (23,1)) p23 (primeCons (t := (397,1)) p397 primeNil)))) (by decide +kernel)
private theorem p54829 : Nat.Prime 54829 :=
  certify (a := 2) (fs := [(2,2), (3,2), (1523,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (1523,1)) p1523 primeNil))) (by decide +kernel)
private theorem p54919 : Nat.Prime 54919 :=
  certify (a := 3) (fs := [(2,1), (3,5), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (113,1)) p113 primeNil))) (by decide +kernel)
private theorem p55381 : Nat.Prime 55381 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,1), (13,1), (71,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (71,1)) p71 primeNil))))) (by decide +kernel)
private theorem p55829 : Nat.Prime 55829 :=
  certify (a := 2) (fs := [(2,2), (17,1), (821,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (821,1)) p821 primeNil))) (by decide +kernel)
private theorem p56503 : Nat.Prime 56503 :=
  certify (a := 3) (fs := [(2,1), (3,2), (43,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (43,1)) p43 (primeCons (t := (73,1)) p73 primeNil)))) (by decide +kernel)
private theorem p58169 : Nat.Prime 58169 :=
  certify (a := 6) (fs := [(2,3), (11,1), (661,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (661,1)) p661 primeNil))) (by decide +kernel)
private theorem p58967 : Nat.Prime 58967 :=
  certify (a := 5) (fs := [(2,1), (29483,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (29483,1)) p29483 primeNil)) (by decide +kernel)
private theorem p60343 : Nat.Prime 60343 :=
  certify (a := 3) (fs := [(2,1), (3,1), (89,1), (113,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (89,1)) p89 (primeCons (t := (113,1)) p113 primeNil)))) (by decide +kernel)
private theorem p61151 : Nat.Prime 61151 :=
  certify (a := 31) (fs := [(2,1), (5,2), (1223,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (1223,1)) p1223 primeNil))) (by decide +kernel)
private theorem p61627 : Nat.Prime 61627 :=
  certify (a := 3) (fs := [(2,1), (3,1), (10271,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (10271,1)) p10271 primeNil))) (by decide +kernel)
private theorem p62753 : Nat.Prime 62753 :=
  certify (a := 3) (fs := [(2,5), (37,1), (53,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (37,1)) p37 (primeCons (t := (53,1)) p53 primeNil))) (by decide +kernel)
private theorem p63103 : Nat.Prime 63103 :=
  certify (a := 3) (fs := [(2,1), (3,1), (13,1), (809,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (809,1)) p809 primeNil)))) (by decide +kernel)
private theorem p63487 : Nat.Prime 63487 :=
  certify (a := 3) (fs := [(2,1), (3,2), (3527,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (3527,1)) p3527 primeNil))) (by decide +kernel)
private theorem p65183 : Nat.Prime 65183 :=
  certify (a := 5) (fs := [(2,1), (13,1), (23,1), (109,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (23,1)) p23 (primeCons (t := (109,1)) p109 primeNil)))) (by decide +kernel)
private theorem p67349 : Nat.Prime 67349 :=
  certify (a := 2) (fs := [(2,2), (113,1), (149,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (113,1)) p113 (primeCons (t := (149,1)) p149 primeNil))) (by decide +kernel)
private theorem p67447 : Nat.Prime 67447 :=
  certify (a := 3) (fs := [(2,1), (3,3), (1249,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (1249,1)) p1249 primeNil))) (by decide +kernel)
private theorem p70783 : Nat.Prime 70783 :=
  certify (a := 3) (fs := [(2,1), (3,1), (47,1), (251,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (47,1)) p47 (primeCons (t := (251,1)) p251 primeNil)))) (by decide +kernel)
private theorem p72889 : Nat.Prime 72889 :=
  certify (a := 7) (fs := [(2,3), (3,1), (3037,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3037,1)) p3037 primeNil))) (by decide +kernel)
private theorem p74167 : Nat.Prime 74167 :=
  certify (a := 5) (fs := [(2,1), (3,1), (47,1), (263,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (47,1)) p47 (primeCons (t := (263,1)) p263 primeNil)))) (by decide +kernel)
private theorem p74933 : Nat.Prime 74933 :=
  certify (a := 2) (fs := [(2,2), (11,1), (13,1), (131,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (13,1)) p13 (primeCons (t := (131,1)) p131 primeNil)))) (by decide +kernel)
private theorem p78283 : Nat.Prime 78283 :=
  certify (a := 3) (fs := [(2,1), (3,2), (4349,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (4349,1)) p4349 primeNil))) (by decide +kernel)
private theorem p78989 : Nat.Prime 78989 :=
  certify (a := 2) (fs := [(2,2), (7,2), (13,1), (31,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,2)) p7 (primeCons (t := (13,1)) p13 (primeCons (t := (31,1)) p31 primeNil)))) (by decide +kernel)
private theorem p82837 : Nat.Prime 82837 :=
  certify (a := 2) (fs := [(2,2), (3,3), (13,1), (59,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (59,1)) p59 primeNil)))) (by decide +kernel)
private theorem p85199 : Nat.Prime 85199 :=
  certify (a := 7) (fs := [(2,1), (41,1), (1039,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (1039,1)) p1039 primeNil))) (by decide +kernel)
private theorem p85439 : Nat.Prime 85439 :=
  certify (a := 7) (fs := [(2,1), (42719,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (42719,1)) p42719 primeNil)) (by decide +kernel)
private theorem p90217 : Nat.Prime 90217 :=
  certify (a := 22) (fs := [(2,3), (3,2), (7,1), (179,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (179,1)) p179 primeNil)))) (by decide +kernel)
private theorem p92419 : Nat.Prime 92419 :=
  certify (a := 2) (fs := [(2,1), (3,1), (73,1), (211,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (73,1)) p73 (primeCons (t := (211,1)) p211 primeNil)))) (by decide +kernel)
private theorem p93257 : Nat.Prime 93257 :=
  certify (a := 3) (fs := [(2,3), (11657,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (11657,1)) p11657 primeNil)) (by decide +kernel)
private theorem p93553 : Nat.Prime 93553 :=
  certify (a := 5) (fs := [(2,4), (3,1), (1949,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1949,1)) p1949 primeNil))) (by decide +kernel)
private theorem p99277 : Nat.Prime 99277 :=
  certify (a := 2) (fs := [(2,2), (3,1), (8273,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (8273,1)) p8273 primeNil))) (by decide +kernel)
private theorem p101573 : Nat.Prime 101573 :=
  certify (a := 2) (fs := [(2,2), (67,1), (379,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (67,1)) p67 (primeCons (t := (379,1)) p379 primeNil))) (by decide +kernel)
private theorem p108107 : Nat.Prime 108107 :=
  certify (a := 2) (fs := [(2,1), (191,1), (283,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (191,1)) p191 (primeCons (t := (283,1)) p283 primeNil))) (by decide +kernel)
private theorem p111043 : Nat.Prime 111043 :=
  certify (a := 2) (fs := [(2,1), (3,2), (31,1), (199,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (199,1)) p199 primeNil)))) (by decide +kernel)
private theorem p111641 : Nat.Prime 111641 :=
  certify (a := 3) (fs := [(2,3), (5,1), (2791,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (2791,1)) p2791 primeNil))) (by decide +kernel)
private theorem p111659 : Nat.Prime 111659 :=
  certify (a := 2) (fs := [(2,1), (55829,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (55829,1)) p55829 primeNil)) (by decide +kernel)
private theorem p112507 : Nat.Prime 112507 :=
  certify (a := 2) (fs := [(2,1), (3,1), (17,1), (1103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (1103,1)) p1103 primeNil)))) (by decide +kernel)
private theorem p113011 : Nat.Prime 113011 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (3767,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (3767,1)) p3767 primeNil)))) (by decide +kernel)
private theorem p113149 : Nat.Prime 113149 :=
  certify (a := 10) (fs := [(2,2), (3,2), (7,1), (449,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (449,1)) p449 primeNil)))) (by decide +kernel)
private theorem p115597 : Nat.Prime 115597 :=
  certify (a := 2) (fs := [(2,2), (3,2), (13,2), (19,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (19,1)) p19 primeNil)))) (by decide +kernel)
private theorem p116269 : Nat.Prime 116269 :=
  certify (a := 6) (fs := [(2,2), (3,1), (9689,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (9689,1)) p9689 primeNil))) (by decide +kernel)
private theorem p116929 : Nat.Prime 116929 :=
  certify (a := 19) (fs := [(2,6), (3,2), (7,1), (29,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 primeNil)))) (by decide +kernel)
private theorem p117041 : Nat.Prime 117041 :=
  certify (a := 3) (fs := [(2,4), (5,1), (7,1), (11,1), (19,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 (primeCons (t := (19,1)) p19 primeNil))))) (by decide +kernel)
private theorem p118189 : Nat.Prime 118189 :=
  certify (a := 13) (fs := [(2,2), (3,2), (7,2), (67,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (67,1)) p67 primeNil)))) (by decide +kernel)
private theorem p120349 : Nat.Prime 120349 :=
  certify (a := 6) (fs := [(2,2), (3,2), (3343,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (3343,1)) p3343 primeNil))) (by decide +kernel)
private theorem p122203 : Nat.Prime 122203 :=
  certify (a := 2) (fs := [(2,1), (3,3), (31,1), (73,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (73,1)) p73 primeNil)))) (by decide +kernel)
private theorem p125507 : Nat.Prime 125507 :=
  certify (a := 2) (fs := [(2,1), (62753,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (62753,1)) p62753 primeNil)) (by decide +kernel)
private theorem p131221 : Nat.Prime 131221 :=
  certify (a := 2) (fs := [(2,2), (3,8), (5,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,8)) p3 (primeCons (t := (5,1)) p5 primeNil))) (by decide +kernel)
private theorem p132989 : Nat.Prime 132989 :=
  certify (a := 2) (fs := [(2,2), (33247,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (33247,1)) p33247 primeNil)) (by decide +kernel)
private theorem p134587 : Nat.Prime 134587 :=
  certify (a := 2) (fs := [(2,1), (3,2), (7477,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7477,1)) p7477 primeNil))) (by decide +kernel)
private theorem p137209 : Nat.Prime 137209 :=
  certify (a := 11) (fs := [(2,3), (3,1), (5717,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5717,1)) p5717 primeNil))) (by decide +kernel)
private theorem p141461 : Nat.Prime 141461 :=
  certify (a := 7) (fs := [(2,2), (5,1), (11,1), (643,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (643,1)) p643 primeNil)))) (by decide +kernel)
private theorem p144773 : Nat.Prime 144773 :=
  certify (a := 2) (fs := [(2,2), (17,1), (2129,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (2129,1)) p2129 primeNil))) (by decide +kernel)
private theorem p144839 : Nat.Prime 144839 :=
  certify (a := 7) (fs := [(2,1), (139,1), (521,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (139,1)) p139 (primeCons (t := (521,1)) p521 primeNil))) (by decide +kernel)
private theorem p148573 : Nat.Prime 148573 :=
  certify (a := 5) (fs := [(2,2), (3,2), (4127,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (4127,1)) p4127 primeNil))) (by decide +kernel)
private theorem p160903 : Nat.Prime 160903 :=
  certify (a := 5) (fs := [(2,1), (3,2), (7,1), (1277,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (1277,1)) p1277 primeNil)))) (by decide +kernel)
private theorem p164503 : Nat.Prime 164503 :=
  certify (a := 3) (fs := [(2,1), (3,2), (13,1), (19,1), (37,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (19,1)) p19 (primeCons (t := (37,1)) p37 primeNil))))) (by decide +kernel)
private theorem p170881 : Nat.Prime 170881 :=
  certify (a := 11) (fs := [(2,7), (3,1), (5,1), (89,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (89,1)) p89 primeNil)))) (by decide +kernel)
private theorem p175291 : Nat.Prime 175291 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (5843,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (5843,1)) p5843 primeNil)))) (by decide +kernel)
private theorem p180137 : Nat.Prime 180137 :=
  certify (a := 3) (fs := [(2,3), (11,1), (23,1), (89,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (23,1)) p23 (primeCons (t := (89,1)) p89 primeNil)))) (by decide +kernel)
private theorem p190823 : Nat.Prime 190823 :=
  certify (a := 5) (fs := [(2,1), (73,1), (1307,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (73,1)) p73 (primeCons (t := (1307,1)) p1307 primeNil))) (by decide +kernel)
private theorem p191497 : Nat.Prime 191497 :=
  certify (a := 5) (fs := [(2,3), (3,1), (79,1), (101,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (79,1)) p79 (primeCons (t := (101,1)) p101 primeNil)))) (by decide +kernel)
private theorem p192343 : Nat.Prime 192343 :=
  certify (a := 5) (fs := [(2,1), (3,1), (32057,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (32057,1)) p32057 primeNil))) (by decide +kernel)
private theorem p201661 : Nat.Prime 201661 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (3361,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (3361,1)) p3361 primeNil)))) (by decide +kernel)
private theorem p203969 : Nat.Prime 203969 :=
  certify (a := 3) (fs := [(2,6), (3187,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3187,1)) p3187 primeNil)) (by decide +kernel)
private theorem p206281 : Nat.Prime 206281 :=
  certify (a := 7) (fs := [(2,3), (3,3), (5,1), (191,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (191,1)) p191 primeNil)))) (by decide +kernel)
private theorem p207877 : Nat.Prime 207877 :=
  certify (a := 6) (fs := [(2,2), (3,1), (17,1), (1019,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (1019,1)) p1019 primeNil)))) (by decide +kernel)
private theorem p216761 : Nat.Prime 216761 :=
  certify (a := 3) (fs := [(2,3), (5,1), (5419,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (5419,1)) p5419 primeNil))) (by decide +kernel)
private theorem p223319 : Nat.Prime 223319 :=
  certify (a := 13) (fs := [(2,1), (111659,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (111659,1)) p111659 primeNil)) (by decide +kernel)
private theorem p233357 : Nat.Prime 233357 :=
  certify (a := 2) (fs := [(2,2), (227,1), (257,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (227,1)) p227 (primeCons (t := (257,1)) p257 primeNil))) (by decide +kernel)
private theorem p243703 : Nat.Prime 243703 :=
  certify (a := 3) (fs := [(2,1), (3,3), (4513,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (4513,1)) p4513 primeNil))) (by decide +kernel)
private theorem p246919 : Nat.Prime 246919 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (5879,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (5879,1)) p5879 primeNil)))) (by decide +kernel)
private theorem p248971 : Nat.Prime 248971 :=
  certify (a := 7) (fs := [(2,1), (3,1), (5,1), (43,1), (193,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (43,1)) p43 (primeCons (t := (193,1)) p193 primeNil))))) (by decide +kernel)
private theorem p250619 : Nat.Prime 250619 :=
  certify (a := 2) (fs := [(2,1), (29,2), (149,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (29,2)) p29 (primeCons (t := (149,1)) p149 primeNil))) (by decide +kernel)
private theorem p256337 : Nat.Prime 256337 :=
  certify (a := 3) (fs := [(2,4), (37,1), (433,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (37,1)) p37 (primeCons (t := (433,1)) p433 primeNil))) (by decide +kernel)
private theorem p280673 : Nat.Prime 280673 :=
  certify (a := 3) (fs := [(2,5), (7,2), (179,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (7,2)) p7 (primeCons (t := (179,1)) p179 primeNil))) (by decide +kernel)
private theorem p281641 : Nat.Prime 281641 :=
  certify (a := 11) (fs := [(2,3), (3,1), (5,1), (2347,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (2347,1)) p2347 primeNil)))) (by decide +kernel)
private theorem p283133 : Nat.Prime 283133 :=
  certify (a := 2) (fs := [(2,2), (70783,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (70783,1)) p70783 primeNil)) (by decide +kernel)
private theorem p300733 : Nat.Prime 300733 :=
  certify (a := 5) (fs := [(2,2), (3,1), (19,1), (1319,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (1319,1)) p1319 primeNil)))) (by decide +kernel)
private theorem p313133 : Nat.Prime 313133 :=
  certify (a := 2) (fs := [(2,2), (78283,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (78283,1)) p78283 primeNil)) (by decide +kernel)
private theorem p314599 : Nat.Prime 314599 :=
  certify (a := 3) (fs := [(2,1), (3,1), (52433,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (52433,1)) p52433 primeNil))) (by decide +kernel)
private theorem p318949 : Nat.Prime 318949 :=
  certify (a := 2) (fs := [(2,2), (3,1), (7,1), (3797,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (3797,1)) p3797 primeNil)))) (by decide +kernel)
private theorem p319399 : Nat.Prime 319399 :=
  certify (a := 6) (fs := [(2,1), (3,1), (53233,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (53233,1)) p53233 primeNil))) (by decide +kernel)
private theorem p324697 : Nat.Prime 324697 :=
  certify (a := 5) (fs := [(2,3), (3,1), (83,1), (163,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 (primeCons (t := (163,1)) p163 primeNil)))) (by decide +kernel)
private theorem p331769 : Nat.Prime 331769 :=
  certify (a := 3) (fs := [(2,3), (113,1), (367,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (113,1)) p113 (primeCons (t := (367,1)) p367 primeNil))) (by decide +kernel)
private theorem p332113 : Nat.Prime 332113 :=
  certify (a := 5) (fs := [(2,4), (3,1), (11,1), (17,1), (37,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (17,1)) p17 (primeCons (t := (37,1)) p37 primeNil))))) (by decide +kernel)
private theorem p346441 : Nat.Prime 346441 :=
  certify (a := 44) (fs := [(2,3), (3,1), (5,1), (2887,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (2887,1)) p2887 primeNil)))) (by decide +kernel)
private theorem p361069 : Nat.Prime 361069 :=
  certify (a := 6) (fs := [(2,2), (3,1), (30089,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (30089,1)) p30089 primeNil))) (by decide +kernel)
private theorem p363773 : Nat.Prime 363773 :=
  certify (a := 2) (fs := [(2,2), (199,1), (457,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (199,1)) p199 (primeCons (t := (457,1)) p457 primeNil))) (by decide +kernel)
private theorem p376307 : Nat.Prime 376307 :=
  certify (a := 2) (fs := [(2,1), (7,1), (26879,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (26879,1)) p26879 primeNil))) (by decide +kernel)
private theorem p383347 : Nat.Prime 383347 :=
  certify (a := 3) (fs := [(2,1), (3,3), (31,1), (229,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (229,1)) p229 primeNil)))) (by decide +kernel)
private theorem p384509 : Nat.Prime 384509 :=
  certify (a := 2) (fs := [(2,2), (97,1), (991,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (97,1)) p97 (primeCons (t := (991,1)) p991 primeNil))) (by decide +kernel)
private theorem p396203 : Nat.Prime 396203 :=
  certify (a := 5) (fs := [(2,1), (17,1), (43,1), (271,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (43,1)) p43 (primeCons (t := (271,1)) p271 primeNil)))) (by decide +kernel)
private theorem p419623 : Nat.Prime 419623 :=
  certify (a := 10) (fs := [(2,1), (3,1), (7,1), (97,1), (103,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (97,1)) p97 (primeCons (t := (103,1)) p103 primeNil))))) (by decide +kernel)
private theorem p467963 : Nat.Prime 467963 :=
  certify (a := 2) (fs := [(2,1), (11,1), (89,1), (239,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (89,1)) p89 (primeCons (t := (239,1)) p239 primeNil)))) (by decide +kernel)
private theorem p470731 : Nat.Prime 470731 :=
  certify (a := 19) (fs := [(2,1), (3,1), (5,1), (13,1), (17,1), (71,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (17,1)) p17 (primeCons (t := (71,1)) p71 primeNil)))))) (by decide +kernel)
private theorem p473867 : Nat.Prime 473867 :=
  certify (a := 5) (fs := [(2,1), (31,1), (7643,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (7643,1)) p7643 primeNil))) (by decide +kernel)
private theorem p488639 : Nat.Prime 488639 :=
  certify (a := 7) (fs := [(2,1), (41,1), (59,1), (101,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (59,1)) p59 (primeCons (t := (101,1)) p101 primeNil)))) (by decide +kernel)
private theorem p493523 : Nat.Prime 493523 :=
  certify (a := 5) (fs := [(2,1), (29,1), (67,1), (127,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (67,1)) p67 (primeCons (t := (127,1)) p127 primeNil)))) (by decide +kernel)
private theorem p529871 : Nat.Prime 529871 :=
  certify (a := 22) (fs := [(2,1), (5,1), (11,1), (4817,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (4817,1)) p4817 primeNil)))) (by decide +kernel)
private theorem p534167 : Nat.Prime 534167 :=
  certify (a := 5) (fs := [(2,1), (19,1), (14057,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (14057,1)) p14057 primeNil))) (by decide +kernel)
private theorem p550813 : Nat.Prime 550813 :=
  certify (a := 2) (fs := [(2,2), (3,1), (197,1), (233,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (197,1)) p197 (primeCons (t := (233,1)) p233 primeNil)))) (by decide +kernel)
private theorem p560767 : Nat.Prime 560767 :=
  certify (a := 3) (fs := [(2,1), (3,1), (19,1), (4919,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (4919,1)) p4919 primeNil)))) (by decide +kernel)
private theorem p607627 : Nat.Prime 607627 :=
  certify (a := 2) (fs := [(2,1), (3,2), (33757,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (33757,1)) p33757 primeNil))) (by decide +kernel)
private theorem p698239 : Nat.Prime 698239 :=
  certify (a := 3) (fs := [(2,1), (3,2), (38791,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (38791,1)) p38791 primeNil))) (by decide +kernel)
private theorem p714139 : Nat.Prime 714139 :=
  certify (a := 2) (fs := [(2,1), (3,1), (41,1), (2903,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (41,1)) p41 (primeCons (t := (2903,1)) p2903 primeNil)))) (by decide +kernel)
private theorem p715727 : Nat.Prime 715727 :=
  certify (a := 5) (fs := [(2,1), (11,1), (32533,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (32533,1)) p32533 primeNil))) (by decide +kernel)
private theorem p728921 : Nat.Prime 728921 :=
  certify (a := 3) (fs := [(2,3), (5,1), (18223,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (18223,1)) p18223 primeNil))) (by decide +kernel)
private theorem p735649 : Nat.Prime 735649 :=
  certify (a := 11) (fs := [(2,5), (3,1), (79,1), (97,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (79,1)) p79 (primeCons (t := (97,1)) p97 primeNil)))) (by decide +kernel)
private theorem p739493 : Nat.Prime 739493 :=
  certify (a := 2) (fs := [(2,2), (13,1), (14221,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (14221,1)) p14221 primeNil))) (by decide +kernel)
private theorem p769019 : Nat.Prime 769019 :=
  certify (a := 2) (fs := [(2,1), (384509,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (384509,1)) p384509 primeNil)) (by decide +kernel)
private theorem p803057 : Nat.Prime 803057 :=
  certify (a := 3) (fs := [(2,4), (53,1), (947,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (53,1)) p53 (primeCons (t := (947,1)) p947 primeNil))) (by decide +kernel)
private theorem p808361 : Nat.Prime 808361 :=
  certify (a := 12) (fs := [(2,3), (5,1), (7,1), (2887,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (2887,1)) p2887 primeNil)))) (by decide +kernel)
private theorem p822589 : Nat.Prime 822589 :=
  certify (a := 2) (fs := [(2,2), (3,1), (13,1), (5273,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (5273,1)) p5273 primeNil)))) (by decide +kernel)
private theorem p842021 : Nat.Prime 842021 :=
  certify (a := 2) (fs := [(2,2), (5,1), (42101,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (42101,1)) p42101 primeNil))) (by decide +kernel)
private theorem p868639 : Nat.Prime 868639 :=
  certify (a := 3) (fs := [(2,1), (3,1), (144773,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (144773,1)) p144773 primeNil))) (by decide +kernel)
private theorem p888163 : Nat.Prime 888163 :=
  certify (a := 3) (fs := [(2,1), (3,1), (11,1), (13457,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (13457,1)) p13457 primeNil)))) (by decide +kernel)
private theorem p891439 : Nat.Prime 891439 :=
  certify (a := 3) (fs := [(2,1), (3,1), (148573,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (148573,1)) p148573 primeNil))) (by decide +kernel)
private theorem p893681 : Nat.Prime 893681 :=
  certify (a := 6) (fs := [(2,4), (5,1), (11171,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11171,1)) p11171 primeNil))) (by decide +kernel)
private theorem p922513 : Nat.Prime 922513 :=
  certify (a := 5) (fs := [(2,4), (3,1), (19219,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19219,1)) p19219 primeNil))) (by decide +kernel)
private theorem p922739 : Nat.Prime 922739 :=
  certify (a := 2) (fs := [(2,1), (181,1), (2549,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (181,1)) p181 (primeCons (t := (2549,1)) p2549 primeNil))) (by decide +kernel)
private theorem p949853 : Nat.Prime 949853 :=
  certify (a := 2) (fs := [(2,2), (83,1), (2861,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (83,1)) p83 (primeCons (t := (2861,1)) p2861 primeNil))) (by decide +kernel)
private theorem p982231 : Nat.Prime 982231 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (29,1), (1129,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (29,1)) p29 (primeCons (t := (1129,1)) p1129 primeNil))))) (by decide +kernel)
private theorem p989239 : Nat.Prime 989239 :=
  certify (a := 3) (fs := [(2,1), (3,1), (79,1), (2087,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (79,1)) p79 (primeCons (t := (2087,1)) p2087 primeNil)))) (by decide +kernel)
private theorem p990211 : Nat.Prime 990211 :=
  certify (a := 10) (fs := [(2,1), (3,1), (5,1), (13,1), (2539,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (2539,1)) p2539 primeNil))))) (by decide +kernel)
private theorem p1052203 : Nat.Prime 1052203 :=
  certify (a := 2) (fs := [(2,1), (3,1), (31,1), (5657,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (5657,1)) p5657 primeNil)))) (by decide +kernel)
private theorem p1056641 : Nat.Prime 1056641 :=
  certify (a := 6) (fs := [(2,7), (5,1), (13,1), (127,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (127,1)) p127 primeNil)))) (by decide +kernel)
private theorem p1059743 : Nat.Prime 1059743 :=
  certify (a := 5) (fs := [(2,1), (529871,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (529871,1)) p529871 primeNil)) (by decide +kernel)
private theorem p1083211 : Nat.Prime 1083211 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,1), (36107,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (36107,1)) p36107 primeNil)))) (by decide +kernel)
private theorem p1163039 : Nat.Prime 1163039 :=
  certify (a := 11) (fs := [(2,1), (17,1), (79,1), (433,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (79,1)) p79 (primeCons (t := (433,1)) p433 primeNil)))) (by decide +kernel)
private theorem p1217933 : Nat.Prime 1217933 :=
  certify (a := 2) (fs := [(2,2), (43,1), (73,1), (97,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (43,1)) p43 (primeCons (t := (73,1)) p73 (primeCons (t := (97,1)) p97 primeNil)))) (by decide +kernel)
private theorem p1298789 : Nat.Prime 1298789 :=
  certify (a := 2) (fs := [(2,2), (324697,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (324697,1)) p324697 primeNil)) (by decide +kernel)
private theorem p1332517 : Nat.Prime 1332517 :=
  certify (a := 5) (fs := [(2,2), (3,1), (111043,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (111043,1)) p111043 primeNil))) (by decide +kernel)
private theorem p1335007 : Nat.Prime 1335007 :=
  certify (a := 5) (fs := [(2,1), (3,2), (74167,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (74167,1)) p74167 primeNil))) (by decide +kernel)
private theorem p1420921 : Nat.Prime 1420921 :=
  certify (a := 7) (fs := [(2,3), (3,2), (5,1), (3947,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (3947,1)) p3947 primeNil)))) (by decide +kernel)
private theorem p1478987 : Nat.Prime 1478987 :=
  certify (a := 2) (fs := [(2,1), (739493,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (739493,1)) p739493 primeNil)) (by decide +kernel)
private theorem p1480571 : Nat.Prime 1480571 :=
  certify (a := 2) (fs := [(2,1), (5,1), (7,1), (13,1), (1627,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 (primeCons (t := (1627,1)) p1627 primeNil))))) (by decide +kernel)
private theorem p1491839 : Nat.Prime 1491839 :=
  certify (a := 13) (fs := [(2,1), (239,1), (3121,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (239,1)) p239 (primeCons (t := (3121,1)) p3121 primeNil))) (by decide +kernel)
private theorem p1528001 : Nat.Prime 1528001 :=
  certify (a := 3) (fs := [(2,6), (5,3), (191,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (5,3)) p5 (primeCons (t := (191,1)) p191 primeNil))) (by decide +kernel)
private theorem p1549921 : Nat.Prime 1549921 :=
  certify (a := 17) (fs := [(2,5), (3,1), (5,1), (3229,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (3229,1)) p3229 primeNil)))) (by decide +kernel)
private theorem p1566793 : Nat.Prime 1566793 :=
  certify (a := 5) (fs := [(2,3), (3,2), (47,1), (463,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (47,1)) p47 (primeCons (t := (463,1)) p463 primeNil)))) (by decide +kernel)
private theorem p1574653 : Nat.Prime 1574653 :=
  certify (a := 6) (fs := [(2,2), (3,1), (131221,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (131221,1)) p131221 primeNil))) (by decide +kernel)
private theorem p1778041 : Nat.Prime 1778041 :=
  certify (a := 17) (fs := [(2,3), (3,2), (5,1), (11,1), (449,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (449,1)) p449 primeNil))))) (by decide +kernel)
private theorem p1781743 : Nat.Prime 1781743 :=
  certify (a := 5) (fs := [(2,1), (3,1), (149,1), (1993,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (149,1)) p149 (primeCons (t := (1993,1)) p1993 primeNil)))) (by decide +kernel)
private theorem p1803077 : Nat.Prime 1803077 :=
  certify (a := 2) (fs := [(2,2), (11,1), (43,1), (953,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (43,1)) p43 (primeCons (t := (953,1)) p953 primeNil)))) (by decide +kernel)
private theorem p1809601 : Nat.Prime 1809601 :=
  certify (a := 11) (fs := [(2,6), (3,1), (5,2), (13,1), (29,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (29,1)) p29 primeNil))))) (by decide +kernel)
private theorem p1840327 : Nat.Prime 1840327 :=
  certify (a := 3) (fs := [(2,1), (3,1), (41,1), (7481,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (41,1)) p41 (primeCons (t := (7481,1)) p7481 primeNil)))) (by decide +kernel)
private theorem p1954613 : Nat.Prime 1954613 :=
  certify (a := 2) (fs := [(2,2), (11,1), (31,1), (1433,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (31,1)) p31 (primeCons (t := (1433,1)) p1433 primeNil)))) (by decide +kernel)
private theorem p1991707 : Nat.Prime 1991707 :=
  certify (a := 2) (fs := [(2,1), (3,1), (137,1), (2423,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (137,1)) p137 (primeCons (t := (2423,1)) p2423 primeNil)))) (by decide +kernel)
private theorem p2236781 : Nat.Prime 2236781 :=
  certify (a := 3) (fs := [(2,2), (5,1), (7,1), (13,1), (1229,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 (primeCons (t := (1229,1)) p1229 primeNil))))) (by decide +kernel)
private theorem p2286671 : Nat.Prime 2286671 :=
  certify (a := 21) (fs := [(2,1), (5,1), (17,1), (13451,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (13451,1)) p13451 primeNil)))) (by decide +kernel)
private theorem p2307059 : Nat.Prime 2307059 :=
  certify (a := 2) (fs := [(2,1), (13,1), (89,1), (997,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (89,1)) p89 (primeCons (t := (997,1)) p997 primeNil)))) (by decide +kernel)
private theorem p2422999 : Nat.Prime 2422999 :=
  certify (a := 3) (fs := [(2,1), (3,2), (227,1), (593,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (227,1)) p227 (primeCons (t := (593,1)) p593 primeNil)))) (by decide +kernel)
private theorem p2520257 : Nat.Prime 2520257 :=
  certify (a := 3) (fs := [(2,6), (53,1), (743,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (53,1)) p53 (primeCons (t := (743,1)) p743 primeNil))) (by decide +kernel)
private theorem p2526077 : Nat.Prime 2526077 :=
  certify (a := 2) (fs := [(2,2), (7,1), (90217,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (90217,1)) p90217 primeNil))) (by decide +kernel)
private theorem p2629031 : Nat.Prime 2629031 :=
  certify (a := 11) (fs := [(2,1), (5,1), (19,1), (101,1), (137,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 (primeCons (t := (101,1)) p101 (primeCons (t := (137,1)) p137 primeNil))))) (by decide +kernel)
private theorem p2632907 : Nat.Prime 2632907 :=
  certify (a := 6) (fs := [(2,1), (19,1), (193,1), (359,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (193,1)) p193 (primeCons (t := (359,1)) p359 primeNil)))) (by decide +kernel)
private theorem p2664967 : Nat.Prime 2664967 :=
  certify (a := 5) (fs := [(2,1), (3,1), (541,1), (821,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (541,1)) p541 (primeCons (t := (821,1)) p821 primeNil)))) (by decide +kernel)
private theorem p2698583 : Nat.Prime 2698583 :=
  certify (a := 5) (fs := [(2,1), (409,1), (3299,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (409,1)) p409 (primeCons (t := (3299,1)) p3299 primeNil))) (by decide +kernel)
private theorem p2758829 : Nat.Prime 2758829 :=
  certify (a := 2) (fs := [(2,2), (17,1), (29,1), (1399,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (29,1)) p29 (primeCons (t := (1399,1)) p1399 primeNil)))) (by decide +kernel)
private theorem p2866781 : Nat.Prime 2866781 :=
  certify (a := 3) (fs := [(2,2), (5,1), (7,1), (20477,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (20477,1)) p20477 primeNil)))) (by decide +kernel)
private theorem p2875933 : Nat.Prime 2875933 :=
  certify (a := 2) (fs := [(2,2), (3,3), (31,1), (859,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (859,1)) p859 primeNil)))) (by decide +kernel)
private theorem p2935249 : Nat.Prime 2935249 :=
  certify (a := 13) (fs := [(2,4), (3,1), (61151,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (61151,1)) p61151 primeNil))) (by decide +kernel)
private theorem p2994367 : Nat.Prime 2994367 :=
  certify (a := 5) (fs := [(2,1), (3,1), (29,1), (17209,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 (primeCons (t := (17209,1)) p17209 primeNil)))) (by decide +kernel)
private theorem p3189491 : Nat.Prime 3189491 :=
  certify (a := 2) (fs := [(2,1), (5,1), (318949,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (318949,1)) p318949 primeNil))) (by decide +kernel)
private theorem p3193991 : Nat.Prime 3193991 :=
  certify (a := 11) (fs := [(2,1), (5,1), (319399,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (319399,1)) p319399 primeNil))) (by decide +kernel)
private theorem p3249641 : Nat.Prime 3249641 :=
  certify (a := 3) (fs := [(2,3), (5,1), (137,1), (593,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (137,1)) p137 (primeCons (t := (593,1)) p593 primeNil)))) (by decide +kernel)
private theorem p3279811 : Nat.Prime 3279811 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (17,1), (59,1), (109,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (59,1)) p59 (primeCons (t := (109,1)) p109 primeNil)))))) (by decide +kernel)
private theorem p3436841 : Nat.Prime 3436841 :=
  certify (a := 3) (fs := [(2,3), (5,1), (11,1), (73,1), (107,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (73,1)) p73 (primeCons (t := (107,1)) p107 primeNil))))) (by decide +kernel)
private theorem p3449461 : Nat.Prime 3449461 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (7,1), (43,1), (191,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (43,1)) p43 (primeCons (t := (191,1)) p191 primeNil)))))) (by decide +kernel)
private theorem p3464411 : Nat.Prime 3464411 :=
  certify (a := 2) (fs := [(2,1), (5,1), (346441,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (346441,1)) p346441 primeNil))) (by decide +kernel)
private theorem p3496223 : Nat.Prime 3496223 :=
  certify (a := 5) (fs := [(2,1), (59,1), (29629,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (59,1)) p59 (primeCons (t := (29629,1)) p29629 primeNil))) (by decide +kernel)
private theorem p3693841 : Nat.Prime 3693841 :=
  certify (a := 11) (fs := [(2,4), (3,1), (5,1), (15391,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (15391,1)) p15391 primeNil)))) (by decide +kernel)
private theorem p3738607 : Nat.Prime 3738607 :=
  certify (a := 3) (fs := [(2,1), (3,1), (17,1), (36653,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (36653,1)) p36653 primeNil)))) (by decide +kernel)
private theorem p3785809 : Nat.Prime 3785809 :=
  certify (a := 7) (fs := [(2,4), (3,1), (13,1), (6067,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (6067,1)) p6067 primeNil)))) (by decide +kernel)
private theorem p3789119 : Nat.Prime 3789119 :=
  certify (a := 11) (fs := [(2,1), (67,1), (28277,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (67,1)) p67 (primeCons (t := (28277,1)) p28277 primeNil))) (by decide +kernel)
private theorem p3946177 : Nat.Prime 3946177 :=
  certify (a := 5) (fs := [(2,6), (3,2), (13,1), (17,1), (31,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (17,1)) p17 (primeCons (t := (31,1)) p31 primeNil))))) (by decide +kernel)
private theorem p3998749 : Nat.Prime 3998749 :=
  certify (a := 2) (fs := [(2,2), (3,1), (13,1), (25633,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (25633,1)) p25633 primeNil)))) (by decide +kernel)
private theorem p4097383 : Nat.Prime 4097383 :=
  certify (a := 3) (fs := [(2,1), (3,1), (89,1), (7673,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (89,1)) p89 (primeCons (t := (7673,1)) p7673 primeNil)))) (by decide +kernel)
private theorem p4243711 : Nat.Prime 4243711 :=
  certify (a := 12) (fs := [(2,1), (3,1), (5,1), (17,1), (53,1), (157,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (53,1)) p53 (primeCons (t := (157,1)) p157 primeNil)))))) (by decide +kernel)
private theorem p4294363 : Nat.Prime 4294363 :=
  certify (a := 2) (fs := [(2,1), (3,1), (715727,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (715727,1)) p715727 primeNil))) (by decide +kernel)
private theorem p4428701 : Nat.Prime 4428701 :=
  certify (a := 3) (fs := [(2,2), (5,2), (67,1), (661,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (67,1)) p67 (primeCons (t := (661,1)) p661 primeNil)))) (by decide +kernel)
private theorem p4441721 : Nat.Prime 4441721 :=
  certify (a := 3) (fs := [(2,3), (5,1), (111043,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (111043,1)) p111043 primeNil))) (by decide +kernel)
private theorem p4599169 : Nat.Prime 4599169 :=
  certify (a := 23) (fs := [(2,7), (3,1), (7,1), (29,1), (59,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 (primeCons (t := (59,1)) p59 primeNil))))) (by decide +kernel)
private theorem p5248057 : Nat.Prime 5248057 :=
  certify (a := 5) (fs := [(2,3), (3,1), (11,1), (103,1), (193,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (103,1)) p103 (primeCons (t := (193,1)) p193 primeNil))))) (by decide +kernel)
private theorem p5258063 : Nat.Prime 5258063 :=
  certify (a := 5) (fs := [(2,1), (2629031,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (2629031,1)) p2629031 primeNil)) (by decide +kernel)
private theorem p5362087 : Nat.Prime 5362087 :=
  certify (a := 5) (fs := [(2,1), (3,1), (893681,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (893681,1)) p893681 primeNil))) (by decide +kernel)
private theorem p5536753 : Nat.Prime 5536753 :=
  certify (a := 5) (fs := [(2,4), (3,1), (13,1), (19,1), (467,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (19,1)) p19 (primeCons (t := (467,1)) p467 primeNil))))) (by decide +kernel)
private theorem p5694067 : Nat.Prime 5694067 :=
  certify (a := 2) (fs := [(2,1), (3,2), (7,1), (45191,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (45191,1)) p45191 primeNil)))) (by decide +kernel)
private theorem p5699119 : Nat.Prime 5699119 :=
  certify (a := 3) (fs := [(2,1), (3,1), (949853,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (949853,1)) p949853 primeNil))) (by decide +kernel)
private theorem p6053041 : Nat.Prime 6053041 :=
  certify (a := 13) (fs := [(2,4), (3,2), (5,1), (7,1), (1201,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (1201,1)) p1201 primeNil))))) (by decide +kernel)
private theorem p6195481 : Nat.Prime 6195481 :=
  certify (a := 7) (fs := [(2,3), (3,1), (5,1), (17,1), (3037,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (3037,1)) p3037 primeNil))))) (by decide +kernel)
private theorem p6499111 : Nat.Prime 6499111 :=
  certify (a := 6) (fs := [(2,1), (3,1), (5,1), (23,1), (9419,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 (primeCons (t := (9419,1)) p9419 primeNil))))) (by decide +kernel)
private theorem p6582593 : Nat.Prime 6582593 :=
  certify (a := 3) (fs := [(2,6), (163,1), (631,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (163,1)) p163 (primeCons (t := (631,1)) p631 primeNil))) (by decide +kernel)
private theorem p6730501 : Nat.Prime 6730501 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,3), (7,1), (641,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,3)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (641,1)) p641 primeNil))))) (by decide +kernel)
private theorem p6921179 : Nat.Prime 6921179 :=
  certify (a := 2) (fs := [(2,1), (11,1), (314599,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (314599,1)) p314599 primeNil))) (by decide +kernel)
private theorem p7276781 : Nat.Prime 7276781 :=
  certify (a := 2) (fs := [(2,2), (5,1), (7,1), (51977,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (51977,1)) p51977 primeNil)))) (by decide +kernel)
private theorem p7311701 : Nat.Prime 7311701 :=
  certify (a := 2) (fs := [(2,2), (5,2), (11,1), (17,2), (23,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (17,2)) p17 (primeCons (t := (23,1)) p23 primeNil))))) (by decide +kernel)
private theorem p7361309 : Nat.Prime 7361309 :=
  certify (a := 2) (fs := [(2,2), (1840327,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (1840327,1)) p1840327 primeNil)) (by decide +kernel)
private theorem p7425463 : Nat.Prime 7425463 :=
  certify (a := 3) (fs := [(2,1), (3,1), (11,1), (112507,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (112507,1)) p112507 primeNil)))) (by decide +kernel)
private theorem p7535659 : Nat.Prime 7535659 :=
  certify (a := 3) (fs := [(2,1), (3,1), (13,1), (17,1), (5683,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (17,1)) p17 (primeCons (t := (5683,1)) p5683 primeNil))))) (by decide +kernel)
private theorem p7578239 : Nat.Prime 7578239 :=
  certify (a := 7) (fs := [(2,1), (3789119,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3789119,1)) p3789119 primeNil)) (by decide +kernel)
private theorem p7689827 : Nat.Prime 7689827 :=
  certify (a := 2) (fs := [(2,1), (151,1), (25463,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (151,1)) p151 (primeCons (t := (25463,1)) p25463 primeNil))) (by decide +kernel)
private theorem p9353671 : Nat.Prime 9353671 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (167,1), (1867,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (167,1)) p167 (primeCons (t := (1867,1)) p1867 primeNil))))) (by decide +kernel)
private theorem p9393991 : Nat.Prime 9393991 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (313133,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (313133,1)) p313133 primeNil)))) (by decide +kernel)
private theorem p9748927 : Nat.Prime 9748927 :=
  certify (a := 3) (fs := [(2,1), (3,2), (11,1), (53,1), (929,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (53,1)) p53 (primeCons (t := (929,1)) p929 primeNil))))) (by decide +kernel)
private theorem p10450207 : Nat.Prime 10450207 :=
  certify (a := 3) (fs := [(2,1), (3,2), (13,1), (17,1), (37,1), (71,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (17,1)) p17 (primeCons (t := (37,1)) p37 (primeCons (t := (71,1)) p71 primeNil)))))) (by decide +kernel)
private theorem p10505101 : Nat.Prime 10505101 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,2), (19,2), (97,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (19,2)) p19 (primeCons (t := (97,1)) p97 primeNil))))) (by decide +kernel)
private theorem p10818463 : Nat.Prime 10818463 :=
  certify (a := 3) (fs := [(2,1), (3,1), (1803077,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1803077,1)) p1803077 primeNil))) (by decide +kernel)
private theorem p10903801 : Nat.Prime 10903801 :=
  certify (a := 14) (fs := [(2,3), (3,1), (5,2), (17,1), (1069,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (1069,1)) p1069 primeNil))))) (by decide +kernel)
private theorem p11316881 : Nat.Prime 11316881 :=
  certify (a := 15) (fs := [(2,4), (5,1), (141461,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (141461,1)) p141461 primeNil))) (by decide +kernel)
private theorem p11503733 : Nat.Prime 11503733 :=
  certify (a := 2) (fs := [(2,2), (2875933,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (2875933,1)) p2875933 primeNil)) (by decide +kernel)
private theorem p11727679 : Nat.Prime 11727679 :=
  certify (a := 3) (fs := [(2,1), (3,1), (1954613,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1954613,1)) p1954613 primeNil))) (by decide +kernel)
private theorem p11740997 : Nat.Prime 11740997 :=
  certify (a := 2) (fs := [(2,2), (2935249,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (2935249,1)) p2935249 primeNil)) (by decide +kernel)
private theorem p12387709 : Nat.Prime 12387709 :=
  certify (a := 2) (fs := [(2,2), (3,3), (23,1), (4987,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (23,1)) p23 (primeCons (t := (4987,1)) p4987 primeNil)))) (by decide +kernel)
private theorem p13273147 : Nat.Prime 13273147 :=
  certify (a := 17) (fs := [(2,1), (3,5), (31,1), (881,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (881,1)) p881 primeNil)))) (by decide +kernel)
private theorem p13325171 : Nat.Prime 13325171 :=
  certify (a := 2) (fs := [(2,1), (5,1), (1332517,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1332517,1)) p1332517 primeNil))) (by decide +kernel)
private theorem p14362937 : Nat.Prime 14362937 :=
  certify (a := 3) (fs := [(2,3), (7,1), (19,1), (13499,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (19,1)) p19 (primeCons (t := (13499,1)) p13499 primeNil)))) (by decide +kernel)
private theorem p14430001 : Nat.Prime 14430001 :=
  certify (a := 17) (fs := [(2,4), (3,1), (5,4), (13,1), (37,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,4)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (37,1)) p37 primeNil))))) (by decide +kernel)
private theorem p14792257 : Nat.Prime 14792257 :=
  certify (a := 10) (fs := [(2,6), (3,2), (61,1), (421,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (61,1)) p61 (primeCons (t := (421,1)) p421 primeNil)))) (by decide +kernel)
private theorem p15096083 : Nat.Prime 15096083 :=
  certify (a := 2) (fs := [(2,1), (163,1), (46307,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (163,1)) p163 (primeCons (t := (46307,1)) p46307 primeNil))) (by decide +kernel)
private theorem p15715697 : Nat.Prime 15715697 :=
  certify (a := 3) (fs := [(2,4), (982231,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (982231,1)) p982231 primeNil)) (by decide +kernel)
private theorem p15963631 : Nat.Prime 15963631 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (29,1), (59,1), (311,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (29,1)) p29 (primeCons (t := (59,1)) p59 (primeCons (t := (311,1)) p311 primeNil)))))) (by decide +kernel)
private theorem p16495183 : Nat.Prime 16495183 :=
  certify (a := 3) (fs := [(2,1), (3,2), (11,1), (227,1), (367,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (227,1)) p227 (primeCons (t := (367,1)) p367 primeNil))))) (by decide +kernel)
private theorem p16536383 : Nat.Prime 16536383 :=
  certify (a := 5) (fs := [(2,1), (251,1), (32941,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (251,1)) p251 (primeCons (t := (32941,1)) p32941 primeNil))) (by decide +kernel)
private theorem p17051063 : Nat.Prime 17051063 :=
  certify (a := 5) (fs := [(2,1), (7,1), (1217933,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (1217933,1)) p1217933 primeNil))) (by decide +kernel)
private theorem p17312693 : Nat.Prime 17312693 :=
  certify (a := 2) (fs := [(2,2), (79,1), (54787,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (79,1)) p79 (primeCons (t := (54787,1)) p54787 primeNil))) (by decide +kernel)
private theorem p17694427 : Nat.Prime 17694427 :=
  certify (a := 2) (fs := [(2,1), (3,1), (919,1), (3209,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (919,1)) p919 (primeCons (t := (3209,1)) p3209 primeNil)))) (by decide +kernel)
private theorem p17770451 : Nat.Prime 17770451 :=
  certify (a := 2) (fs := [(2,1), (5,2), (293,1), (1213,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (293,1)) p293 (primeCons (t := (1213,1)) p1213 primeNil)))) (by decide +kernel)
private theorem p17975033 : Nat.Prime 17975033 :=
  certify (a := 3) (fs := [(2,3), (43,1), (52253,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (43,1)) p43 (primeCons (t := (52253,1)) p52253 primeNil))) (by decide +kernel)
private theorem p18488233 : Nat.Prime 18488233 :=
  certify (a := 5) (fs := [(2,3), (3,2), (7,1), (36683,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (36683,1)) p36683 primeNil)))) (by decide +kernel)
private theorem p20320579 : Nat.Prime 20320579 :=
  certify (a := 2) (fs := [(2,1), (3,3), (376307,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (376307,1)) p376307 primeNil))) (by decide +kernel)
private theorem p20763541 : Nat.Prime 20763541 :=
  certify (a := 6) (fs := [(2,2), (3,4), (5,1), (7,1), (1831,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (1831,1)) p1831 primeNil))))) (by decide +kernel)
private theorem p21436027 : Nat.Prime 21436027 :=
  certify (a := 2) (fs := [(2,1), (3,1), (509,1), (7019,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (509,1)) p509 (primeCons (t := (7019,1)) p7019 primeNil)))) (by decide +kernel)
private theorem p22734737 : Nat.Prime 22734737 :=
  certify (a := 3) (fs := [(2,4), (1420921,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (1420921,1)) p1420921 primeNil)) (by decide +kernel)
private theorem p23381297 : Nat.Prime 23381297 :=
  certify (a := 3) (fs := [(2,4), (173,1), (8447,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (173,1)) p173 (primeCons (t := (8447,1)) p8447 primeNil))) (by decide +kernel)
private theorem p25462267 : Nat.Prime 25462267 :=
  certify (a := 2) (fs := [(2,1), (3,1), (4243711,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (4243711,1)) p4243711 primeNil))) (by decide +kernel)
private theorem p25640543 : Nat.Prime 25640543 :=
  certify (a := 5) (fs := [(2,1), (269,1), (47659,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (269,1)) p269 (primeCons (t := (47659,1)) p47659 primeNil))) (by decide +kernel)
private theorem p29246797 : Nat.Prime 29246797 :=
  certify (a := 2) (fs := [(2,2), (3,2), (241,1), (3371,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (241,1)) p241 (primeCons (t := (3371,1)) p3371 primeNil)))) (by decide +kernel)
private theorem p29701853 : Nat.Prime 29701853 :=
  certify (a := 2) (fs := [(2,2), (7425463,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7425463,1)) p7425463 primeNil)) (by decide +kernel)
private theorem p31077271 : Nat.Prime 31077271 :=
  certify (a := 3) (fs := [(2,1), (3,7), (5,1), (7,2), (29,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,7)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,2)) p7 (primeCons (t := (29,1)) p29 primeNil))))) (by decide +kernel)
private theorem p31806601 : Nat.Prime 31806601 :=
  certify (a := 19) (fs := [(2,3), (3,1), (5,2), (7,1), (7573,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (7573,1)) p7573 primeNil))))) (by decide +kernel)
private theorem p33269267 : Nat.Prime 33269267 :=
  certify (a := 2) (fs := [(2,1), (19,1), (53,1), (16519,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (53,1)) p53 (primeCons (t := (16519,1)) p16519 primeNil)))) (by decide +kernel)
private theorem p33467117 : Nat.Prime 33467117 :=
  certify (a := 2) (fs := [(2,2), (23,1), (363773,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (23,1)) p23 (primeCons (t := (363773,1)) p363773 primeNil))) (by decide +kernel)
private theorem p34625387 : Nat.Prime 34625387 :=
  certify (a := 2) (fs := [(2,1), (17312693,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (17312693,1)) p17312693 primeNil)) (by decide +kernel)
private theorem p37386071 : Nat.Prime 37386071 :=
  certify (a := 7) (fs := [(2,1), (5,1), (3738607,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (3738607,1)) p3738607 primeNil))) (by decide +kernel)
private theorem p38611511 : Nat.Prime 38611511 :=
  certify (a := 7) (fs := [(2,1), (5,1), (7,3), (11257,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,3)) p7 (primeCons (t := (11257,1)) p11257 primeNil)))) (by decide +kernel)
private theorem p39007711 : Nat.Prime 39007711 :=
  certify (a := 7) (fs := [(2,1), (3,3), (5,1), (7,1), (20639,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (20639,1)) p20639 primeNil))))) (by decide +kernel)
private theorem p39975553 : Nat.Prime 39975553 :=
  certify (a := 5) (fs := [(2,7), (3,3), (43,1), (269,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (43,1)) p43 (primeCons (t := (269,1)) p269 primeNil)))) (by decide +kernel)
private theorem p40873897 : Nat.Prime 40873897 :=
  certify (a := 15) (fs := [(2,3), (3,4), (7,1), (9011,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (9011,1)) p9011 primeNil)))) (by decide +kernel)
private theorem p41513089 : Nat.Prime 41513089 :=
  certify (a := 11) (fs := [(2,7), (3,1), (108107,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (108107,1)) p108107 primeNil))) (by decide +kernel)
private theorem p43578959 : Nat.Prime 43578959 :=
  certify (a := 7) (fs := [(2,1), (607,1), (35897,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (607,1)) p607 (primeCons (t := (35897,1)) p35897 primeNil))) (by decide +kernel)
private theorem p45441197 : Nat.Prime 45441197 :=
  certify (a := 2) (fs := [(2,2), (43,1), (349,1), (757,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (43,1)) p43 (primeCons (t := (349,1)) p349 (primeCons (t := (757,1)) p757 primeNil)))) (by decide +kernel)
private theorem p46349827 : Nat.Prime 46349827 :=
  certify (a := 2) (fs := [(2,1), (3,1), (37,1), (281,1), (743,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (37,1)) p37 (primeCons (t := (281,1)) p281 (primeCons (t := (743,1)) p743 primeNil))))) (by decide +kernel)
private theorem p47758537 : Nat.Prime 47758537 :=
  certify (a := 10) (fs := [(2,3), (3,2), (7,2), (13537,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (13537,1)) p13537 primeNil)))) (by decide +kernel)
private theorem p48706451 : Nat.Prime 48706451 :=
  certify (a := 6) (fs := [(2,1), (5,2), (13,1), (74933,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (74933,1)) p74933 primeNil)))) (by decide +kernel)
private theorem p51532357 : Nat.Prime 51532357 :=
  certify (a := 5) (fs := [(2,2), (3,1), (4294363,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (4294363,1)) p4294363 primeNil))) (by decide +kernel)
private theorem p51749069 : Nat.Prime 51749069 :=
  certify (a := 2) (fs := [(2,2), (7,1), (47,1), (39323,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (47,1)) p47 (primeCons (t := (39323,1)) p39323 primeNil)))) (by decide +kernel)
private theorem p58386179 : Nat.Prime 58386179 :=
  certify (a := 2) (fs := [(2,1), (53,1), (550813,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (53,1)) p53 (primeCons (t := (550813,1)) p550813 primeNil))) (by decide +kernel)
private theorem p58706917 : Nat.Prime 58706917 :=
  certify (a := 2) (fs := [(2,2), (3,1), (17,1), (41,1), (7019,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (41,1)) p41 (primeCons (t := (7019,1)) p7019 primeNil))))) (by decide +kernel)
private theorem p62290633 : Nat.Prime 62290633 :=
  certify (a := 7) (fs := [(2,3), (3,1), (257,1), (10099,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (257,1)) p257 (primeCons (t := (10099,1)) p10099 primeNil)))) (by decide +kernel)
private theorem p65805307 : Nat.Prime 65805307 :=
  certify (a := 2) (fs := [(2,1), (3,1), (7,1), (1566793,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (1566793,1)) p1566793 primeNil)))) (by decide +kernel)
private theorem p67824391 : Nat.Prime 67824391 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,1), (17,1), (132989,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (132989,1)) p132989 primeNil))))) (by decide +kernel)
private theorem p68204249 : Nat.Prime 68204249 :=
  certify (a := 3) (fs := [(2,3), (7,1), (1217933,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (1217933,1)) p1217933 primeNil))) (by decide +kernel)
private theorem p77223023 : Nat.Prime 77223023 :=
  certify (a := 5) (fs := [(2,1), (38611511,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (38611511,1)) p38611511 primeNil)) (by decide +kernel)
private theorem p81785839 : Nat.Prime 81785839 :=
  certify (a := 3) (fs := [(2,1), (3,1), (23,1), (89,1), (6659,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (23,1)) p23 (primeCons (t := (89,1)) p89 (primeCons (t := (6659,1)) p6659 primeNil))))) (by decide +kernel)
private theorem p87740407 : Nat.Prime 87740407 :=
  certify (a := 5) (fs := [(2,1), (3,2), (13,2), (28843,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (28843,1)) p28843 primeNil)))) (by decide +kernel)
private theorem p99841169 : Nat.Prime 99841169 :=
  certify (a := 6) (fs := [(2,4), (7,1), (891439,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (891439,1)) p891439 primeNil))) (by decide +kernel)
private theorem p105172943 : Nat.Prime 105172943 :=
  certify (a := 5) (fs := [(2,1), (7,1), (19,1), (113,1), (3499,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (19,1)) p19 (primeCons (t := (113,1)) p113 (primeCons (t := (3499,1)) p3499 primeNil))))) (by decide +kernel)
private theorem p105865687 : Nat.Prime 105865687 :=
  certify (a := 6) (fs := [(2,1), (3,2), (71,1), (82837,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (71,1)) p71 (primeCons (t := (82837,1)) p82837 primeNil)))) (by decide +kernel)
private theorem p108184631 : Nat.Prime 108184631 :=
  certify (a := 14) (fs := [(2,1), (5,1), (10818463,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (10818463,1)) p10818463 primeNil))) (by decide +kernel)
private theorem p116540843 : Nat.Prime 116540843 :=
  certify (a := 2) (fs := [(2,1), (11,1), (31,1), (170881,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (31,1)) p31 (primeCons (t := (170881,1)) p170881 primeNil)))) (by decide +kernel)
private theorem p119926691 : Nat.Prime 119926691 :=
  certify (a := 6) (fs := [(2,1), (5,1), (13,1), (922513,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (922513,1)) p922513 primeNil)))) (by decide +kernel)
private theorem p130626347 : Nat.Prime 130626347 :=
  certify (a := 2) (fs := [(2,1), (43,1), (73,1), (20807,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (43,1)) p43 (primeCons (t := (73,1)) p73 (primeCons (t := (20807,1)) p20807 primeNil)))) (by decide +kernel)
private theorem p131452663 : Nat.Prime 131452663 :=
  certify (a := 3) (fs := [(2,1), (3,1), (11,1), (1991707,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (1991707,1)) p1991707 primeNil)))) (by decide +kernel)
private theorem p146933173 : Nat.Prime 146933173 :=
  certify (a := 2) (fs := [(2,2), (3,2), (53,2), (1453,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (53,2)) p53 (primeCons (t := (1453,1)) p1453 primeNil)))) (by decide +kernel)
private theorem p149658737 : Nat.Prime 149658737 :=
  certify (a := 3) (fs := [(2,4), (9353671,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (9353671,1)) p9353671 primeNil)) (by decide +kernel)
private theorem p152821243 : Nat.Prime 152821243 :=
  certify (a := 3) (fs := [(2,1), (3,5), (7,1), (29,1), (1549,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 (primeCons (t := (1549,1)) p1549 primeNil))))) (by decide +kernel)
private theorem p167483843 : Nat.Prime 167483843 :=
  certify (a := 2) (fs := [(2,1), (47,1), (1781743,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (47,1)) p47 (primeCons (t := (1781743,1)) p1781743 primeNil))) (by decide +kernel)
private theorem p179301931 : Nat.Prime 179301931 :=
  certify (a := 7) (fs := [(2,1), (3,1), (5,1), (151,1), (39581,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (151,1)) p151 (primeCons (t := (39581,1)) p39581 primeNil))))) (by decide +kernel)
private theorem p186871907 : Nat.Prime 186871907 :=
  certify (a := 2) (fs := [(2,1), (13,1), (31,1), (47,1), (4933,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (31,1)) p31 (primeCons (t := (47,1)) p47 (primeCons (t := (4933,1)) p4933 primeNil))))) (by decide +kernel)
private theorem p193165099 : Nat.Prime 193165099 :=
  certify (a := 26) (fs := [(2,1), (3,1), (7,1), (4599169,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (4599169,1)) p4599169 primeNil)))) (by decide +kernel)
private theorem p193876169 : Nat.Prime 193876169 :=
  certify (a := 3) (fs := [(2,3), (127,1), (190823,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (127,1)) p127 (primeCons (t := (190823,1)) p190823 primeNil))) (by decide +kernel)
private theorem p204612757 : Nat.Prime 204612757 :=
  certify (a := 2) (fs := [(2,2), (3,1), (17051063,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17051063,1)) p17051063 primeNil))) (by decide +kernel)
private theorem p210345887 : Nat.Prime 210345887 :=
  certify (a := 5) (fs := [(2,1), (105172943,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (105172943,1)) p105172943 primeNil)) (by decide +kernel)
private theorem p213467269 : Nat.Prime 213467269 :=
  certify (a := 2) (fs := [(2,2), (3,1), (7,1), (433,1), (5869,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (433,1)) p433 (primeCons (t := (5869,1)) p5869 primeNil))))) (by decide +kernel)
private theorem p232744417 : Nat.Prime 232744417 :=
  certify (a := 7) (fs := [(2,5), (3,1), (17,2), (8389,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,2)) p17 (primeCons (t := (8389,1)) p8389 primeNil)))) (by decide +kernel)
private theorem p243160717 : Nat.Prime 243160717 :=
  certify (a := 2) (fs := [(2,2), (3,1), (647,1), (31319,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (647,1)) p647 (primeCons (t := (31319,1)) p31319 primeNil)))) (by decide +kernel)
private theorem p249437593 : Nat.Prime 249437593 :=
  certify (a := 5) (fs := [(2,3), (3,2), (3464411,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (3464411,1)) p3464411 primeNil))) (by decide +kernel)
private theorem p258948449 : Nat.Prime 258948449 :=
  certify (a := 3) (fs := [(2,5), (11,1), (735649,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (735649,1)) p735649 primeNil))) (by decide +kernel)
private theorem p260609203 : Nat.Prime 260609203 :=
  certify (a := 5) (fs := [(2,1), (3,2), (7,1), (41,1), (61,1), (827,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (41,1)) p41 (primeCons (t := (61,1)) p61 (primeCons (t := (827,1)) p827 primeNil)))))) (by decide +kernel)
private theorem p263221229 : Nat.Prime 263221229 :=
  certify (a := 2) (fs := [(2,2), (65805307,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (65805307,1)) p65805307 primeNil)) (by decide +kernel)
private theorem p286870261 : Nat.Prime 286870261 :=
  certify (a := 2) (fs := [(2,2), (3,1), (5,1), (23,1), (207877,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 (primeCons (t := (207877,1)) p207877 primeNil))))) (by decide +kernel)
private theorem p294958711 : Nat.Prime 294958711 :=
  certify (a := 6) (fs := [(2,1), (3,2), (5,1), (29,1), (113011,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (29,1)) p29 (primeCons (t := (113011,1)) p113011 primeNil))))) (by decide +kernel)
private theorem p338709451 : Nat.Prime 338709451 :=
  certify (a := 2) (fs := [(2,1), (3,1), (5,2), (97,1), (23279,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (97,1)) p97 (primeCons (t := (23279,1)) p23279 primeNil))))) (by decide +kernel)
private theorem p359780077 : Nat.Prime 359780077 :=
  certify (a := 2) (fs := [(2,2), (3,3), (23,1), (144839,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (23,1)) p23 (primeCons (t := (144839,1)) p144839 primeNil)))) (by decide +kernel)
private theorem p405195943 : Nat.Prime 405195943 :=
  certify (a := 5) (fs := [(2,1), (3,1), (577,1), (117041,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (577,1)) p577 (primeCons (t := (117041,1)) p117041 primeNil)))) (by decide +kernel)
private theorem p415999307 : Nat.Prime 415999307 :=
  certify (a := 2) (fs := [(2,1), (79,1), (2632907,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (79,1)) p79 (primeCons (t := (2632907,1)) p2632907 primeNil))) (by decide +kernel)
private theorem p426122407 : Nat.Prime 426122407 :=
  certify (a := 3) (fs := [(2,1), (3,2), (4799,1), (4933,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (4799,1)) p4799 (primeCons (t := (4933,1)) p4933 primeNil)))) (by decide +kernel)
private theorem p430075033 : Nat.Prime 430075033 :=
  certify (a := 13) (fs := [(2,3), (3,1), (19,1), (443,1), (2129,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (443,1)) p443 (primeCons (t := (2129,1)) p2129 primeNil))))) (by decide +kernel)
private theorem p450062269 : Nat.Prime 450062269 :=
  certify (a := 6) (fs := [(2,2), (3,1), (173,1), (431,1), (503,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (173,1)) p173 (primeCons (t := (431,1)) p431 (primeCons (t := (503,1)) p503 primeNil))))) (by decide +kernel)
private theorem p454383437 : Nat.Prime 454383437 :=
  certify (a := 2) (fs := [(2,2), (13,1), (211,1), (41413,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (211,1)) p211 (primeCons (t := (41413,1)) p41413 primeNil)))) (by decide +kernel)
private theorem p480810433 : Nat.Prime 480810433 :=
  certify (a := 5) (fs := [(2,6), (3,1), (79,1), (31699,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (79,1)) p79 (primeCons (t := (31699,1)) p31699 primeNil)))) (by decide +kernel)
private theorem p560615723 : Nat.Prime 560615723 :=
  certify (a := 2) (fs := [(2,1), (8623,1), (32507,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (8623,1)) p8623 (primeCons (t := (32507,1)) p32507 primeNil))) (by decide +kernel)
private theorem p566363249 : Nat.Prime 566363249 :=
  certify (a := 3) (fs := [(2,4), (11,2), (19,1), (89,1), (173,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (11,2)) p11 (primeCons (t := (19,1)) p19 (primeCons (t := (89,1)) p89 (primeCons (t := (173,1)) p173 primeNil))))) (by decide +kernel)
private theorem p613838293 : Nat.Prime 613838293 :=
  certify (a := 2) (fs := [(2,2), (3,1), (2341,1), (21851,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2341,1)) p2341 (primeCons (t := (21851,1)) p21851 primeNil)))) (by decide +kernel)
private theorem p614028733 : Nat.Prime 614028733 :=
  certify (a := 5) (fs := [(2,2), (3,1), (71,1), (103,1), (6997,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (71,1)) p71 (primeCons (t := (103,1)) p103 (primeCons (t := (6997,1)) p6997 primeNil))))) (by decide +kernel)
private theorem p656264201 : Nat.Prime 656264201 :=
  certify (a := 3) (fs := [(2,3), (5,2), (29,1), (113149,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (29,1)) p29 (primeCons (t := (113149,1)) p113149 primeNil)))) (by decide +kernel)
private theorem p678243911 : Nat.Prime 678243911 :=
  certify (a := 7) (fs := [(2,1), (5,1), (67824391,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (67824391,1)) p67824391 primeNil))) (by decide +kernel)
private theorem p684583219 : Nat.Prime 684583219 :=
  certify (a := 3) (fs := [(2,1), (3,3), (11,1), (107,1), (10771,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (107,1)) p107 (primeCons (t := (10771,1)) p10771 primeNil))))) (by decide +kernel)
private theorem p686217347 : Nat.Prime 686217347 :=
  certify (a := 2) (fs := [(2,1), (6737,1), (50929,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (6737,1)) p6737 (primeCons (t := (50929,1)) p50929 primeNil))) (by decide +kernel)
private theorem p789663709 : Nat.Prime 789663709 :=
  certify (a := 2) (fs := [(2,2), (3,3), (7311701,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7311701,1)) p7311701 primeNil))) (by decide +kernel)
private theorem p808576739 : Nat.Prime 808576739 :=
  certify (a := 2) (fs := [(2,1), (271,1), (1491839,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (271,1)) p271 (primeCons (t := (1491839,1)) p1491839 primeNil))) (by decide +kernel)
private theorem p876716119 : Nat.Prime 876716119 :=
  certify (a := 3) (fs := [(2,1), (3,2), (48706451,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (48706451,1)) p48706451 primeNil))) (by decide +kernel)
private theorem p890584829 : Nat.Prime 890584829 :=
  certify (a := 2) (fs := [(2,2), (7,1), (31806601,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (31806601,1)) p31806601 primeNil))) (by decide +kernel)
private theorem p907969649 : Nat.Prime 907969649 :=
  certify (a := 3) (fs := [(2,4), (167,1), (419,1), (811,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (167,1)) p167 (primeCons (t := (419,1)) p419 (primeCons (t := (811,1)) p811 primeNil)))) (by decide +kernel)
private theorem p995763047 : Nat.Prime 995763047 :=
  certify (a := 5) (fs := [(2,1), (53,1), (9393991,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (53,1)) p53 (primeCons (t := (9393991,1)) p9393991 primeNil))) (by decide +kernel)
private theorem p1079340313 : Nat.Prime 1079340313 :=
  certify (a := 5) (fs := [(2,3), (3,1), (617,1), (72889,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (617,1)) p617 (primeCons (t := (72889,1)) p72889 primeNil)))) (by decide +kernel)
private theorem p1100483441 : Nat.Prime 1100483441 :=
  certify (a := 3) (fs := [(2,4), (5,1), (7,1), (17,1), (115597,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (115597,1)) p115597 primeNil))))) (by decide +kernel)
private theorem p1367230619 : Nat.Prime 1367230619 :=
  certify (a := 2) (fs := [(2,1), (13,2), (113,1), (35797,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,2)) p13 (primeCons (t := (113,1)) p113 (primeCons (t := (35797,1)) p35797 primeNil)))) (by decide +kernel)
private theorem p1577431957 : Nat.Prime 1577431957 :=
  certify (a := 2) (fs := [(2,2), (3,1), (131452663,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (131452663,1)) p131452663 primeNil))) (by decide +kernel)
private theorem p1681847191 : Nat.Prime 1681847191 :=
  certify (a := 3) (fs := [(2,1), (3,2), (5,1), (673,1), (27767,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (673,1)) p673 (primeCons (t := (27767,1)) p27767 primeNil))))) (by decide +kernel)
private theorem p1773523649 : Nat.Prime 1773523649 :=
  certify (a := 3) (fs := [(2,6), (13,1), (43,1), (89,1), (557,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (43,1)) p43 (primeCons (t := (89,1)) p89 (primeCons (t := (557,1)) p557 primeNil))))) (by decide +kernel)
private theorem p1841514887 : Nat.Prime 1841514887 :=
  certify (a := 5) (fs := [(2,1), (31,1), (29701853,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (29701853,1)) p29701853 primeNil))) (by decide +kernel)
private theorem p1912342391 : Nat.Prime 1912342391 :=
  certify (a := 11) (fs := [(2,1), (5,1), (7,1), (97,1), (281641,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (97,1)) p97 (primeCons (t := (281641,1)) p281641 primeNil))))) (by decide +kernel)
private theorem p2132598131 : Nat.Prime 2132598131 :=
  certify (a := 2) (fs := [(2,1), (5,1), (13,1), (1669,1), (9829,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (1669,1)) p1669 (primeCons (t := (9829,1)) p9829 primeNil))))) (by decide +kernel)
private theorem p2368991137 : Nat.Prime 2368991137 :=
  certify (a := 5) (fs := [(2,5), (3,1), (19,1), (1298789,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (1298789,1)) p1298789 primeNil)))) (by decide +kernel)
private theorem p2391880663 : Nat.Prime 2391880663 :=
  certify (a := 3) (fs := [(2,1), (3,2), (127,1), (367,1), (2851,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (127,1)) p127 (primeCons (t := (367,1)) p367 (primeCons (t := (2851,1)) p2851 primeNil))))) (by decide +kernel)
private theorem p2993891707 : Nat.Prime 2993891707 :=
  certify (a := 2) (fs := [(2,1), (3,5), (13,1), (473867,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (473867,1)) p473867 primeNil)))) (by decide +kernel)
private theorem p3185555281 : Nat.Prime 3185555281 :=
  certify (a := 7) (fs := [(2,4), (3,1), (5,1), (13273147,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (13273147,1)) p13273147 primeNil)))) (by decide +kernel)
private theorem p3217934557 : Nat.Prime 3217934557 :=
  certify (a := 5) (fs := [(2,2), (3,2), (17,1), (5258063,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (5258063,1)) p5258063 primeNil)))) (by decide +kernel)
private theorem p3238020943 : Nat.Prime 3238020943 :=
  certify (a := 3) (fs := [(2,1), (3,1), (13,1), (41513089,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (41513089,1)) p41513089 primeNil)))) (by decide +kernel)
private theorem p4139925521 : Nat.Prime 4139925521 :=
  certify (a := 3) (fs := [(2,4), (5,1), (51749069,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (51749069,1)) p51749069 primeNil))) (by decide +kernel)
private theorem p4688303033 : Nat.Prime 4688303033 :=
  certify (a := 5) (fs := [(2,3), (7,1), (79,1), (1059743,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (79,1)) p79 (primeCons (t := (1059743,1)) p1059743 primeNil)))) (by decide +kernel)
private theorem p4865343667 : Nat.Prime 4865343667 :=
  certify (a := 2) (fs := [(2,1), (3,1), (3931,1), (206281,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3931,1)) p3931 (primeCons (t := (206281,1)) p206281 primeNil)))) (by decide +kernel)
private theorem p4968001327 : Nat.Prime 4968001327 :=
  certify (a := 3) (fs := [(2,1), (3,1), (19,1), (43578959,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (43578959,1)) p43578959 primeNil)))) (by decide +kernel)
private theorem p5045541577 : Nat.Prime 5045541577 :=
  certify (a := 5) (fs := [(2,3), (3,1), (1093,1), (192343,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1093,1)) p1093 (primeCons (t := (192343,1)) p192343 primeNil)))) (by decide +kernel)
private theorem p5524544681 : Nat.Prime 5524544681 :=
  certify (a := 3) (fs := [(2,3), (5,1), (1481,1), (93257,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1481,1)) p1481 (primeCons (t := (93257,1)) p93257 primeNil)))) (by decide +kernel)
private theorem p5655442987 : Nat.Prime 5655442987 :=
  certify (a := 2) (fs := [(2,1), (3,2), (19,1), (16536383,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (16536383,1)) p16536383 primeNil)))) (by decide +kernel)
private theorem p5787386113 : Nat.Prime 5787386113 :=
  certify (a := 15) (fs := [(2,8), (3,1), (7535659,1)]) (by decide) (primeCons (t := (2,8)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7535659,1)) p7535659 primeNil))) (by decide +kernel)
private theorem p6089734789 : Nat.Prime 6089734789 :=
  certify (a := 7) (fs := [(2,2), (3,1), (67,1), (1291,1), (5867,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (67,1)) p67 (primeCons (t := (1291,1)) p1291 (primeCons (t := (5867,1)) p5867 primeNil))))) (by decide +kernel)
private theorem p6121264481 : Nat.Prime 6121264481 :=
  certify (a := 6) (fs := [(2,5), (5,1), (853,1), (44851,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (853,1)) p853 (primeCons (t := (44851,1)) p44851 primeNil)))) (by decide +kernel)
private theorem p6808500077 : Nat.Prime 6808500077 :=
  certify (a := 3) (fs := [(2,2), (7,1), (243160717,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (243160717,1)) p243160717 primeNil))) (by decide +kernel)
private theorem p7106973469 : Nat.Prime 7106973469 :=
  certify (a := 2) (fs := [(2,2), (3,1), (7,1), (37,1), (2286671,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (37,1)) p37 (primeCons (t := (2286671,1)) p2286671 primeNil))))) (by decide +kernel)
private theorem p7884384653 : Nat.Prime 7884384653 :=
  certify (a := 2) (fs := [(2,2), (97,1), (20320579,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (97,1)) p97 (primeCons (t := (20320579,1)) p20320579 primeNil))) (by decide +kernel)
private theorem p7935036883 : Nat.Prime 7935036883 :=
  certify (a := 3) (fs := [(2,1), (3,1), (83,1), (827,1), (19267,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 (primeCons (t := (827,1)) p827 (primeCons (t := (19267,1)) p19267 primeNil))))) (by decide +kernel)
private theorem p9714062893 : Nat.Prime 9714062893 :=
  certify (a := 2) (fs := [(2,2), (3,1), (19,1), (1831,1), (23269,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (1831,1)) p1831 (primeCons (t := (23269,1)) p23269 primeNil))))) (by decide +kernel)
private theorem p9933775697 : Nat.Prime 9933775697 :=
  certify (a := 3) (fs := [(2,4), (13,1), (47758537,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (47758537,1)) p47758537 primeNil))) (by decide +kernel)
private theorem p10928320757 : Nat.Prime 10928320757 :=
  certify (a := 2) (fs := [(2,2), (31,1), (3823,1), (23053,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (3823,1)) p3823 (primeCons (t := (23053,1)) p23053 primeNil)))) (by decide +kernel)
private theorem p12240737263 : Nat.Prime 12240737263 :=
  certify (a := 5) (fs := [(2,1), (3,2), (13,2), (139,1), (28949,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (139,1)) p139 (primeCons (t := (28949,1)) p28949 primeNil))))) (by decide +kernel)
private theorem p12737603129 : Nat.Prime 12737603129 :=
  certify (a := 3) (fs := [(2,3), (37,2), (1163039,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (37,2)) p37 (primeCons (t := (1163039,1)) p1163039 primeNil))) (by decide +kernel)
private theorem p14971401187 : Nat.Prime 14971401187 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (17,1), (397,1), (52817,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (397,1)) p397 (primeCons (t := (52817,1)) p52817 primeNil)))))) (by decide +kernel)
private theorem p15136624739 : Nat.Prime 15136624739 :=
  certify (a := 2) (fs := [(2,1), (211,1), (421,1), (85199,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (211,1)) p211 (primeCons (t := (421,1)) p421 (primeCons (t := (85199,1)) p85199 primeNil)))) (by decide +kernel)
private theorem p16366256891 : Nat.Prime 16366256891 :=
  certify (a := 2) (fs := [(2,1), (5,1), (499,1), (3279811,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (499,1)) p499 (primeCons (t := (3279811,1)) p3279811 primeNil)))) (by decide +kernel)
private theorem p16573634053 : Nat.Prime 16573634053 :=
  certify (a := 5) (fs := [(2,2), (3,1), (2273,1), (607627,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2273,1)) p2273 (primeCons (t := (607627,1)) p607627 primeNil)))) (by decide +kernel)
private theorem p21320920421 : Nat.Prime 21320920421 :=
  certify (a := 3) (fs := [(2,2), (5,1), (23,1), (46349827,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 (primeCons (t := (46349827,1)) p46349827 primeNil)))) (by decide +kernel)
private theorem p22158941759 : Nat.Prime 22158941759 :=
  certify (a := 11) (fs := [(2,1), (67,1), (167,1), (990211,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (67,1)) p67 (primeCons (t := (167,1)) p167 (primeCons (t := (990211,1)) p990211 primeNil)))) (by decide +kernel)
private theorem p24919982957 : Nat.Prime 24919982957 :=
  certify (a := 2) (fs := [(2,2), (11,1), (566363249,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (566363249,1)) p566363249 primeNil))) (by decide +kernel)
private theorem p26469941357 : Nat.Prime 26469941357 :=
  certify (a := 2) (fs := [(2,2), (31,1), (213467269,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (213467269,1)) p213467269 primeNil))) (by decide +kernel)
private theorem p27347032049 : Nat.Prime 27347032049 :=
  certify (a := 3) (fs := [(2,4), (7,1), (17,1), (14362937,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (14362937,1)) p14362937 primeNil)))) (by decide +kernel)
private theorem p29142188683 : Nat.Prime 29142188683 :=
  certify (a := 2) (fs := [(2,1), (3,1), (29,1), (167483843,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 (primeCons (t := (167483843,1)) p167483843 primeNil)))) (by decide +kernel)
private theorem p32431478939 : Nat.Prime 32431478939 :=
  certify (a := 2) (fs := [(2,1), (107,1), (743,1), (203969,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (107,1)) p107 (primeCons (t := (743,1)) p743 (primeCons (t := (203969,1)) p203969 primeNil)))) (by decide +kernel)
private theorem p32950695079 : Nat.Prime 32950695079 :=
  certify (a := 3) (fs := [(2,1), (3,3), (7,1), (2677,1), (32563,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (2677,1)) p2677 (primeCons (t := (32563,1)) p32563 primeNil))))) (by decide +kernel)
private theorem p35565829609 : Nat.Prime 35565829609 :=
  certify (a := 11) (fs := [(2,3), (3,1), (17,1), (2677,1), (32563,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (2677,1)) p2677 (primeCons (t := (32563,1)) p32563 primeNil))))) (by decide +kernel)
private theorem p43007366489 : Nat.Prime 43007366489 :=
  certify (a := 3) (fs := [(2,3), (58169,1), (92419,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (58169,1)) p58169 (primeCons (t := (92419,1)) p92419 primeNil))) (by decide +kernel)
private theorem p43174863871 : Nat.Prime 43174863871 :=
  certify (a := 15) (fs := [(2,1), (3,1), (5,1), (89,1), (1321,1), (12241,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (89,1)) p89 (primeCons (t := (1321,1)) p1321 (primeCons (t := (12241,1)) p12241 primeNil)))))) (by decide +kernel)
private theorem p44468007253 : Nat.Prime 44468007253 :=
  certify (a := 5) (fs := [(2,2), (3,1), (5189,1), (714139,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5189,1)) p5189 (primeCons (t := (714139,1)) p714139 primeNil)))) (by decide +kernel)
private theorem p45409874221 : Nat.Prime 45409874221 :=
  certify (a := 7) (fs := [(2,2), (3,2), (5,1), (19,1), (2549,1), (5209,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 (primeCons (t := (2549,1)) p2549 (primeCons (t := (5209,1)) p5209 primeNil)))))) (by decide +kernel)
private theorem p49720902163 : Nat.Prime 49720902163 :=
  certify (a := 7) (fs := [(2,1), (3,1), (83,1), (99841169,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (83,1)) p83 (primeCons (t := (99841169,1)) p99841169 primeNil)))) (by decide +kernel)
private theorem p51086868023 : Nat.Prime 51086868023 :=
  certify (a := 5) (fs := [(2,1), (83,1), (5557,1), (55381,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (83,1)) p83 (primeCons (t := (5557,1)) p5557 (primeCons (t := (55381,1)) p55381 primeNil)))) (by decide +kernel)
private theorem p55079090113 : Nat.Prime 55079090113 :=
  certify (a := 7) (fs := [(2,6), (3,1), (286870261,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (286870261,1)) p286870261 primeNil))) (by decide +kernel)
private theorem p63962761267 : Nat.Prime 63962761267 :=
  certify (a := 2) (fs := [(2,1), (3,3), (101,1), (11727679,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (101,1)) p101 (primeCons (t := (11727679,1)) p11727679 primeNil)))) (by decide +kernel)
private theorem p65124502063 : Nat.Prime 65124502063 :=
  certify (a := 3) (fs := [(2,1), (3,1), (719,1), (15096083,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (719,1)) p719 (primeCons (t := (15096083,1)) p15096083 primeNil)))) (by decide +kernel)
private theorem p72713312701 : Nat.Prime 72713312701 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,2), (7,1), (34625387,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (34625387,1)) p34625387 primeNil))))) (by decide +kernel)
private theorem p85129135153 : Nat.Prime 85129135153 :=
  certify (a := 5) (fs := [(2,4), (3,1), (1773523649,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1773523649,1)) p1773523649 primeNil))) (by decide +kernel)
private theorem p87426566057 : Nat.Prime 87426566057 :=
  certify (a := 3) (fs := [(2,3), (10928320757,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (10928320757,1)) p10928320757 primeNil)) (by decide +kernel)
private theorem p95679840611 : Nat.Prime 95679840611 :=
  certify (a := 2) (fs := [(2,1), (5,1), (23,1), (415999307,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (23,1)) p23 (primeCons (t := (415999307,1)) p415999307 primeNil)))) (by decide +kernel)
private theorem p99423532447 : Nat.Prime 99423532447 :=
  certify (a := 3) (fs := [(2,1), (3,1), (7,1), (41,1), (5903,1), (9781,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (41,1)) p41 (primeCons (t := (5903,1)) p5903 (primeCons (t := (9781,1)) p9781 primeNil)))))) (by decide +kernel)
private theorem p102173736047 : Nat.Prime 102173736047 :=
  certify (a := 5) (fs := [(2,1), (51086868023,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (51086868023,1)) p51086868023 primeNil)) (by decide +kernel)
private theorem p112288762501 : Nat.Prime 112288762501 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,5), (2994367,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,5)) p5 (primeCons (t := (2994367,1)) p2994367 primeNil)))) (by decide +kernel)
private theorem p116141778901 : Nat.Prime 116141778901 :=
  certify (a := 6) (fs := [(2,2), (3,2), (5,2), (7,1), (79,1), (233357,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (79,1)) p79 (primeCons (t := (233357,1)) p233357 primeNil)))))) (by decide +kernel)
private theorem p125716546873 : Nat.Prime 125716546873 :=
  certify (a := 5) (fs := [(2,3), (3,2), (7,1), (249437593,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (249437593,1)) p249437593 primeNil)))) (by decide +kernel)
private theorem p136229622677 : Nat.Prime 136229622677 :=
  certify (a := 2) (fs := [(2,2), (7,1), (4865343667,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (4865343667,1)) p4865343667 primeNil))) (by decide +kernel)
private theorem p149162706499 : Nat.Prime 149162706499 :=
  certify (a := 7) (fs := [(2,1), (3,1), (13,1), (1912342391,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (1912342391,1)) p1912342391 primeNil)))) (by decide +kernel)
private theorem p157775910353 : Nat.Prime 157775910353 :=
  certify (a := 3) (fs := [(2,4), (39607,1), (248971,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (39607,1)) p39607 (primeCons (t := (248971,1)) p248971 primeNil))) (by decide +kernel)
private theorem p161873706431 : Nat.Prime 161873706431 :=
  certify (a := 23) (fs := [(2,1), (5,1), (1549,1), (10450207,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (1549,1)) p1549 (primeCons (t := (10450207,1)) p10450207 primeNil)))) (by decide +kernel)
private theorem p167622062497 : Nat.Prime 167622062497 :=
  certify (a := 10) (fs := [(2,5), (3,1), (7,1), (249437593,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (249437593,1)) p249437593 primeNil)))) (by decide +kernel)
private theorem p176955158069 : Nat.Prime 176955158069 :=
  certify (a := 2) (fs := [(2,2), (13,1), (19,1), (101,1), (107,1), (16573,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (19,1)) p19 (primeCons (t := (101,1)) p101 (primeCons (t := (107,1)) p107 (primeCons (t := (16573,1)) p16573 primeNil)))))) (by decide +kernel)
private theorem p191888283869 : Nat.Prime 191888283869 :=
  certify (a := 2) (fs := [(2,2), (47,1), (383,1), (2664967,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (47,1)) p47 (primeCons (t := (383,1)) p383 (primeCons (t := (2664967,1)) p2664967 primeNil)))) (by decide +kernel)
private theorem p196937594891 : Nat.Prime 196937594891 :=
  certify (a := 2) (fs := [(2,1), (5,1), (107,1), (1583,1), (116269,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (107,1)) p107 (primeCons (t := (1583,1)) p1583 (primeCons (t := (116269,1)) p116269 primeNil))))) (by decide +kernel)
private theorem p252934995179 : Nat.Prime 252934995179 :=
  certify (a := 2) (fs := [(2,1), (281,1), (450062269,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (281,1)) p281 (primeCons (t := (450062269,1)) p450062269 primeNil))) (by decide +kernel)
private theorem p262279698173 : Nat.Prime 262279698173 :=
  certify (a := 2) (fs := [(2,2), (560767,1), (116929,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (560767,1)) p560767 (primeCons (t := (116929,1)) p116929 primeNil))) (by decide +kernel)
private theorem p276943492823 : Nat.Prime 276943492823 :=
  certify (a := 5) (fs := [(2,1), (211,1), (656264201,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (211,1)) p211 (primeCons (t := (656264201,1)) p656264201 primeNil))) (by decide +kernel)
private theorem p377568100853 : Nat.Prime 377568100853 :=
  certify (a := 2) (fs := [(2,2), (19,1), (4968001327,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (4968001327,1)) p4968001327 primeNil))) (by decide +kernel)
private theorem p403194060839 : Nat.Prime 403194060839 :=
  certify (a := 11) (fs := [(2,1), (43,1), (4688303033,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (43,1)) p43 (primeCons (t := (4688303033,1)) p4688303033 primeNil))) (by decide +kernel)
private theorem p408688868051 : Nat.Prime 408688868051 :=
  certify (a := 2) (fs := [(2,1), (5,2), (17,1), (480810433,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (480810433,1)) p480810433 primeNil)))) (by decide +kernel)
private theorem p419916641789 : Nat.Prime 419916641789 :=
  certify (a := 2) (fs := [(2,2), (7,1), (67,1), (113,1), (131,1), (15121,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (67,1)) p67 (primeCons (t := (113,1)) p113 (primeCons (t := (131,1)) p131 (primeCons (t := (15121,1)) p15121 primeNil)))))) (by decide +kernel)
private theorem p447488119501 : Nat.Prime 447488119501 :=
  certify (a := 6) (fs := [(2,2), (3,1), (5,3), (37,1), (127,1), (63487,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,3)) p5 (primeCons (t := (37,1)) p37 (primeCons (t := (127,1)) p127 (primeCons (t := (63487,1)) p63487 primeNil)))))) (by decide +kernel)
private theorem p523720220509 : Nat.Prime 523720220509 :=
  certify (a := 2) (fs := [(2,2), (3,3), (19,1), (73,1), (3496223,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (73,1)) p73 (primeCons (t := (3496223,1)) p3496223 primeNil))))) (by decide +kernel)
private theorem p575664851609 : Nat.Prime 575664851609 :=
  certify (a := 15) (fs := [(2,3), (7,1), (11,1), (293,1), (3189491,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (11,1)) p11 (primeCons (t := (293,1)) p293 (primeCons (t := (3189491,1)) p3189491 primeNil))))) (by decide +kernel)
private theorem p597505937429 : Nat.Prime 597505937429 :=
  certify (a := 2) (fs := [(2,2), (17,1), (83,1), (105865687,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (83,1)) p83 (primeCons (t := (105865687,1)) p105865687 primeNil)))) (by decide +kernel)
private theorem p621397077797 : Nat.Prime 621397077797 :=
  certify (a := 2) (fs := [(2,2), (11,1), (23,1), (614028733,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (23,1)) p23 (primeCons (t := (614028733,1)) p614028733 primeNil)))) (by decide +kernel)
private theorem p738369865333 : Nat.Prime 738369865333 :=
  certify (a := 2) (fs := [(2,2), (3,2), (11,2), (967,1), (175291,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,2)) p11 (primeCons (t := (967,1)) p967 (primeCons (t := (175291,1)) p175291 primeNil))))) (by decide +kernel)
private theorem p786839094529 : Nat.Prime 786839094529 :=
  certify (a := 7) (fs := [(2,8), (3,1), (71,1), (14430001,1)]) (by decide) (primeCons (t := (2,8)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (71,1)) p71 (primeCons (t := (14430001,1)) p14430001 primeNil)))) (by decide +kernel)
private theorem p1104705916063 : Nat.Prime 1104705916063 :=
  certify (a := 5) (fs := [(2,1), (3,1), (7,1), (1033,1), (25462267,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (1033,1)) p1033 (primeCons (t := (25462267,1)) p25462267 primeNil))))) (by decide +kernel)
private theorem p1182959802433 : Nat.Prime 1182959802433 :=
  certify (a := 11) (fs := [(2,6), (3,3), (684583219,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (684583219,1)) p684583219 primeNil))) (by decide +kernel)
private theorem p1226066604179 : Nat.Prime 1226066604179 :=
  certify (a := 2) (fs := [(2,1), (13,1), (263,1), (179301931,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (263,1)) p263 (primeCons (t := (179301931,1)) p179301931 primeNil)))) (by decide +kernel)
private theorem p1245999147851 : Nat.Prime 1245999147851 :=
  certify (a := 2) (fs := [(2,1), (5,2), (24919982957,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (24919982957,1)) p24919982957 primeNil))) (by decide +kernel)
private theorem p1342464358519 : Nat.Prime 1342464358519 :=
  certify (a := 3) (fs := [(2,1), (3,2), (107,1), (11551,1), (60343,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (107,1)) p107 (primeCons (t := (11551,1)) p11551 (primeCons (t := (60343,1)) p60343 primeNil))))) (by decide +kernel)
private theorem p1612776243343 : Nat.Prime 1612776243343 :=
  certify (a := 11) (fs := [(2,1), (3,1), (11,1), (1381,1), (17694427,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (1381,1)) p1381 (primeCons (t := (17694427,1)) p17694427 primeNil))))) (by decide +kernel)
private theorem p1726994554841 : Nat.Prime 1726994554841 :=
  certify (a := 3) (fs := [(2,3), (5,1), (43174863871,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (43174863871,1)) p43174863871 primeNil))) (by decide +kernel)
private theorem p2360517283627 : Nat.Prime 2360517283627 :=
  certify (a := 3) (fs := [(2,1), (3,1), (43,1), (509,1), (17975033,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (43,1)) p43 (primeCons (t := (509,1)) p509 (primeCons (t := (17975033,1)) p17975033 primeNil))))) (by decide +kernel)
private theorem p2391556499081 : Nat.Prime 2391556499081 :=
  certify (a := 3) (fs := [(2,3), (5,1), (7,1), (97,1), (311,1), (283133,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (97,1)) p97 (primeCons (t := (311,1)) p311 (primeCons (t := (283133,1)) p283133 primeNil)))))) (by decide +kernel)
private theorem p2452169665129 : Nat.Prime 2452169665129 :=
  certify (a := 11) (fs := [(2,3), (3,1), (102173736047,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (102173736047,1)) p102173736047 primeNil))) (by decide +kernel)
private theorem p3597297709153 : Nat.Prime 3597297709153 :=
  certify (a := 13) (fs := [(2,5), (3,1), (7,1), (23,1), (232744417,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 (primeCons (t := (232744417,1)) p232744417 primeNil))))) (by decide +kernel)
private theorem p3646376594747 : Nat.Prime 3646376594747 :=
  certify (a := 2) (fs := [(2,1), (41,1), (44468007253,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (41,1)) p41 (primeCons (t := (44468007253,1)) p44468007253 primeNil))) (by decide +kernel)
private theorem p3678199812557 : Nat.Prime 3678199812557 :=
  certify (a := 2) (fs := [(2,2), (151,1), (6089734789,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (151,1)) p151 (primeCons (t := (6089734789,1)) p6089734789 primeNil))) (by decide +kernel)
private theorem p3728437898047 : Nat.Prime 3728437898047 :=
  certify (a := 3) (fs := [(2,1), (3,1), (216761,1), (2866781,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (216761,1)) p216761 (primeCons (t := (2866781,1)) p2866781 primeNil)))) (by decide +kernel)
private theorem p4027393075579 : Nat.Prime 4027393075579 :=
  certify (a := 2) (fs := [(2,1), (3,1), (17,1), (47,1), (17971,1), (46747,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (47,1)) p47 (primeCons (t := (17971,1)) p17971 (primeCons (t := (46747,1)) p46747 primeNil)))))) (by decide +kernel)
private theorem p4149467019653 : Nat.Prime 4149467019653 :=
  certify (a := 2) (fs := [(2,2), (300733,1), (3449461,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (300733,1)) p300733 (primeCons (t := (3449461,1)) p3449461 primeNil))) (by decide +kernel)
private theorem p5180983664551 : Nat.Prime 5180983664551 :=
  certify (a := 3) (fs := [(2,1), (3,1), (5,2), (59,1), (2903,1), (201661,1)]) (by decide) (primeCons (t := (2,1)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (59,1)) p59 (primeCons (t := (2903,1)) p2903 (primeCons (t := (201661,1)) p201661 primeNil)))))) (by decide +kernel)
private theorem p7081551850897 : Nat.Prime 7081551850897 :=
  certify (a := 11) (fs := [(2,4), (3,2), (31729,1), (1549921,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (31729,1)) p31729 (primeCons (t := (1549921,1)) p1549921 primeNil)))) (by decide +kernel)
private theorem p11034599437733 : Nat.Prime 11034599437733 :=
  certify (a := 2) (fs := [(2,2), (13,1), (31,1), (37,1), (41,1), (67,1), (67349,1)]) (by decide) (primeCons (t := (2,2)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (31,1)) p31 (primeCons (t := (37,1)) p37 (primeCons (t := (41,1)) p41 (primeCons (t := (67,1)) p67 (primeCons (t := (67349,1)) p67349 primeNil))))))) (by decide +kernel)
private theorem p12082179226961 : Nat.Prime 12082179226961 :=
  certify (a := 15) (fs := [(2,4), (5,1), (19,1), (1283,1), (6195481,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (19,1)) p19 (primeCons (t := (1283,1)) p1283 (primeCons (t := (6195481,1)) p6195481 primeNil))))) (by decide +kernel)
private theorem p15542950993721 : Nat.Prime 15542950993721 :=
  certify (a := 6) (fs := [(2,3), (5,1), (16619,1), (23381297,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (16619,1)) p16619 (primeCons (t := (23381297,1)) p23381297 primeNil)))) (by decide +kernel)
private theorem p21244655552873 : Nat.Prime 21244655552873 :=
  certify (a := 3) (fs := [(2,3), (887,1), (2993891707,1)]) (by decide) (primeCons (t := (2,3)) p2 (primeCons (t := (887,1)) p887 (primeCons (t := (2993891707,1)) p2993891707 primeNil))) (by decide +kernel)
private theorem p33103798313249 : Nat.Prime 33103798313249 :=
  certify (a := 3) (fs := [(2,5), (13,2), (6121264481,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (13,2)) p13 (primeCons (t := (6121264481,1)) p6121264481 primeNil))) (by decide +kernel)
private theorem p36246537681889 : Nat.Prime 36246537681889 :=
  certify (a := 7) (fs := [(2,5), (3,1), (377568100853,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (377568100853,1)) p377568100853 primeNil))) (by decide +kernel)
private theorem p46628852981201 : Nat.Prime 46628852981201 :=
  certify (a := 3) (fs := [(2,4), (5,2), (7,1), (1151,1), (2713,1), (5333,1)]) (by decide) (primeCons (t := (2,4)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (1151,1)) p1151 (primeCons (t := (2713,1)) p2713 (primeCons (t := (5333,1)) p5333 primeNil)))))) (by decide +kernel)
private theorem p63733966658689 : Nat.Prime 63733966658689 :=
  certify (a := 7) (fs := [(2,7), (3,1), (37,1), (281,1), (15963631,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (37,1)) p37 (primeCons (t := (281,1)) p281 (primeCons (t := (15963631,1)) p15963631 primeNil))))) (by decide +kernel)
private theorem p99311394940897 : Nat.Prime 99311394940897 :=
  certify (a := 5) (fs := [(2,5), (3,1), (2698583,1), (383347,1)]) (by decide) (primeCons (t := (2,5)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2698583,1)) p2698583 (primeCons (t := (383347,1)) p383347 primeNil)))) (by decide +kernel)
private theorem p108739613046593 : Nat.Prime 108739613046593 :=
  certify (a := 3) (fs := [(2,6), (11,1), (19,2), (107,1), (3998749,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (19,2)) p19 (primeCons (t := (107,1)) p107 (primeCons (t := (3998749,1)) p3998749 primeNil))))) (by decide +kernel)
private theorem p139886558944897 : Nat.Prime 139886558944897 :=
  certify (a := 5) (fs := [(2,7), (3,1), (19,1), (23,1), (71,1), (11740997,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19,1)) p19 (primeCons (t := (23,1)) p23 (primeCons (t := (71,1)) p71 (primeCons (t := (11740997,1)) p11740997 primeNil)))))) (by decide +kernel)
private theorem p191201899977281 : Nat.Prime 191201899977281 :=
  certify (a := 3) (fs := [(2,6), (5,1), (597505937429,1)]) (by decide) (primeCons (t := (2,6)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (597505937429,1)) p597505937429 primeNil))) (by decide +kernel)
private theorem p297934184826881 : Nat.Prime 297934184826881 :=
  certify (a := 3) (fs := [(2,11), (5,1), (7,1), (317,1), (593,1), (22111,1)]) (by decide) (primeCons (t := (2,11)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (317,1)) p317 (primeCons (t := (593,1)) p593 (primeCons (t := (22111,1)) p22111 primeNil)))))) (by decide +kernel)
private theorem p326218839142913 : Nat.Prime 326218839142913 :=
  certify (a := 3) (fs := [(2,9), (10853,1), (58706917,1)]) (by decide) (primeCons (t := (2,9)) p2 (primeCons (t := (10853,1)) p10853 (primeCons (t := (58706917,1)) p58706917 primeNil))) (by decide +kernel)
private theorem p419659676841857 : Nat.Prime 419659676841857 :=
  certify (a := 3) (fs := [(2,7), (11,1), (1543,1), (193165099,1)]) (by decide) (primeCons (t := (2,7)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (1543,1)) p1543 (primeCons (t := (193165099,1)) p193165099 primeNil)))) (by decide +kernel)
private theorem p573605699933953 : Nat.Prime 573605699933953 :=
  certify (a := 5) (fs := [(2,8), (3,2), (7,1), (35565829609,1)]) (by decide) (primeCons (t := (2,8)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (35565829609,1)) p35565829609 primeNil)))) (by decide +kernel)
private theorem p893802554492417 : Nat.Prime 893802554492417 :=
  certify (a := 3) (fs := [(2,9), (307,1), (45307,1), (125507,1)]) (by decide) (primeCons (t := (2,9)) p2 (primeCons (t := (307,1)) p307 (primeCons (t := (45307,1)) p45307 (primeCons (t := (125507,1)) p125507 primeNil)))) (by decide +kernel)
private theorem p978656517431297 : Nat.Prime 978656517431297 :=
  certify (a := 3) (fs := [(2,13), (11,1), (239,1), (45441197,1)]) (by decide) (primeCons (t := (2,13)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (239,1)) p239 (primeCons (t := (45441197,1)) p45441197 primeNil)))) (by decide +kernel)
private theorem p1258979030538241 : Nat.Prime 1258979030538241 :=
  certify (a := 7) (fs := [(2,11), (3,1), (5,1), (11,1), (29,1), (1087,1), (118189,1)]) (by decide) (primeCons (t := (2,11)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (29,1)) p29 (primeCons (t := (1087,1)) p1087 (primeCons (t := (118189,1)) p118189 primeNil))))))) (by decide +kernel)
private theorem p1720817099805697 : Nat.Prime 1720817099805697 :=
  certify (a := 7) (fs := [(2,10), (3,1), (17,1), (32950695079,1)]) (by decide) (primeCons (t := (2,10)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (32950695079,1)) p32950695079 primeNil)))) (by decide +kernel)
private theorem p2681407663485953 : Nat.Prime 2681407663485953 :=
  certify (a := 3) (fs := [(2,10), (1013,1), (10607,1), (243703,1)]) (by decide) (primeCons (t := (2,10)) p2 (primeCons (t := (1013,1)) p1013 (primeCons (t := (10607,1)) p10607 (primeCons (t := (243703,1)) p243703 primeNil)))) (by decide +kernel)
private theorem p2935969552309249 : Nat.Prime 2935969552309249 :=
  certify (a := 38) (fs := [(2,10), (3,2), (7,1), (13,1), (83,1), (127,1), (332113,1)]) (by decide) (primeCons (t := (2,10)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 (primeCons (t := (83,1)) p83 (primeCons (t := (127,1)) p127 (primeCons (t := (332113,1)) p332113 primeNil))))))) (by decide +kernel)
private theorem p3776937091630081 : Nat.Prime 3776937091630081 :=
  certify (a := 13) (fs := [(2,10), (3,1), (5,1), (7,1), (167,1), (210345887,1)]) (by decide) (primeCons (t := (2,10)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (167,1)) p167 (primeCons (t := (210345887,1)) p210345887 primeNil)))))) (by decide +kernel)
private theorem p5162451299506177 : Nat.Prime 5162451299506177 :=
  certify (a := 7) (fs := [(2,11), (3,1), (13,2), (19,1), (67,1), (421,1), (9277,1)]) (by decide) (primeCons (t := (2,11)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (19,1)) p19 (primeCons (t := (67,1)) p67 (primeCons (t := (421,1)) p421 (primeCons (t := (9277,1)) p9277 primeNil))))))) (by decide +kernel)
private theorem p8044222990510081 : Nat.Prime 8044222990510081 :=
  certify (a := 13) (fs := [(2,11), (3,2), (5,1), (11,1), (7935036883,1)]) (by decide) (primeCons (t := (2,11)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (7935036883,1)) p7935036883 primeNil))))) (by decide +kernel)
private theorem p8807908656947201 : Nat.Prime 8807908656947201 :=
  certify (a := 3) (fs := [(2,13), (5,2), (43007366489,1)]) (by decide) (primeCons (t := (2,13)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (43007366489,1)) p43007366489 primeNil))) (by decide +kernel)
private theorem p11330811274903553 : Nat.Prime 11330811274903553 :=
  certify (a := 3) (fs := [(2,14), (29,1), (15607,1), (1528001,1)]) (by decide) (primeCons (t := (2,14)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (15607,1)) p15607 (primeCons (t := (1528001,1)) p1528001 primeNil)))) (by decide +kernel)
private theorem p15487353898811393 : Nat.Prime 15487353898811393 :=
  certify (a := 3) (fs := [(2,14), (13,1), (72713312701,1)]) (by decide) (primeCons (t := (2,14)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (72713312701,1)) p72713312701 primeNil))) (by decide +kernel)
private theorem p24132668971614209 : Nat.Prime 24132668971614209 :=
  certify (a := 3) (fs := [(2,16), (35053,1), (10505101,1)]) (by decide) (primeCons (t := (2,16)) p2 (primeCons (t := (35053,1)) p35053 (primeCons (t := (10505101,1)) p10505101 primeNil))) (by decide +kernel)
private theorem p26423725970931713 : Nat.Prime 26423725970931713 :=
  certify (a := 3) (fs := [(2,14), (1612776243343,1)]) (by decide) (primeCons (t := (2,14)) p2 (primeCons (t := (1612776243343,1)) p1612776243343 primeNil)) (by decide +kernel)
private theorem p33992433824997377 : Nat.Prime 33992433824997377 :=
  certify (a := 3) (fs := [(2,13), (4149467019653,1)]) (by decide) (primeCons (t := (2,13)) p2 (primeCons (t := (4149467019653,1)) p4149467019653 primeNil)) (by decide +kernel)
private theorem p46462061696647169 : Nat.Prime 46462061696647169 :=
  certify (a := 3) (fs := [(2,17), (11,1), (13,1), (2791,1), (888163,1)]) (by decide) (primeCons (t := (2,17)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (13,1)) p13 (primeCons (t := (2791,1)) p2791 (primeCons (t := (888163,1)) p888163 primeNil))))) (by decide +kernel)
private theorem p72398006915104769 : Nat.Prime 72398006915104769 :=
  certify (a := 3) (fs := [(2,16), (1104705916063,1)]) (by decide) (primeCons (t := (2,16)) p2 (primeCons (t := (1104705916063,1)) p1104705916063 primeNil)) (by decide +kernel)
private theorem p79271177913434113 : Nat.Prime 79271177913434113 :=
  certify (a := 5) (fs := [(2,16), (3,1), (403194060839,1)]) (by decide) (primeCons (t := (2,16)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (403194060839,1)) p403194060839 primeNil))) (by decide +kernel)
private theorem p101977301475360769 : Nat.Prime 101977301475360769 :=
  certify (a := 7) (fs := [(2,15), (3,1), (31,1), (10477,1), (3193991,1)]) (by decide) (primeCons (t := (2,15)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (10477,1)) p10477 (primeCons (t := (3193991,1)) p3193991 primeNil))))) (by decide +kernel)
private theorem p139386185090826241 : Nat.Prime 139386185090826241 :=
  certify (a := 22) (fs := [(2,15), (3,1), (5,1), (7,2), (5787386113,1)]) (by decide) (primeCons (t := (2,15)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (7,2)) p7 (primeCons (t := (5787386113,1)) p5787386113 primeNil))))) (by decide +kernel)
private theorem p217194020746559489 : Nat.Prime 217194020746559489 :=
  certify (a := 3) (fs := [(2,20), (29,1), (3947,1), (1809601,1)]) (by decide) (primeCons (t := (2,20)) p2 (primeCons (t := (29,1)) p29 (primeCons (t := (3947,1)) p3947 (primeCons (t := (1809601,1)) p1809601 primeNil)))) (by decide +kernel)
private theorem p237813533740367873 : Nat.Prime 237813533740367873 :=
  certify (a := 5) (fs := [(2,21), (7,1), (23,1), (107,1), (6582593,1)]) (by decide) (primeCons (t := (2,21)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (23,1)) p23 (primeCons (t := (107,1)) p107 (primeCons (t := (6582593,1)) p6582593 primeNil))))) (by decide +kernel)
private theorem p305931904429719553 : Nat.Prime 305931904429719553 :=
  certify (a := 5) (fs := [(2,17), (3,1), (4013,1), (193876169,1)]) (by decide) (primeCons (t := (2,17)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (4013,1)) p4013 (primeCons (t := (193876169,1)) p193876169 primeNil)))) (by decide +kernel)
private theorem p418158555272839169 : Nat.Prime 418158555272839169 :=
  certify (a := 3) (fs := [(2,18), (3709,1), (430075033,1)]) (by decide) (primeCons (t := (2,18)) p2 (primeCons (t := (3709,1)) p3709 (primeCons (t := (430075033,1)) p430075033 primeNil))) (by decide +kernel)
private theorem p651582062244659201 : Nat.Prime 651582062244659201 :=
  certify (a := 3) (fs := [(2,18), (5,2), (99423532447,1)]) (by decide) (primeCons (t := (2,18)) p2 (primeCons (t := (5,2)) p5 (primeCons (t := (99423532447,1)) p99423532447 primeNil))) (by decide +kernel)
private theorem p713440601226084353 : Nat.Prime 713440601226084353 :=
  certify (a := 3) (fs := [(2,18), (1151,1), (40099,1), (58967,1)]) (by decide) (primeCons (t := (2,18)) p2 (primeCons (t := (1151,1)) p1151 (primeCons (t := (40099,1)) p40099 (primeCons (t := (58967,1)) p58967 primeNil)))) (by decide +kernel)
private theorem p917795713298464769 : Nat.Prime 917795713298464769 :=
  certify (a := 3) (fs := [(2,19), (79,1), (22158941759,1)]) (by decide) (primeCons (t := (2,19)) p2 (primeCons (t := (79,1)) p79 (primeCons (t := (22158941759,1)) p22158941759 primeNil))) (by decide +kernel)
private theorem p1254475665843945473 : Nat.Prime 1254475665843945473 :=
  certify (a := 3) (fs := [(2,25), (1151,1), (2557,1), (12703,1)]) (by decide) (primeCons (t := (2,25)) p2 (primeCons (t := (1151,1)) p1151 (primeCons (t := (2557,1)) p2557 (primeCons (t := (12703,1)) p12703 primeNil)))) (by decide +kernel)
private theorem p1954746186744201217 : Nat.Prime 1954746186744201217 :=
  certify (a := 5) (fs := [(2,20), (3,1), (621397077797,1)]) (by decide) (primeCons (t := (2,20)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (621397077797,1)) p621397077797 primeNil))) (by decide +kernel)
private theorem p2140321803691098113 : Nat.Prime 2140321803691098113 :=
  certify (a := 3) (fs := [(2,19), (1279,1), (2027,1), (1574653,1)]) (by decide) (primeCons (t := (2,19)) p2 (primeCons (t := (1279,1)) p1279 (primeCons (t := (2027,1)) p2027 (primeCons (t := (1574653,1)) p1574653 primeNil)))) (by decide +kernel)
private theorem p2753387139969318913 : Nat.Prime 2753387139969318913 :=
  certify (a := 10) (fs := [(2,24), (3,1), (17,1), (3217934557,1)]) (by decide) (primeCons (t := (2,24)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (3217934557,1)) p3217934557 primeNil)))) (by decide +kernel)
private theorem p3763426997557002241 : Nat.Prime 3763426997557002241 :=
  certify (a := 13) (fs := [(2,23), (3,2), (5,1), (2699,1), (3693841,1)]) (by decide) (primeCons (t := (2,23)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (2699,1)) p2699 (primeCons (t := (3693841,1)) p3693841 primeNil))))) (by decide +kernel)
private theorem p5864238560242040833 : Nat.Prime 5864238560242040833 :=
  certify (a := 5) (fs := [(2,21), (3,3), (7,1), (53,1), (109,1), (397,1), (6451,1)]) (by decide) (primeCons (t := (2,21)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (53,1)) p53 (primeCons (t := (109,1)) p109 (primeCons (t := (397,1)) p397 (primeCons (t := (6451,1)) p6451 primeNil))))))) (by decide +kernel)
private theorem p6420965411088498689 : Nat.Prime 6420965411088498689 :=
  certify (a := 3) (fs := [(2,24), (11,1), (233,1), (2719,1), (54919,1)]) (by decide) (primeCons (t := (2,24)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (233,1)) p233 (primeCons (t := (2719,1)) p2719 (primeCons (t := (54919,1)) p54919 primeNil))))) (by decide +kernel)
private theorem p8260161419956191233 : Nat.Prime 8260161419956191233 :=
  certify (a := 3) (fs := [(2,21), (1019,1), (1021,1), (3785809,1)]) (by decide) (primeCons (t := (2,21)) p2 (primeCons (t := (1019,1)) p1019 (primeCons (t := (1021,1)) p1021 (primeCons (t := (3785809,1)) p3785809 primeNil)))) (by decide +kernel)
private theorem p11290280992700366849 : Nat.Prime 11290280992700366849 :=
  certify (a := 3) (fs := [(2,22), (83,1), (32431478939,1)]) (by decide) (primeCons (t := (2,22)) p2 (primeCons (t := (83,1)) p83 (primeCons (t := (32431478939,1)) p32431478939 primeNil))) (by decide +kernel)
private theorem p17592715680757579777 : Nat.Prime 17592715680757579777 :=
  certify (a := 5) (fs := [(2,25), (3,1), (31,1), (263,1), (21436027,1)]) (by decide) (primeCons (t := (2,25)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (263,1)) p263 (primeCons (t := (21436027,1)) p21436027 primeNil))))) (by decide +kernel)
private theorem p19262896233315827713 : Nat.Prime 19262896233315827713 :=
  certify (a := 10) (fs := [(2,26), (3,1), (95679840611,1)]) (by decide) (primeCons (t := (2,26)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (95679840611,1)) p95679840611 primeNil))) (by decide +kernel)
private theorem p24780484260051025921 : Nat.Prime 24780484260051025921 :=
  certify (a := 17) (fs := [(2,23), (3,1), (5,1), (196937594891,1)]) (by decide) (primeCons (t := (2,23)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (196937594891,1)) p196937594891 primeNil)))) (by decide +kernel)
private theorem p33870842978105294849 : Nat.Prime 33870842978105294849 :=
  certify (a := 3) (fs := [(2,24), (31,1), (65124502063,1)]) (by decide) (primeCons (t := (2,24)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (65124502063,1)) p65124502063 primeNil))) (by decide +kernel)
private theorem p52778147042943827969 : Nat.Prime 52778147042943827969 :=
  certify (a := 3) (fs := [(2,25), (17,1), (59,1), (233,1), (6730501,1)]) (by decide) (primeCons (t := (2,25)) p2 (primeCons (t := (17,1)) p17 (primeCons (t := (59,1)) p59 (primeCons (t := (233,1)) p233 (primeCons (t := (6730501,1)) p6730501 primeNil))))) (by decide +kernel)
private theorem p57788688700148809729 : Nat.Prime 57788688700148809729 :=
  certify (a := 17) (fs := [(2,27), (3,1), (13,1), (29,1), (31,1), (577,1), (21283,1)]) (by decide) (primeCons (t := (2,27)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (29,1)) p29 (primeCons (t := (31,1)) p31 (primeCons (t := (577,1)) p577 (primeCons (t := (21283,1)) p21283 primeNil))))))) (by decide +kernel)
private theorem p74341452780832555009 : Nat.Prime 74341452780832555009 :=
  certify (a := 11) (fs := [(2,29), (3,2), (14561,1), (1056641,1)]) (by decide) (primeCons (t := (2,29)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (14561,1)) p14561 (primeCons (t := (1056641,1)) p1056641 primeNil)))) (by decide +kernel)
private theorem p101612528937352560641 : Nat.Prime 101612528937352560641 :=
  certify (a := 3) (fs := [(2,27), (5,1), (71,1), (2132598131,1)]) (by decide) (primeCons (t := (2,27)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (71,1)) p71 (primeCons (t := (2132598131,1)) p2132598131 primeNil)))) (by decide +kernel)
private theorem p158334441129133473793 : Nat.Prime 158334441129133473793 :=
  certify (a := 5) (fs := [(2,26), (3,1), (7,2), (30047,1), (534167,1)]) (by decide) (primeCons (t := (2,26)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (30047,1)) p30047 (primeCons (t := (534167,1)) p534167 primeNil))))) (by decide +kernel)
private theorem p173366066102258368513 : Nat.Prime 173366066102258368513 :=
  certify (a := 5) (fs := [(2,26), (3,2), (38993,1), (7361309,1)]) (by decide) (primeCons (t := (2,26)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (38993,1)) p38993 (primeCons (t := (7361309,1)) p7361309 primeNil)))) (by decide +kernel)
private theorem p223024358342900318209 : Nat.Prime 223024358342900318209 :=
  certify (a := 7) (fs := [(2,27), (3,1), (3701,1), (149658737,1)]) (by decide) (primeCons (t := (2,27)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (3701,1)) p3701 (primeCons (t := (149658737,1)) p149658737 primeNil)))) (by decide +kernel)
private theorem p304837586818902786049 : Nat.Prime 304837586818902786049 :=
  certify (a := 13) (fs := [(2,28), (3,1), (2758829,1), (137209,1)]) (by decide) (primeCons (t := (2,28)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (2758829,1)) p2758829 (primeCons (t := (137209,1)) p137209 primeNil)))) (by decide +kernel)
private theorem p475003323388272836609 : Nat.Prime 475003323388272836609 :=
  certify (a := 3) (fs := [(2,27), (11,1), (56503,1), (5694067,1)]) (by decide) (primeCons (t := (2,27)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (56503,1)) p56503 (primeCons (t := (5694067,1)) p5694067 primeNil)))) (by decide +kernel)
private theorem p520098198309660786689 : Nat.Prime 520098198309660786689 :=
  certify (a := 3) (fs := [(2,27), (31,1), (71,1), (14407,1), (122203,1)]) (by decide) (primeCons (t := (2,27)) p2 (primeCons (t := (31,1)) p31 (primeCons (t := (71,1)) p71 (primeCons (t := (14407,1)) p14407 (primeCons (t := (122203,1)) p122203 primeNil))))) (by decide +kernel)
private theorem p669073075039572590593 : Nat.Prime 669073075039572590593 :=
  certify (a := 5) (fs := [(2,28), (3,2), (276943492823,1)]) (by decide) (primeCons (t := (2,28)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (276943492823,1)) p276943492823 primeNil))) (by decide +kernel)
private theorem p914512760477646323713 : Nat.Prime 914512760477646323713 :=
  certify (a := 5) (fs := [(2,28), (3,1), (167,1), (1021,1), (1051,1), (6337,1)]) (by decide) (primeCons (t := (2,28)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (167,1)) p167 (primeCons (t := (1021,1)) p1021 (primeCons (t := (1051,1)) p1051 (primeCons (t := (6337,1)) p6337 primeNil)))))) (by decide +kernel)
private theorem p1425009970167905517569 : Nat.Prime 1425009970167905517569 :=
  certify (a := 3) (fs := [(2,29), (2437,1), (2749,1), (396203,1)]) (by decide) (primeCons (t := (2,29)) p2 (primeCons (t := (2437,1)) p2437 (primeCons (t := (2749,1)) p2749 (primeCons (t := (396203,1)) p396203 primeNil)))) (by decide +kernel)
private theorem p1560294594939317125121 : Nat.Prime 1560294594939317125121 :=
  certify (a := 3) (fs := [(2,29), (5,1), (857,1), (678243911,1)]) (by decide) (primeCons (t := (2,29)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (857,1)) p857 (primeCons (t := (678243911,1)) p678243911 primeNil)))) (by decide +kernel)
private theorem p2007219225135092334593 : Nat.Prime 2007219225135092334593 :=
  certify (a := 3) (fs := [(2,29), (19,1), (23,1), (47,1), (173,1), (1052203,1)]) (by decide) (primeCons (t := (2,29)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (23,1)) p23 (primeCons (t := (47,1)) p47 (primeCons (t := (173,1)) p173 (primeCons (t := (1052203,1)) p1052203 primeNil)))))) (by decide +kernel)
private theorem p2743538281434818019329 : Nat.Prime 2743538281434818019329 :=
  certify (a := 3) (fs := [(2,31), (11,1), (116141778901,1)]) (by decide) (primeCons (t := (2,31)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (116141778901,1)) p116141778901 primeNil))) (by decide +kernel)
private theorem p4275029910524654518273 : Nat.Prime 4275029910524654518273 :=
  certify (a := 10) (fs := [(2,32), (3,4), (7,1), (17,1), (19,1), (137,1), (39671,1)]) (by decide) (primeCons (t := (2,32)) p2 (primeCons (t := (3,4)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (19,1)) p19 (primeCons (t := (137,1)) p137 (primeCons (t := (39671,1)) p39671 primeNil))))))) (by decide +kernel)
private theorem p4680883784820635729921 : Nat.Prime 4680883784820635729921 :=
  certify (a := 7) (fs := [(2,30), (5,1), (11,1), (89,1), (890584829,1)]) (by decide) (primeCons (t := (2,30)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (89,1)) p89 (primeCons (t := (890584829,1)) p890584829 primeNil))))) (by decide +kernel)
private theorem p6021657675472385867777 : Nat.Prime 6021657675472385867777 :=
  certify (a := 3) (fs := [(2,31), (107,1), (78989,1), (331769,1)]) (by decide) (primeCons (t := (2,31)) p2 (primeCons (t := (107,1)) p107 (primeCons (t := (78989,1)) p78989 (primeCons (t := (331769,1)) p331769 primeNil)))) (by decide +kernel)
private theorem p8230614844321633927169 : Nat.Prime 8230614844321633927169 :=
  certify (a := 3) (fs := [(2,31), (32887,1), (116540843,1)]) (by decide) (primeCons (t := (2,31)) p2 (primeCons (t := (32887,1)) p32887 (primeCons (t := (116540843,1)) p116540843 primeNil))) (by decide +kernel)
private theorem p12825089731599733358593 : Nat.Prime 12825089731599733358593 :=
  certify (a := 10) (fs := [(2,32), (3,1), (1231,1), (808576739,1)]) (by decide) (primeCons (t := (2,32)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1231,1)) p1231 (primeCons (t := (808576739,1)) p808576739 primeNil)))) (by decide +kernel)
private theorem p14042651354520962990081 : Nat.Prime 14042651354520962990081 :=
  certify (a := 7) (fs := [(2,35), (5,1), (11,1), (8053,1), (922739,1)]) (by decide) (primeCons (t := (2,35)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (8053,1)) p8053 (primeCons (t := (922739,1)) p922739 primeNil))))) (by decide +kernel)
private theorem p18064973026479434629121 : Nat.Prime 18064973026479434629121 :=
  certify (a := 3) (fs := [(2,32), (5,1), (449,1), (2333,1), (803057,1)]) (by decide) (primeCons (t := (2,32)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (449,1)) p449 (primeCons (t := (2333,1)) p2333 (primeCons (t := (803057,1)) p803057 primeNil))))) (by decide +kernel)
private theorem p24691844533035768741889 : Nat.Prime 24691844533035768741889 :=
  certify (a := 7) (fs := [(2,34), (3,1), (17,1), (239,1), (281,1), (419623,1)]) (by decide) (primeCons (t := (2,34)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (239,1)) p239 (primeCons (t := (281,1)) p281 (primeCons (t := (419623,1)) p419623 primeNil)))))) (by decide +kernel)
private theorem p38475269194915164192769 : Nat.Prime 38475269194915164192769 :=
  certify (a := 13) (fs := [(2,36), (3,2), (11,1), (5655442987,1)]) (by decide) (primeCons (t := (2,36)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (5655442987,1)) p5655442987 primeNil)))) (by decide +kernel)
private theorem p42127954063889306484737 : Nat.Prime 42127954063889306484737 :=
  certify (a := 3) (fs := [(2,34), (2452169665129,1)]) (by decide) (primeCons (t := (2,34)) p2 (primeCons (t := (2452169665129,1)) p2452169665129 primeNil)) (by decide +kernel)
private theorem p54194919080198513098753 : Nat.Prime 54194919080198513098753 :=
  certify (a := 11) (fs := [(2,34), (3,3), (197,1), (401,1), (1478987,1)]) (by decide) (primeCons (t := (2,34)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (197,1)) p197 (primeCons (t := (401,1)) p401 (primeCons (t := (1478987,1)) p1478987 primeNil))))) (by decide +kernel)
private theorem p74075533599330644525057 : Nat.Prime 74075533599330644525057 :=
  certify (a := 3) (fs := [(2,35), (11,1), (43,1), (137,1), (33269267,1)]) (by decide) (primeCons (t := (2,35)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (43,1)) p43 (primeCons (t := (137,1)) p137 (primeCons (t := (33269267,1)) p33269267 primeNil))))) (by decide +kernel)
private theorem p115425807585467047084033 : Nat.Prime 115425807585467047084033 :=
  certify (a := 5) (fs := [(2,35), (3,1), (7621,1), (146933173,1)]) (by decide) (primeCons (t := (2,35)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7621,1)) p7621 (primeCons (t := (146933173,1)) p146933173 primeNil)))) (by decide +kernel)
private theorem p126383862194193360224257 : Nat.Prime 126383862194193360224257 :=
  certify (a := 5) (fs := [(2,35), (3,1), (71,1), (113,1), (152821243,1)]) (by decide) (primeCons (t := (2,35)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (71,1)) p71 (primeCons (t := (113,1)) p113 (primeCons (t := (152821243,1)) p152821243 primeNil))))) (by decide +kernel)
private theorem p162584757245766679920641 : Nat.Prime 162584757245766679920641 :=
  certify (a := 6) (fs := [(2,36), (5,1), (30109,1), (15715697,1)]) (by decide) (primeCons (t := (2,36)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (30109,1)) p30109 (primeCons (t := (15715697,1)) p15715697 primeNil)))) (by decide +kernel)
private theorem p222226600798163732267009 : Nat.Prime 222226600798163732267009 :=
  certify (a := 3) (fs := [(2,36), (19,1), (41539,1), (4097383,1)]) (by decide) (primeCons (t := (2,36)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (41539,1)) p41539 (primeCons (t := (4097383,1)) p4097383 primeNil)))) (by decide +kernel)
private theorem p346277422757741171048449 : Nat.Prime 346277422757741171048449 :=
  certify (a := 7) (fs := [(2,38), (3,1), (419916641789,1)]) (by decide) (primeCons (t := (2,38)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (419916641789,1)) p419916641789 primeNil))) (by decide +kernel)
private theorem p379151586585431938957313 : Nat.Prime 379151586585431938957313 :=
  certify (a := 3) (fs := [(2,38), (433,1), (3185555281,1)]) (by decide) (primeCons (t := (2,38)) p2 (primeCons (t := (433,1)) p433 (primeCons (t := (3185555281,1)) p3185555281 primeNil))) (by decide +kernel)
private theorem p487754271737506198192129 : Nat.Prime 487754271737506198192129 :=
  certify (a := 7) (fs := [(2,37), (3,1), (1182959802433,1)]) (by decide) (primeCons (t := (2,37)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1182959802433,1)) p1182959802433 primeNil))) (by decide +kernel)
private theorem p666679802409540762206209 : Nat.Prime 666679802409540762206209 :=
  certify (a := 7) (fs := [(2,39), (3,1), (13,2), (2391880663,1)]) (by decide) (primeCons (t := (2,39)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,2)) p13 (primeCons (t := (2391880663,1)) p2391880663 primeNil)))) (by decide +kernel)
private theorem p1038832268280645216632833 : Nat.Prime 1038832268280645216632833 :=
  certify (a := 11) (fs := [(2,47), (3,2), (41,1), (317,1), (63103,1)]) (by decide) (primeCons (t := (2,47)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (41,1)) p41 (primeCons (t := (317,1)) p317 (primeCons (t := (63103,1)) p63103 primeNil))))) (by decide +kernel)
private theorem p1137454759763167764545537 : Nat.Prime 1137454759763167764545537 :=
  certify (a := 3) (fs := [(2,40), (7,1), (13,1), (139,1), (81785839,1)]) (by decide) (primeCons (t := (2,40)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (13,1)) p13 (primeCons (t := (139,1)) p139 (primeCons (t := (81785839,1)) p81785839 primeNil))))) (by decide +kernel)
private theorem p1463262815223926027714561 : Nat.Prime 1463262815223926027714561 :=
  certify (a := 6) (fs := [(2,39), (5,1), (99277,1), (5362087,1)]) (by decide) (primeCons (t := (2,39)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (99277,1)) p99277 (primeCons (t := (5362087,1)) p5362087 primeNil)))) (by decide +kernel)
private theorem p2000039407238517891268609 : Nat.Prime 2000039407238517891268609 :=
  certify (a := 14) (fs := [(2,39), (3,5), (14971401187,1)]) (by decide) (primeCons (t := (2,39)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (14971401187,1)) p14971401187 primeNil))) (by decide +kernel)
private theorem p3116496804891413673148417 : Nat.Prime 3116496804891413673148417 :=
  certify (a := 5) (fs := [(2,40), (3,2), (17,1), (1637,1), (11316881,1)]) (by decide) (primeCons (t := (2,40)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (17,1)) p17 (primeCons (t := (1637,1)) p1637 (primeCons (t := (11316881,1)) p11316881 primeNil))))) (by decide +kernel)
private theorem p3412364279302697433169921 : Nat.Prime 3412364279302697433169921 :=
  certify (a := 13) (fs := [(2,40), (3,1), (5,1), (19,2), (31,1), (18488233,1)]) (by decide) (primeCons (t := (2,40)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (19,2)) p19 (primeCons (t := (31,1)) p31 (primeCons (t := (18488233,1)) p18488233 primeNil)))))) (by decide +kernel)
private theorem p4389788445683322955235329 : Nat.Prime 4389788445683322955235329 :=
  certify (a := 7) (fs := [(2,40), (3,2), (223,1), (821,1), (2422999,1)]) (by decide) (primeCons (t := (2,40)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (223,1)) p223 (primeCons (t := (821,1)) p821 (primeCons (t := (2422999,1)) p2422999 primeNil))))) (by decide +kernel)
private theorem p6000118221731496592408577 : Nat.Prime 6000118221731496592408577 :=
  certify (a := 3) (fs := [(2,42), (97,1), (20143,1), (698239,1)]) (by decide) (primeCons (t := (2,42)) p2 (primeCons (t := (97,1)) p97 (primeCons (t := (20143,1)) p20143 (primeCons (t := (698239,1)) p698239 primeNil)))) (by decide +kernel)
private theorem p9349490414868854577561601 : Nat.Prime 9349490414868854577561601 :=
  certify (a := 14) (fs := [(2,43), (3,1), (5,2), (131,1), (108184631,1)]) (by decide) (primeCons (t := (2,43)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (131,1)) p131 (primeCons (t := (108184631,1)) p108184631 primeNil))))) (by decide +kernel)
private theorem p10237092838076317578559489 : Nat.Prime 10237092838076317578559489 :=
  certify (a := 53) (fs := [(2,42), (3,2), (7,1), (6673,1), (5536753,1)]) (by decide) (primeCons (t := (2,42)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (6673,1)) p6673 (primeCons (t := (5536753,1)) p5536753 primeNil))))) (by decide +kernel)
private theorem p13169365337112641028489217 : Nat.Prime 13169365337112641028489217 :=
  certify (a := 10) (fs := [(2,43), (3,1), (11,1), (11497,1), (3946177,1)]) (by decide) (primeCons (t := (2,43)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (11,1)) p11 (primeCons (t := (11497,1)) p11497 (primeCons (t := (3946177,1)) p3946177 primeNil))))) (by decide +kernel)
private theorem p18000354665247266335358977 : Nat.Prime 18000354665247266335358977 :=
  certify (a := 15) (fs := [(2,42), (3,1), (37,1), (521,1), (2677,1), (26437,1)]) (by decide) (primeCons (t := (2,42)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (37,1)) p37 (primeCons (t := (521,1)) p521 (primeCons (t := (2677,1)) p2677 (primeCons (t := (26437,1)) p26437 primeNil)))))) (by decide +kernel)
private theorem p28048471244712116848951297 : Nat.Prime 28048471244712116848951297 :=
  certify (a := 5) (fs := [(2,43), (3,1), (107,1), (9933775697,1)]) (by decide) (primeCons (t := (2,43)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (107,1)) p107 (primeCons (t := (9933775697,1)) p9933775697 primeNil)))) (by decide +kernel)
private theorem p30711278514321311712411649 : Nat.Prime 30711278514321311712411649 :=
  certify (a := 31) (fs := [(2,43), (3,1), (7,2), (29,1), (97,1), (1669,1), (5059,1)]) (by decide) (primeCons (t := (2,43)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (29,1)) p29 (primeCons (t := (97,1)) p97 (primeCons (t := (1669,1)) p1669 (primeCons (t := (5059,1)) p5059 primeNil))))))) (by decide +kernel)
private theorem p39508096011892076945866753 : Nat.Prime 39508096011892076945866753 :=
  certify (a := 10) (fs := [(2,44), (3,3), (5623,1), (14792257,1)]) (by decide) (primeCons (t := (2,44)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5623,1)) p5623 (primeCons (t := (14792257,1)) p14792257 primeNil)))) (by decide +kernel)
private theorem p54001063995983691564187649 : Nat.Prime 54001063995983691564187649 :=
  certify (a := 3) (fs := [(2,44), (71,1), (2621,1), (16495183,1)]) (by decide) (primeCons (t := (2,44)) p2 (primeCons (t := (71,1)) p71 (primeCons (t := (2621,1)) p2621 (primeCons (t := (16495183,1)) p16495183 primeNil)))) (by decide +kernel)
private theorem p84145413735130309058363393 : Nat.Prime 84145413735130309058363393 :=
  certify (a := 3) (fs := [(2,45), (2391556499081,1)]) (by decide) (primeCons (t := (2,45)) p2 (primeCons (t := (2391556499081,1)) p2391556499081 primeNil)) (by decide +kernel)
private theorem p92133835544168999881277441 : Nat.Prime 92133835544168999881277441 :=
  certify (a := 3) (fs := [(2,45), (5,1), (523720220509,1)]) (by decide) (primeCons (t := (2,45)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (523720220509,1)) p523720220509 primeNil))) (by decide +kernel)
private theorem p118524288036890091674664961 : Nat.Prime 118524288036890091674664961 :=
  certify (a := 11) (fs := [(2,46), (3,1), (5,1), (112288762501,1)]) (by decide) (primeCons (t := (2,46)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (112288762501,1)) p112288762501 primeNil)))) (by decide +kernel)
private theorem p162003191990009360459759617 : Nat.Prime 162003191990009360459759617 :=
  certify (a := 5) (fs := [(2,46), (3,1), (149,1), (32009,1), (160903,1)]) (by decide) (primeCons (t := (2,46)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (149,1)) p149 (primeCons (t := (32009,1)) p32009 (primeCons (t := (160903,1)) p160903 primeNil))))) (by decide +kernel)
private theorem p252436241207396436384153601 : Nat.Prime 252436241207396436384153601 :=
  certify (a := 13) (fs := [(2,47), (3,3), (5,2), (439,1), (6053041,1)]) (by decide) (primeCons (t := (2,47)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (439,1)) p439 (primeCons (t := (6053041,1)) p6053041 primeNil))))) (by decide +kernel)
private theorem p276401506632823658992631809 : Nat.Prime 276401506632823658992631809 :=
  certify (a := 7) (fs := [(2,47), (3,1), (31,1), (631,1), (33467117,1)]) (by decide) (primeCons (t := (2,47)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (631,1)) p631 (primeCons (t := (33467117,1)) p33467117 primeNil))))) (by decide +kernel)
private theorem p355572864111303593721593857 : Nat.Prime 355572864111303593721593857 :=
  certify (a := 7) (fs := [(2,47), (3,5), (17,2), (31,1), (487,1), (2383,1)]) (by decide) (primeCons (t := (2,47)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (17,2)) p17 (primeCons (t := (31,1)) p31 (primeCons (t := (487,1)) p487 (primeCons (t := (2383,1)) p2383 primeNil)))))) (by decide +kernel)
private theorem p486009575972209512448786433 : Nat.Prime 486009575972209512448786433 :=
  certify (a := 3) (fs := [(2,47), (23,2), (6599,1), (989239,1)]) (by decide) (primeCons (t := (2,47)) p2 (primeCons (t := (23,2)) p23 (primeCons (t := (6599,1)) p6599 (primeCons (t := (989239,1)) p989239 primeNil)))) (by decide +kernel)
private theorem p757308723625144796407922689 : Nat.Prime 757308723625144796407922689 :=
  certify (a := 14) (fs := [(2,49), (3,1), (79,1), (29641,1), (191497,1)]) (by decide) (primeCons (t := (2,49)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (79,1)) p79 (primeCons (t := (29641,1)) p29641 (primeCons (t := (191497,1)) p191497 primeNil))))) (by decide +kernel)
private theorem p829204519902270889163489281 : Nat.Prime 829204519902270889163489281 :=
  certify (a := 7) (fs := [(2,50), (3,2), (5,1), (16366256891,1)]) (by decide) (primeCons (t := (2,50)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (16366256891,1)) p16366256891 primeNil)))) (by decide +kernel)
private theorem p1066718592357132466743410689 : Nat.Prime 1066718592357132466743410689 :=
  certify (a := 17) (fs := [(2,49), (3,1), (250619,1), (2520257,1)]) (by decide) (primeCons (t := (2,49)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (250619,1)) p250619 (primeCons (t := (2520257,1)) p2520257 primeNil)))) (by decide +kernel)
private theorem p1458028727927465323949719553 : Nat.Prime 1458028727927465323949719553 :=
  certify (a := 3) (fs := [(2,53), (161873706431,1)]) (by decide) (primeCons (t := (2,53)) p2 (primeCons (t := (161873706431,1)) p161873706431 primeNil)) (by decide +kernel)
private theorem p2271926170894011737686671361 : Nat.Prime 2271926170894011737686671361 :=
  certify (a := 7) (fs := [(2,52), (3,1), (5,1), (83,1), (405195943,1)]) (by decide) (primeCons (t := (2,52)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (83,1)) p83 (primeCons (t := (405195943,1)) p405195943 primeNil))))) (by decide +kernel)
private theorem p2487613559718071666558894081 : Nat.Prime 2487613559718071666558894081 :=
  certify (a := 3) (fs := [(2,50), (5,1), (17,1), (61,1), (426122407,1)]) (by decide) (primeCons (t := (2,50)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (61,1)) p61 (primeCons (t := (426122407,1)) p426122407 primeNil))))) (by decide +kernel)
private theorem p3200155777093352448413663233 : Nat.Prime 3200155777093352448413663233 :=
  certify (a := 5) (fs := [(2,50), (3,1), (31,1), (67,1), (103,1), (4428701,1)]) (by decide) (primeCons (t := (2,50)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (31,1)) p31 (primeCons (t := (67,1)) p67 (primeCons (t := (103,1)) p103 (primeCons (t := (4428701,1)) p4428701 primeNil)))))) (by decide +kernel)
private theorem p4374086183783521871756001281 : Nat.Prime 4374086183783521871756001281 :=
  certify (a := 3) (fs := [(2,50), (5,1), (61,1), (12737603129,1)]) (by decide) (primeCons (t := (2,50)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (61,1)) p61 (primeCons (t := (12737603129,1)) p12737603129 primeNil)))) (by decide +kernel)
private theorem p6815778512729323009147404289 : Nat.Prime 6815778512729323009147404289 :=
  certify (a := 7) (fs := [(2,51), (3,1), (26987,1), (37386071,1)]) (by decide) (primeCons (t := (2,51)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (26987,1)) p26987 (primeCons (t := (37386071,1)) p37386071 primeNil)))) (by decide +kernel)
private theorem p7462840679184614297161433089 : Nat.Prime 7462840679184614297161433089 :=
  certify (a := 7) (fs := [(2,54), (3,1), (101,1), (1367230619,1)]) (by decide) (primeCons (t := (2,54)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (101,1)) p101 (primeCons (t := (1367230619,1)) p1367230619 primeNil)))) (by decide +kernel)
private theorem p9600467331303701243284684801 : Nat.Prime 9600467331303701243284684801 :=
  certify (a := 21) (fs := [(2,52), (3,1), (5,2), (43,1), (2677,1), (246919,1)]) (by decide) (primeCons (t := (2,52)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,2)) p5 (primeCons (t := (43,1)) p43 (primeCons (t := (2677,1)) p2677 (primeCons (t := (246919,1)) p246919 primeNil)))))) (by decide +kernel)
private theorem p13122258551567864297288630273 : Nat.Prime 13122258551567864297288630273 :=
  certify (a := 3) (fs := [(2,52), (59,1), (199,1), (307,1), (808361,1)]) (by decide) (primeCons (t := (2,52)) p2 (primeCons (t := (59,1)) p59 (primeCons (t := (199,1)) p199 (primeCons (t := (307,1)) p307 (primeCons (t := (808361,1)) p808361 primeNil))))) (by decide +kernel)
private theorem p20447335538410897208997052417 : Nat.Prime 20447335538410897208997052417 :=
  certify (a := 5) (fs := [(2,54), (3,3), (227,1), (379,1), (488639,1)]) (by decide) (primeCons (t := (2,54)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (227,1)) p227 (primeCons (t := (379,1)) p379 (primeCons (t := (488639,1)) p488639 primeNil))))) (by decide +kernel)
private theorem p22388522037742994075833860097 : Nat.Prime 22388522037742994075833860097 :=
  certify (a := 11) (fs := [(2,53), (3,1), (29,1), (31,1), (1061,1), (868639,1)]) (by decide) (primeCons (t := (2,53)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (29,1)) p29 (primeCons (t := (31,1)) p31 (primeCons (t := (1061,1)) p1061 (primeCons (t := (868639,1)) p868639 primeNil)))))) (by decide +kernel)
private theorem p28801401994050715318302539777 : Nat.Prime 28801401994050715318302539777 :=
  certify (a := 3) (fs := [(2,56), (47,1), (193,1), (1249,1), (35279,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (47,1)) p47 (primeCons (t := (193,1)) p193 (primeCons (t := (1249,1)) p1249 (primeCons (t := (35279,1)) p35279 primeNil))))) (by decide +kernel)
private theorem p39366775654789161284785930241 : Nat.Prime 39366775654789161284785930241 :=
  certify (a := 3) (fs := [(2,56), (5,1), (13,1), (1093,1), (7689827,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (13,1)) p13 (primeCons (t := (1093,1)) p1093 (primeCons (t := (7689827,1)) p7689827 primeNil))))) (by decide +kernel)
private theorem p61342006616547742718183342081 : Nat.Prime 61342006616547742718183342081 :=
  certify (a := 6) (fs := [(2,57), (5,1), (85129135153,1)]) (by decide) (primeCons (t := (2,57)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (85129135153,1)) p85129135153 primeNil))) (by decide +kernel)
private theorem p67165566113274018223775285249 : Nat.Prime 67165566113274018223775285249 :=
  certify (a := 3) (fs := [(2,54), (3728437898047,1)]) (by decide) (primeCons (t := (2,54)) p2 (primeCons (t := (3728437898047,1)) p3728437898047 primeNil)) (by decide +kernel)
private theorem p86404205982440376331059331073 : Nat.Prime 86404205982440376331059331073 :=
  certify (a := 3) (fs := [(2,56), (5987,1), (9091,1), (22031,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (5987,1)) p5987 (primeCons (t := (9091,1)) p9091 (primeCons (t := (22031,1)) p22031 primeNil)))) (by decide +kernel)
private theorem p118100326965952750923192205313 : Nat.Prime 118100326965952750923192205313 :=
  certify (a := 3) (fs := [(2,56), (19,1), (331,1), (260609203,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (19,1)) p19 (primeCons (t := (331,1)) p331 (primeCons (t := (260609203,1)) p260609203 primeNil)))) (by decide +kernel)
private theorem p184026019853750511014711918593 : Nat.Prime 184026019853750511014711918593 :=
  certify (a := 5) (fs := [(2,56), (3,1), (971,1), (876716119,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (971,1)) p971 (primeCons (t := (876716119,1)) p876716119 primeNil)))) (by decide +kernel)
private theorem p201496698343118689598561058817 : Nat.Prime 201496698343118689598561058817 :=
  certify (a := 5) (fs := [(2,56), (3,1), (7,1), (11,2), (1100483441,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (11,2)) p11 (primeCons (t := (1100483441,1)) p1100483441 primeNil))))) (by decide +kernel)
private theorem p259212617959715035167701598209 : Nat.Prime 259212617959715035167701598209 :=
  certify (a := 3) (fs := [(2,56), (3597297709153,1)]) (by decide) (primeCons (t := (2,56)) p2 (primeCons (t := (3597297709153,1)) p3597297709153 primeNil)) (by decide +kernel)
private theorem p354300980914359441804262113281 : Nat.Prime 354300980914359441804262113281 :=
  certify (a := 3) (fs := [(2,57), (5,1), (7,2), (29,1), (317,1), (839,1), (1301,1)]) (by decide) (primeCons (t := (2,57)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,2)) p7 (primeCons (t := (29,1)) p29 (primeCons (t := (317,1)) p317 (primeCons (t := (839,1)) p839 (primeCons (t := (1301,1)) p1301 primeNil))))))) (by decide +kernel)
private theorem p552078059579193873959579811841 : Nat.Prime 552078059579193873959579811841 :=
  certify (a := 7) (fs := [(2,57), (3,1), (5,1), (101,1), (337,1), (593,1), (12653,1)]) (by decide) (primeCons (t := (2,57)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (101,1)) p101 (primeCons (t := (337,1)) p337 (primeCons (t := (593,1)) p593 (primeCons (t := (12653,1)) p12653 primeNil))))))) (by decide +kernel)
private theorem p604490095032886890903541645313 : Nat.Prime 604490095032886890903541645313 :=
  certify (a := 3) (fs := [(2,59), (7,1), (19,1), (7884384653,1)]) (by decide) (primeCons (t := (2,59)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (19,1)) p19 (primeCons (t := (7884384653,1)) p7884384653 primeNil)))) (by decide +kernel)
private theorem p777637853879217163097142722561 : Nat.Prime 777637853879217163097142722561 :=
  certify (a := 3) (fs := [(2,58), (5,1), (97,1), (179,1), (31077271,1)]) (by decide) (primeCons (t := (2,58)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (97,1)) p97 (primeCons (t := (179,1)) p179 (primeCons (t := (31077271,1)) p31077271 primeNil))))) (by decide +kernel)
private theorem p1062902942746392974738531024897 : Nat.Prime 1062902942746392974738531024897 :=
  certify (a := 3) (fs := [(2,59), (11,1), (167622062497,1)]) (by decide) (primeCons (t := (2,59)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (167622062497,1)) p167622062497 primeNil))) (by decide +kernel)
private theorem p1656234178739166888947573850113 : Nat.Prime 1656234178739166888947573850113 :=
  certify (a := 3) (fs := [(2,60), (347,1), (4139925521,1)]) (by decide) (primeCons (t := (2,60)) p2 (primeCons (t := (347,1)) p347 (primeCons (t := (4139925521,1)) p4139925521 primeNil))) (by decide +kernel)
private theorem p1813470285124024945811975569409 : Nat.Prime 1813470285124024945811975569409 :=
  certify (a := 3) (fs := [(2,59), (257,1), (12240737263,1)]) (by decide) (primeCons (t := (2,59)) p2 (primeCons (t := (257,1)) p257 (primeCons (t := (12240737263,1)) p12240737263 primeNil))) (by decide +kernel)
private theorem p2332913561643127866438310690817 : Nat.Prime 2332913561643127866438310690817 :=
  certify (a := 3) (fs := [(2,59), (37,1), (15031,1), (7276781,1)]) (by decide) (primeCons (t := (2,59)) p2 (primeCons (t := (37,1)) p37 (primeCons (t := (15031,1)) p15031 (primeCons (t := (7276781,1)) p7276781 primeNil)))) (by decide +kernel)
private theorem p3188708828245519992490930733057 : Nat.Prime 3188708828245519992490930733057 :=
  certify (a := 3) (fs := [(2,61), (11,1), (125716546873,1)]) (by decide) (primeCons (t := (2,61)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (125716546873,1)) p125716546873 primeNil))) (by decide +kernel)
private theorem p4968702536280911349596098134017 : Nat.Prime 4968702536280911349596098134017 :=
  certify (a := 3) (fs := [(2,63), (541,1), (995763047,1)]) (by decide) (primeCons (t := (2,63)) p2 (primeCons (t := (541,1)) p541 (primeCons (t := (995763047,1)) p995763047 primeNil))) (by decide +kernel)
private theorem p5440410855429144451913965633537 : Nat.Prime 5440410855429144451913965633537 :=
  certify (a := 5) (fs := [(2,63), (3,1), (7,1), (197,1), (7283,1), (19577,1)]) (by decide) (primeCons (t := (2,63)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (197,1)) p197 (primeCons (t := (7283,1)) p7283 (primeCons (t := (19577,1)) p19577 primeNil)))))) (by decide +kernel)
private theorem p6998740685027958387958817488897 : Nat.Prime 6998740685027958387958817488897 :=
  certify (a := 5) (fs := [(2,63), (3,1), (252934995179,1)]) (by decide) (primeCons (t := (2,63)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (252934995179,1)) p252934995179 primeNil))) (by decide +kernel)
private theorem p9566126484969450121403375288321 : Nat.Prime 9566126484969450121403375288321 :=
  certify (a := 3) (fs := [(2,62), (5,1), (263,1), (1577431957,1)]) (by decide) (primeCons (t := (2,62)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (263,1)) p263 (primeCons (t := (1577431957,1)) p1577431957 primeNil)))) (by decide +kernel)
private theorem p14906107608925744397119987384321 : Nat.Prime 14906107608925744397119987384321 :=
  certify (a := 41) (fs := [(2,64), (3,1), (5,1), (11,1), (191,1), (25640543,1)]) (by decide) (primeCons (t := (2,64)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (191,1)) p191 (primeCons (t := (25640543,1)) p25640543 primeNil)))))) (by decide +kernel)
private theorem p16321232566384278762128872046593 : Nat.Prime 16321232566384278762128872046593 :=
  certify (a := 5) (fs := [(2,62), (3,1), (7,2), (33029,1), (728921,1)]) (by decide) (primeCons (t := (2,62)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,2)) p7 (primeCons (t := (33029,1)) p33029 (primeCons (t := (728921,1)) p728921 primeNil))))) (by decide +kernel)
private theorem p20996222055683394346272012894209 : Nat.Prime 20996222055683394346272012894209 :=
  certify (a := 3) (fs := [(2,65), (7,1), (6563,1), (12387709,1)]) (by decide) (primeCons (t := (2,65)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (6563,1)) p6563 (primeCons (t := (12387709,1)) p12387709 primeNil)))) (by decide +kernel)
private theorem p28698379454968302282449681907713 : Nat.Prime 28698379454968302282449681907713 :=
  certify (a := 3) (fs := [(2,63), (457,1), (6808500077,1)]) (by decide) (primeCons (t := (2,63)) p2 (primeCons (t := (457,1)) p457 (primeCons (t := (6808500077,1)) p6808500077 primeNil))) (by decide +kernel)
private theorem p44718322827662676906898020630529 : Nat.Prime 44718322827662676906898020630529 :=
  certify (a := 13) (fs := [(2,64), (3,1), (7,1), (107,1), (4831,1), (223319,1)]) (by decide) (primeCons (t := (2,64)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (107,1)) p107 (primeCons (t := (4831,1)) p4831 (primeCons (t := (223319,1)) p223319 primeNil)))))) (by decide +kernel)
private theorem p48963697701324940401065915842561 : Nat.Prime 48963697701324940401065915842561 :=
  certify (a := 17) (fs := [(2,64), (3,1), (5,1), (176955158069,1)]) (by decide) (primeCons (t := (2,64)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (176955158069,1)) p176955158069 primeNil)))) (by decide +kernel)
private theorem p62988666167769606057690711195649 : Nat.Prime 62988666167769606057690711195649 :=
  certify (a := 13) (fs := [(2,64), (3,1), (43,1), (26469941357,1)]) (by decide) (primeCons (t := (2,64)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (43,1)) p43 (primeCons (t := (26469941357,1)) p26469941357 primeNil)))) (by decide +kernel)
private theorem p86095138365984041375661054492673 : Nat.Prime 86095138365984041375661054492673 :=
  certify (a := 5) (fs := [(2,65), (3,1), (19031,1), (40873897,1)]) (by decide) (primeCons (t := (2,65)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (19031,1)) p19031 (primeCons (t := (40873897,1)) p40873897 primeNil)))) (by decide +kernel)
private theorem p134154968483596773275126477094913 : Nat.Prime 134154968483596773275126477094913 :=
  certify (a := 5) (fs := [(2,65), (3,1), (43,1), (547,1), (51532357,1)]) (by decide) (primeCons (t := (2,65)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (43,1)) p43 (primeCons (t := (547,1)) p547 (primeCons (t := (51532357,1)) p51532357 primeNil))))) (by decide +kernel)
private theorem p146891093104251522364303390801921 : Nat.Prime 146891093104251522364303390801921 :=
  certify (a := 11) (fs := [(2,69), (3,1), (5,1), (127,1), (130626347,1)]) (by decide) (primeCons (t := (2,69)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (127,1)) p127 (primeCons (t := (130626347,1)) p130626347 primeNil))))) (by decide +kernel)
private theorem p188965998506204956992644533190657 : Nat.Prime 188965998506204956992644533190657 :=
  certify (a := 3) (fs := [(2,66), (89,1), (149,1), (3697,1), (52237,1)]) (by decide) (primeCons (t := (2,66)) p2 (primeCons (t := (89,1)) p89 (primeCons (t := (149,1)) p149 (primeCons (t := (3697,1)) p3697 (primeCons (t := (52237,1)) p52237 primeNil))))) (by decide +kernel)
private theorem p258285415099907478998796375949313 : Nat.Prime 258285415099907478998796375949313 :=
  certify (a := 3) (fs := [(2,67), (7,2), (103,1), (229,1), (283,1), (5351,1)]) (by decide) (primeCons (t := (2,67)) p2 (primeCons (t := (7,2)) p7 (primeCons (t := (103,1)) p103 (primeCons (t := (229,1)) p229 (primeCons (t := (283,1)) p283 (primeCons (t := (5351,1)) p5351 primeNil)))))) (by decide +kernel)
private theorem p402464905450901000289821688594433 : Nat.Prime 402464905450901000289821688594433 :=
  certify (a := 5) (fs := [(2,69), (3,1), (7,1), (29,1), (1361,1), (822589,1)]) (by decide) (primeCons (t := (2,69)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (29,1)) p29 (primeCons (t := (1361,1)) p1361 (primeCons (t := (822589,1)) p822589 primeNil)))))) (by decide +kernel)
private theorem p440673279319690542864624963813377 : Nat.Prime 440673279319690542864624963813377 :=
  certify (a := 3) (fs := [(2,67), (2236781,1), (1335007,1)]) (by decide) (primeCons (t := (2,67)) p2 (primeCons (t := (2236781,1)) p2236781 (primeCons (t := (1335007,1)) p1335007 primeNil))) (by decide +kernel)
private theorem p566897995518836231906818114191361 : Nat.Prime 566897995518836231906818114191361 :=
  certify (a := 13) (fs := [(2,67), (3,1), (5,1), (11,1), (337,1), (3023,1), (22853,1)]) (by decide) (primeCons (t := (2,67)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (5,1)) p5 (primeCons (t := (11,1)) p11 (primeCons (t := (337,1)) p337 (primeCons (t := (3023,1)) p3023 (primeCons (t := (22853,1)) p22853 primeNil))))))) (by decide +kernel)
private theorem p774856245303706933716310390996993 : Nat.Prime 774856245303706933716310390996993 :=
  certify (a := 5) (fs := [(2,71), (3,1), (163,1), (6607,1), (101573,1)]) (by decide) (primeCons (t := (2,71)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (163,1)) p163 (primeCons (t := (6607,1)) p6607 (primeCons (t := (101573,1)) p101573 primeNil))))) (by decide +kernel)
private theorem p1207394716363328325455921767514113 : Nat.Prime 1207394716363328325455921767514113 :=
  certify (a := 23) (fs := [(2,69), (3,5), (109,1), (77223023,1)]) (by decide) (primeCons (t := (2,69)) p2 (primeCons (t := (3,5)) p3 (primeCons (t := (109,1)) p109 (primeCons (t := (77223023,1)) p77223023 primeNil)))) (by decide +kernel)
private theorem p1322019837961285237882720037634049 : Nat.Prime 1322019837961285237882720037634049 :=
  certify (a := 34) (fs := [(2,70), (3,1), (7,1), (1367,1), (39007711,1)]) (by decide) (primeCons (t := (2,70)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (1367,1)) p1367 (primeCons (t := (39007711,1)) p39007711 primeNil))))) (by decide +kernel)
private theorem p1700693986597681828492974061780993 : Nat.Prime 1700693986597681828492974061780993 :=
  certify (a := 7) (fs := [(2,69), (3,2), (13,1), (101,1), (521,1), (467963,1)]) (by decide) (primeCons (t := (2,69)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (101,1)) p101 (primeCons (t := (521,1)) p521 (primeCons (t := (467963,1)) p467963 primeNil)))))) (by decide +kernel)
private theorem p2324568735949490028822247040352257 : Nat.Prime 2324568735949490028822247040352257 :=
  certify (a := 3) (fs := [(2,69), (67447,1), (58386179,1)]) (by decide) (primeCons (t := (2,69)) p2 (primeCons (t := (67447,1)) p67447 (primeCons (t := (58386179,1)) p58386179 primeNil))) (by decide +kernel)
private theorem p3622184149220440350457039251570689 : Nat.Prime 3622184149220440350457039251570689 :=
  certify (a := 3) (fs := [(2,72), (134587,1), (5699119,1)]) (by decide) (primeCons (t := (2,72)) p2 (primeCons (t := (134587,1)) p134587 (primeCons (t := (5699119,1)) p5699119 primeNil))) (by decide +kernel)
private theorem p3966059513899203404717486459846657 : Nat.Prime 3966059513899203404717486459846657 :=
  certify (a := 3) (fs := [(2,72), (191,1), (9341,1), (470731,1)]) (by decide) (primeCons (t := (2,72)) p2 (primeCons (t := (191,1)) p191 (primeCons (t := (9341,1)) p9341 (primeCons (t := (470731,1)) p470731 primeNil)))) (by decide +kernel)
private theorem p5102081959858568320428738512683009 : Nat.Prime 5102081959858568320428738512683009 :=
  certify (a := 7) (fs := [(2,73), (3,1), (10133,1), (17770451,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (10133,1)) p10133 (primeCons (t := (17770451,1)) p17770451 primeNil)))) (by decide +kernel)
private theorem p6973706207924618246003014150127617 : Nat.Prime 6973706207924618246003014150127617 :=
  certify (a := 7) (fs := [(2,73), (3,3), (27347032049,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (3,3)) p3 (primeCons (t := (27347032049,1)) p27347032049 primeNil))) (by decide +kernel)
private theorem p10866552449021362598437575576256513 : Nat.Prime 10866552449021362598437575576256513 :=
  certify (a := 5) (fs := [(2,72), (3,1), (7,1), (61627,1), (1778041,1)]) (by decide) (primeCons (t := (2,72)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (61627,1)) p61627 (primeCons (t := (1778041,1)) p1778041 primeNil))))) (by decide +kernel)
private theorem p11898178541910116705881593414156289 : Nat.Prime 11898178541910116705881593414156289 :=
  certify (a := 14) (fs := [(2,76), (3,1), (13,1), (59,1), (613,1), (111641,1)]) (by decide) (primeCons (t := (2,76)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (13,1)) p13 (primeCons (t := (59,1)) p59 (primeCons (t := (613,1)) p613 (primeCons (t := (111641,1)) p111641 primeNil)))))) (by decide +kernel)
private theorem p15306245879594594427217694118903809 : Nat.Prime 15306245879594594427217694118903809 :=
  certify (a := 3) (fs := [(2,73), (11,1), (22669,1), (6499111,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (22669,1)) p22669 (primeCons (t := (6499111,1)) p6499111 primeNil)))) (by decide +kernel)
private theorem p20921118624057196726981221163204609 : Nat.Prime 20921118624057196726981221163204609 :=
  certify (a := 7) (fs := [(2,73), (3,1), (738369865333,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (738369865333,1)) p738369865333 primeNil))) (by decide +kernel)
private theorem p32599657348145509719889875482705921 : Nat.Prime 32599657348145509719889875482705921 :=
  certify (a := 3) (fs := [(2,73), (5,1), (17,1), (61,1), (24439,1), (27239,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (17,1)) p17 (primeCons (t := (61,1)) p61 (primeCons (t := (24439,1)) p24439 (primeCons (t := (27239,1)) p27239 primeNil)))))) (by decide +kernel)
private theorem p35694535626212031498897484054265857 : Nat.Prime 35694535626212031498897484054265857 :=
  certify (a := 5) (fs := [(2,73), (3,1), (4271,1), (294958711,1)]) (by decide) (primeCons (t := (2,73)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (4271,1)) p4271 (primeCons (t := (294958711,1)) p294958711 primeNil)))) (by decide +kernel)
private theorem p45918737639794369708987186432442369 : Nat.Prime 45918737639794369708987186432442369 :=
  certify (a := 3) (fs := [(2,74), (7177,1), (338709451,1)]) (by decide) (primeCons (t := (2,74)) p2 (primeCons (t := (7177,1)) p7177 (primeCons (t := (338709451,1)) p338709451 primeNil))) (by decide +kernel)
private theorem p62763355875486691451918154429628417 : Nat.Prime 62763355875486691451918154429628417 :=
  certify (a := 5) (fs := [(2,75), (3,2), (269,1), (686217347,1)]) (by decide) (primeCons (t := (2,75)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (269,1)) p269 (primeCons (t := (686217347,1)) p686217347 primeNil)))) (by decide +kernel)
private theorem p97798972045277110393620423296155649 : Nat.Prime 97798972045277110393620423296155649 :=
  certify (a := 3) (fs := [(2,75), (47,1), (55079090113,1)]) (by decide) (primeCons (t := (2,75)) p2 (primeCons (t := (47,1)) p47 (primeCons (t := (55079090113,1)) p55079090113 primeNil))) (by decide +kernel)
private theorem p107083606880591154220600485281267713 : Nat.Prime 107083606880591154220600485281267713 :=
  certify (a := 5) (fs := [(2,77), (3,2), (7,1), (17,1), (3673,1), (180137,1)]) (by decide) (primeCons (t := (2,77)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (7,1)) p7 (primeCons (t := (17,1)) p17 (primeCons (t := (3673,1)) p3673 (primeCons (t := (180137,1)) p180137 primeNil)))))) (by decide +kernel)
private theorem p137756212919628672184070780848439297 : Nat.Prime 137756212919628672184070780848439297 :=
  certify (a := 3) (fs := [(2,75), (3646376594747,1)]) (by decide) (primeCons (t := (2,75)) p2 (primeCons (t := (3646376594747,1)) p3646376594747 primeNil)) (by decide +kernel)
private theorem p188290067627328989788602478008205313 : Nat.Prime 188290067627328989788602478008205313 :=
  certify (a := 3) (fs := [(2,77), (73,1), (997,1), (3557,1), (4813,1)]) (by decide) (primeCons (t := (2,77)) p2 (primeCons (t := (73,1)) p73 (primeCons (t := (997,1)) p997 (primeCons (t := (3557,1)) p3557 (primeCons (t := (4813,1)) p4813 primeNil))))) (by decide +kernel)
private theorem p293396916136700246613709284607787009 : Nat.Prime 293396916136700246613709284607787009 :=
  certify (a := 3) (fs := [(2,77), (7,1), (443,1), (691,1), (937,1), (967,1)]) (by decide) (primeCons (t := (2,77)) p2 (primeCons (t := (7,1)) p7 (primeCons (t := (443,1)) p443 (primeCons (t := (691,1)) p691 (primeCons (t := (937,1)) p937 (primeCons (t := (967,1)) p967 primeNil)))))) (by decide +kernel)
private theorem p321250820647515860304970944423657473 : Nat.Prime 321250820647515860304970944423657473 :=
  certify (a := 3) (fs := [(2,77), (241,1), (521,1), (2693,1), (6287,1)]) (by decide) (primeCons (t := (2,77)) p2 (primeCons (t := (241,1)) p241 (primeCons (t := (521,1)) p521 (primeCons (t := (2693,1)) p2693 (primeCons (t := (6287,1)) p6287 primeNil))))) (by decide +kernel)
private theorem p413268638763381709443904244788756481 : Nat.Prime 413268638763381709443904244788756481 :=
  certify (a := 3) (fs := [(2,78), (5,1), (23773,1), (11503733,1)]) (by decide) (primeCons (t := (2,78)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (23773,1)) p23773 (primeCons (t := (11503733,1)) p11503733 primeNil)))) (by decide +kernel)
private theorem p564870202895587384836472012240060417 : Nat.Prime 564870202895587384836472012240060417 :=
  certify (a := 5) (fs := [(2,77), (3,1), (1245999147851,1)]) (by decide) (primeCons (t := (2,77)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (1245999147851,1)) p1245999147851 primeNil))) (by decide +kernel)
private theorem p880190748411763012843097968938582017 : Nat.Prime 880190748411763012843097968938582017 :=
  certify (a := 3) (fs := [(2,78), (13,1), (65183,1), (3436841,1)]) (by decide) (primeCons (t := (2,78)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (65183,1)) p65183 (primeCons (t := (3436841,1)) p3436841 primeNil)))) (by decide +kernel)
private theorem p963752461946023242646304892148252673 : Nat.Prime 963752461946023242646304892148252673 :=
  certify (a := 3) (fs := [(2,81), (439,1), (907969649,1)]) (by decide) (primeCons (t := (2,81)) p2 (primeCons (t := (439,1)) p439 (primeCons (t := (907969649,1)) p907969649 primeNil))) (by decide +kernel)
private theorem p1239805916303141080892569997994360833 : Nat.Prime 1239805916303141080892569997994360833 :=
  certify (a := 3) (fs := [(2,79), (13,1), (157775910353,1)]) (by decide) (primeCons (t := (2,79)) p2 (primeCons (t := (13,1)) p13 (primeCons (t := (157775910353,1)) p157775910353 primeNil))) (by decide +kernel)
private theorem p1694610608715323026997811650972614657 : Nat.Prime 1694610608715323026997811650972614657 :=
  certify (a := 5) (fs := [(2,82), (3,2), (3571,1), (10903801,1)]) (by decide) (primeCons (t := (2,82)) p2 (primeCons (t := (3,2)) p3 (primeCons (t := (3571,1)) p3571 (primeCons (t := (10903801,1)) p10903801 primeNil)))) (by decide +kernel)
private theorem p2640572245248284991090151170443837441 : Nat.Prime 2640572245248284991090151170443837441 :=
  certify (a := 3) (fs := [(2,80), (5,1), (7,1), (241,1), (258948449,1)]) (by decide) (primeCons (t := (2,80)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (7,1)) p7 (primeCons (t := (241,1)) p241 (primeCons (t := (258948449,1)) p258948449 primeNil))))) (by decide +kernel)
private theorem p2891257385842905431217373193143582721 : Nat.Prime 2891257385842905431217373193143582721 :=
  certify (a := 3) (fs := [(2,81), (5,1), (199,1), (229,1), (5248057,1)]) (by decide) (primeCons (t := (2,81)) p2 (primeCons (t := (5,1)) p5 (primeCons (t := (199,1)) p199 (primeCons (t := (229,1)) p229 (primeCons (t := (5248057,1)) p5248057 primeNil))))) (by decide +kernel)
private theorem p3719417748962011515830946363082801153 : Nat.Prime 3719417748962011515830946363082801153 :=
  certify (a := 5) (fs := [(2,80), (3,1), (37,1), (61,1), (454383437,1)]) (by decide) (primeCons (t := (2,80)) p2 (primeCons (t := (3,1)) p3 (primeCons (t := (37,1)) p37 (primeCons (t := (61,1)) p61 (primeCons (t := (454383437,1)) p454383437 primeNil))))) (by decide +kernel)
private theorem p8673772157627848210860519171756654593 : Nat.Prime 8673772157627848210860519171756654593 :=
  certify (a := 3) (fs := [(2,82), (11,1), (173,1), (193,1), (1321,1), (3697,1)]) (by decide) (primeCons (t := (2,82)) p2 (primeCons (t := (11,1)) p11 (primeCons (t := (173,1)) p173 (primeCons (t := (193,1)) p193 (primeCons (t := (1321,1)) p1321 (primeCons (t := (3697,1)) p3697 primeNil)))))) (by decide +kernel)
private theorem hi0_0 : T 0 0 ≤ 2 := by rw [A229610Lower.start0]
private theorem hi0_1 : T 0 1 ≤ 7 := upper_step hi0_0 p7 (by decide +kernel)
private theorem hi0_2 : T 0 2 ≤ 23 := upper_step hi0_1 p23 (by decide +kernel)
private theorem hi0_3 : T 0 3 ≤ 71 := upper_step hi0_2 p71 (by decide +kernel)
private theorem hi0_4 : T 0 4 ≤ 223 := upper_step hi0_3 p223 (by decide +kernel)
private theorem hi0_5 : T 0 5 ≤ 673 := upper_step hi0_4 p673 (by decide +kernel)
private theorem hi0_6 : T 0 6 ≤ 2027 := upper_step hi0_5 p2027 (by decide +kernel)
private theorem hi0_7 : T 0 7 ≤ 6089 := upper_step hi0_6 p6089 (by decide +kernel)
private theorem hi0_8 : T 0 8 ≤ 18269 := upper_step hi0_7 p18269 (by decide +kernel)
private theorem hi0_9 : T 0 9 ≤ 54829 := upper_step hi0_8 p54829 (by decide +kernel)
private theorem hi0_10 : T 0 10 ≤ 164503 := upper_step hi0_9 p164503 (by decide +kernel)
private theorem hi0_11 : T 0 11 ≤ 493523 := upper_step hi0_10 p493523 (by decide +kernel)
private theorem hi0_12 : T 0 12 ≤ 1480571 := upper_step hi0_11 p1480571 (by decide +kernel)
private theorem hi0_13 : T 0 13 ≤ 4441721 := upper_step hi0_12 p4441721 (by decide +kernel)
private theorem hi0_14 : T 0 14 ≤ 13325171 := upper_step hi0_13 p13325171 (by decide +kernel)
private theorem hi0_15 : T 0 15 ≤ 39975553 := upper_step hi0_14 p39975553 (by decide +kernel)
private theorem hi0_16 : T 0 16 ≤ 119926691 := upper_step hi0_15 p119926691 (by decide +kernel)
private theorem hi0_17 : T 0 17 ≤ 359780077 := upper_step hi0_16 p359780077 (by decide +kernel)
private theorem hi0_18 : T 0 18 ≤ 1079340313 := upper_step hi0_17 p1079340313 (by decide +kernel)
private theorem hi0_19 : T 0 19 ≤ 3238020943 := upper_step hi0_18 p3238020943 (by decide +kernel)
private theorem hi0_20 : T 0 20 ≤ 9714062893 := upper_step hi0_19 p9714062893 (by decide +kernel)
private theorem hi0_21 : T 0 21 ≤ 29142188683 := upper_step hi0_20 p29142188683 (by decide +kernel)
private theorem hi0_22 : T 0 22 ≤ 87426566057 := upper_step hi0_21 p87426566057 (by decide +kernel)
private theorem hi0_23 : T 0 23 ≤ 262279698173 := upper_step hi0_22 p262279698173 (by decide +kernel)
private theorem hi0_24 : T 0 24 ≤ 786839094529 := upper_step hi0_23 p786839094529 (by decide +kernel)
private theorem hi0_25 : T 0 25 ≤ 2360517283627 := upper_step hi0_24 p2360517283627 (by decide +kernel)
private theorem hi0_26 : T 0 26 ≤ 7081551850897 := upper_step hi0_25 p7081551850897 (by decide +kernel)
private theorem hi0_27 : T 0 27 ≤ 21244655552873 := upper_step hi0_26 p21244655552873 (by decide +kernel)
private theorem hi0_28 : T 0 28 ≤ 63733966658689 := upper_step hi0_27 p63733966658689 (by decide +kernel)
private theorem hi0_29 : T 0 29 ≤ 191201899977281 := upper_step hi0_28 p191201899977281 (by decide +kernel)
private theorem hi0_30 : T 0 30 ≤ 573605699933953 := upper_step hi0_29 p573605699933953 (by decide +kernel)
private theorem hi0_31 : T 0 31 ≤ 1720817099805697 := upper_step hi0_30 p1720817099805697 (by decide +kernel)
private theorem hi0_32 : T 0 32 ≤ 5162451299506177 := upper_step hi0_31 p5162451299506177 (by decide +kernel)
private theorem hi0_33 : T 0 33 ≤ 15487353898811393 := upper_step hi0_32 p15487353898811393 (by decide +kernel)
private theorem hi0_34 : T 0 34 ≤ 46462061696647169 := upper_step hi0_33 p46462061696647169 (by decide +kernel)
private theorem hi0_35 : T 0 35 ≤ 139386185090826241 := upper_step hi0_34 p139386185090826241 (by decide +kernel)
private theorem hi0_36 : T 0 36 ≤ 418158555272839169 := upper_step hi0_35 p418158555272839169 (by decide +kernel)
private theorem hi0_37 : T 0 37 ≤ 1254475665843945473 := upper_step hi0_36 p1254475665843945473 (by decide +kernel)
private theorem hi0_38 : T 0 38 ≤ 3763426997557002241 := upper_step hi0_37 p3763426997557002241 (by decide +kernel)
private theorem hi0_39 : T 0 39 ≤ 11290280992700366849 := upper_step hi0_38 p11290280992700366849 (by decide +kernel)
private theorem hi0_40 : T 0 40 ≤ 33870842978105294849 := upper_step hi0_39 p33870842978105294849 (by decide +kernel)
private theorem hi0_41 : T 0 41 ≤ 101612528937352560641 := upper_step hi0_40 p101612528937352560641 (by decide +kernel)
private theorem hi0_42 : T 0 42 ≤ 304837586818902786049 := upper_step hi0_41 p304837586818902786049 (by decide +kernel)
private theorem hi0_43 : T 0 43 ≤ 914512760477646323713 := upper_step hi0_42 p914512760477646323713 (by decide +kernel)
private theorem hi0_44 : T 0 44 ≤ 2743538281434818019329 := upper_step hi0_43 p2743538281434818019329 (by decide +kernel)
private theorem hi0_45 : T 0 45 ≤ 8230614844321633927169 := upper_step hi0_44 p8230614844321633927169 (by decide +kernel)
private theorem hi0_46 : T 0 46 ≤ 24691844533035768741889 := upper_step hi0_45 p24691844533035768741889 (by decide +kernel)
private theorem hi0_47 : T 0 47 ≤ 74075533599330644525057 := upper_step hi0_46 p74075533599330644525057 (by decide +kernel)
private theorem hi0_48 : T 0 48 ≤ 222226600798163732267009 := upper_step hi0_47 p222226600798163732267009 (by decide +kernel)
private theorem hi0_49 : T 0 49 ≤ 666679802409540762206209 := upper_step hi0_48 p666679802409540762206209 (by decide +kernel)
private theorem hi0_50 : T 0 50 ≤ 2000039407238517891268609 := upper_step hi0_49 p2000039407238517891268609 (by decide +kernel)
private theorem hi0_51 : T 0 51 ≤ 6000118221731496592408577 := upper_step hi0_50 p6000118221731496592408577 (by decide +kernel)
private theorem hi0_52 : T 0 52 ≤ 18000354665247266335358977 := upper_step hi0_51 p18000354665247266335358977 (by decide +kernel)
private theorem hi0_53 : T 0 53 ≤ 54001063995983691564187649 := upper_step hi0_52 p54001063995983691564187649 (by decide +kernel)
private theorem hi0_54 : T 0 54 ≤ 162003191990009360459759617 := upper_step hi0_53 p162003191990009360459759617 (by decide +kernel)
private theorem hi0_55 : T 0 55 ≤ 486009575972209512448786433 := upper_step hi0_54 p486009575972209512448786433 (by decide +kernel)
private theorem hi0_56 : T 0 56 ≤ 1458028727927465323949719553 := upper_step hi0_55 p1458028727927465323949719553 (by decide +kernel)
private theorem hi0_57 : T 0 57 ≤ 4374086183783521871756001281 := upper_step hi0_56 p4374086183783521871756001281 (by decide +kernel)
private theorem hi0_58 : T 0 58 ≤ 13122258551567864297288630273 := upper_step hi0_57 p13122258551567864297288630273 (by decide +kernel)
private theorem hi0_59 : T 0 59 ≤ 39366775654789161284785930241 := upper_step hi0_58 p39366775654789161284785930241 (by decide +kernel)
private theorem hi0_60 : T 0 60 ≤ 118100326965952750923192205313 := upper_step hi0_59 p118100326965952750923192205313 (by decide +kernel)
private theorem hi0_61 : T 0 61 ≤ 354300980914359441804262113281 := upper_step hi0_60 p354300980914359441804262113281 (by decide +kernel)
private theorem hi0_62 : T 0 62 ≤ 1062902942746392974738531024897 := upper_step hi0_61 p1062902942746392974738531024897 (by decide +kernel)
private theorem hi0_63 : T 0 63 ≤ 3188708828245519992490930733057 := upper_step hi0_62 p3188708828245519992490930733057 (by decide +kernel)
private theorem hi0_64 : T 0 64 ≤ 9566126484969450121403375288321 := upper_step hi0_63 p9566126484969450121403375288321 (by decide +kernel)
private theorem hi0_65 : T 0 65 ≤ 28698379454968302282449681907713 := upper_step hi0_64 p28698379454968302282449681907713 (by decide +kernel)
private theorem hi0_66 : T 0 66 ≤ 86095138365984041375661054492673 := upper_step hi0_65 p86095138365984041375661054492673 (by decide +kernel)
private theorem hi0_67 : T 0 67 ≤ 258285415099907478998796375949313 := upper_step hi0_66 p258285415099907478998796375949313 (by decide +kernel)
private theorem hi0_68 : T 0 68 ≤ 774856245303706933716310390996993 := upper_step hi0_67 p774856245303706933716310390996993 (by decide +kernel)
private theorem hi0_69 : T 0 69 ≤ 2324568735949490028822247040352257 := upper_step hi0_68 p2324568735949490028822247040352257 (by decide +kernel)
private theorem hi0_70 : T 0 70 ≤ 6973706207924618246003014150127617 := upper_step hi0_69 p6973706207924618246003014150127617 (by decide +kernel)
private theorem hi0_71 : T 0 71 ≤ 20921118624057196726981221163204609 := upper_step hi0_70 p20921118624057196726981221163204609 (by decide +kernel)
private theorem hi0_72 : T 0 72 ≤ 62763355875486691451918154429628417 := upper_step hi0_71 p62763355875486691451918154429628417 (by decide +kernel)
private theorem hi0_73 : T 0 73 ≤ 188290067627328989788602478008205313 := upper_step hi0_72 p188290067627328989788602478008205313 (by decide +kernel)
private theorem hi0_74 : T 0 74 ≤ 564870202895587384836472012240060417 := upper_step hi0_73 p564870202895587384836472012240060417 (by decide +kernel)
private theorem hi0_75 : T 0 75 ≤ 1694610608715323026997811650972614657 := upper_step hi0_74 p1694610608715323026997811650972614657 (by decide +kernel)
private theorem hi1_0 : T 1 0 ≤ 3 := by rw [A229610Lower.start1]
private theorem hi1_1 : T 1 1 ≤ 11 := upper_step hi1_0 p11 (by decide +kernel)
private theorem hi1_2 : T 1 2 ≤ 37 := upper_step hi1_1 p37 (by decide +kernel)
private theorem hi1_3 : T 1 3 ≤ 113 := upper_step hi1_2 p113 (by decide +kernel)
private theorem hi1_4 : T 1 4 ≤ 347 := upper_step hi1_3 p347 (by decide +kernel)
private theorem hi1_5 : T 1 5 ≤ 1049 := upper_step hi1_4 p1049 (by decide +kernel)
private theorem hi1_6 : T 1 6 ≤ 3163 := upper_step hi1_5 p3163 (by decide +kernel)
private theorem hi1_7 : T 1 7 ≤ 9491 := upper_step hi1_6 p9491 (by decide +kernel)
private theorem hi1_8 : T 1 8 ≤ 28477 := upper_step hi1_7 p28477 (by decide +kernel)
private theorem hi1_9 : T 1 9 ≤ 85439 := upper_step hi1_8 p85439 (by decide +kernel)
private theorem hi1_10 : T 1 10 ≤ 256337 := upper_step hi1_9 p256337 (by decide +kernel)
private theorem hi1_11 : T 1 11 ≤ 769019 := upper_step hi1_10 p769019 (by decide +kernel)
private theorem hi1_12 : T 1 12 ≤ 2307059 := upper_step hi1_11 p2307059 (by decide +kernel)
private theorem hi1_13 : T 1 13 ≤ 6921179 := upper_step hi1_12 p6921179 (by decide +kernel)
private theorem hi1_14 : T 1 14 ≤ 20763541 := upper_step hi1_13 p20763541 (by decide +kernel)
private theorem hi1_15 : T 1 15 ≤ 62290633 := upper_step hi1_14 p62290633 (by decide +kernel)
private theorem hi1_16 : T 1 16 ≤ 186871907 := upper_step hi1_15 p186871907 (by decide +kernel)
private theorem hi1_17 : T 1 17 ≤ 560615723 := upper_step hi1_16 p560615723 (by decide +kernel)
private theorem hi1_18 : T 1 18 ≤ 1681847191 := upper_step hi1_17 p1681847191 (by decide +kernel)
private theorem hi1_19 : T 1 19 ≤ 5045541577 := upper_step hi1_18 p5045541577 (by decide +kernel)
private theorem hi1_20 : T 1 20 ≤ 15136624739 := upper_step hi1_19 p15136624739 (by decide +kernel)
private theorem hi1_21 : T 1 21 ≤ 45409874221 := upper_step hi1_20 p45409874221 (by decide +kernel)
private theorem hi1_22 : T 1 22 ≤ 136229622677 := upper_step hi1_21 p136229622677 (by decide +kernel)
private theorem hi1_23 : T 1 23 ≤ 408688868051 := upper_step hi1_22 p408688868051 (by decide +kernel)
private theorem hi1_24 : T 1 24 ≤ 1226066604179 := upper_step hi1_23 p1226066604179 (by decide +kernel)
private theorem hi1_25 : T 1 25 ≤ 3678199812557 := upper_step hi1_24 p3678199812557 (by decide +kernel)
private theorem hi1_26 : T 1 26 ≤ 11034599437733 := upper_step hi1_25 p11034599437733 (by decide +kernel)
private theorem hi1_27 : T 1 27 ≤ 33103798313249 := upper_step hi1_26 p33103798313249 (by decide +kernel)
private theorem hi1_28 : T 1 28 ≤ 99311394940897 := upper_step hi1_27 p99311394940897 (by decide +kernel)
private theorem hi1_29 : T 1 29 ≤ 297934184826881 := upper_step hi1_28 p297934184826881 (by decide +kernel)
private theorem hi1_30 : T 1 30 ≤ 893802554492417 := upper_step hi1_29 p893802554492417 (by decide +kernel)
private theorem hi1_31 : T 1 31 ≤ 2681407663485953 := upper_step hi1_30 p2681407663485953 (by decide +kernel)
private theorem hi1_32 : T 1 32 ≤ 8044222990510081 := upper_step hi1_31 p8044222990510081 (by decide +kernel)
private theorem hi1_33 : T 1 33 ≤ 24132668971614209 := upper_step hi1_32 p24132668971614209 (by decide +kernel)
private theorem hi1_34 : T 1 34 ≤ 72398006915104769 := upper_step hi1_33 p72398006915104769 (by decide +kernel)
private theorem hi1_35 : T 1 35 ≤ 217194020746559489 := upper_step hi1_34 p217194020746559489 (by decide +kernel)
private theorem hi1_36 : T 1 36 ≤ 651582062244659201 := upper_step hi1_35 p651582062244659201 (by decide +kernel)
private theorem hi1_37 : T 1 37 ≤ 1954746186744201217 := upper_step hi1_36 p1954746186744201217 (by decide +kernel)
private theorem hi1_38 : T 1 38 ≤ 5864238560242040833 := upper_step hi1_37 p5864238560242040833 (by decide +kernel)
private theorem hi1_39 : T 1 39 ≤ 17592715680757579777 := upper_step hi1_38 p17592715680757579777 (by decide +kernel)
private theorem hi1_40 : T 1 40 ≤ 52778147042943827969 := upper_step hi1_39 p52778147042943827969 (by decide +kernel)
private theorem hi1_41 : T 1 41 ≤ 158334441129133473793 := upper_step hi1_40 p158334441129133473793 (by decide +kernel)
private theorem hi1_42 : T 1 42 ≤ 475003323388272836609 := upper_step hi1_41 p475003323388272836609 (by decide +kernel)
private theorem hi1_43 : T 1 43 ≤ 1425009970167905517569 := upper_step hi1_42 p1425009970167905517569 (by decide +kernel)
private theorem hi1_44 : T 1 44 ≤ 4275029910524654518273 := upper_step hi1_43 p4275029910524654518273 (by decide +kernel)
private theorem hi1_45 : T 1 45 ≤ 12825089731599733358593 := upper_step hi1_44 p12825089731599733358593 (by decide +kernel)
private theorem hi1_46 : T 1 46 ≤ 38475269194915164192769 := upper_step hi1_45 p38475269194915164192769 (by decide +kernel)
private theorem hi1_47 : T 1 47 ≤ 115425807585467047084033 := upper_step hi1_46 p115425807585467047084033 (by decide +kernel)
private theorem hi1_48 : T 1 48 ≤ 346277422757741171048449 := upper_step hi1_47 p346277422757741171048449 (by decide +kernel)
private theorem hi1_49 : T 1 49 ≤ 1038832268280645216632833 := upper_step hi1_48 p1038832268280645216632833 (by decide +kernel)
private theorem hi1_50 : T 1 50 ≤ 3116496804891413673148417 := upper_step hi1_49 p3116496804891413673148417 (by decide +kernel)
private theorem hi1_51 : T 1 51 ≤ 9349490414868854577561601 := upper_step hi1_50 p9349490414868854577561601 (by decide +kernel)
private theorem hi1_52 : T 1 52 ≤ 28048471244712116848951297 := upper_step hi1_51 p28048471244712116848951297 (by decide +kernel)
private theorem hi1_53 : T 1 53 ≤ 84145413735130309058363393 := upper_step hi1_52 p84145413735130309058363393 (by decide +kernel)
private theorem hi1_54 : T 1 54 ≤ 252436241207396436384153601 := upper_step hi1_53 p252436241207396436384153601 (by decide +kernel)
private theorem hi1_55 : T 1 55 ≤ 757308723625144796407922689 := upper_step hi1_54 p757308723625144796407922689 (by decide +kernel)
private theorem hi1_56 : T 1 56 ≤ 2271926170894011737686671361 := upper_step hi1_55 p2271926170894011737686671361 (by decide +kernel)
private theorem hi1_57 : T 1 57 ≤ 6815778512729323009147404289 := upper_step hi1_56 p6815778512729323009147404289 (by decide +kernel)
private theorem hi1_58 : T 1 58 ≤ 20447335538410897208997052417 := upper_step hi1_57 p20447335538410897208997052417 (by decide +kernel)
private theorem hi1_59 : T 1 59 ≤ 61342006616547742718183342081 := upper_step hi1_58 p61342006616547742718183342081 (by decide +kernel)
private theorem hi1_60 : T 1 60 ≤ 184026019853750511014711918593 := upper_step hi1_59 p184026019853750511014711918593 (by decide +kernel)
private theorem hi1_61 : T 1 61 ≤ 552078059579193873959579811841 := upper_step hi1_60 p552078059579193873959579811841 (by decide +kernel)
private theorem hi1_62 : T 1 62 ≤ 1656234178739166888947573850113 := upper_step hi1_61 p1656234178739166888947573850113 (by decide +kernel)
private theorem hi1_63 : T 1 63 ≤ 4968702536280911349596098134017 := upper_step hi1_62 p4968702536280911349596098134017 (by decide +kernel)
private theorem hi1_64 : T 1 64 ≤ 14906107608925744397119987384321 := upper_step hi1_63 p14906107608925744397119987384321 (by decide +kernel)
private theorem hi1_65 : T 1 65 ≤ 44718322827662676906898020630529 := upper_step hi1_64 p44718322827662676906898020630529 (by decide +kernel)
private theorem hi1_66 : T 1 66 ≤ 134154968483596773275126477094913 := upper_step hi1_65 p134154968483596773275126477094913 (by decide +kernel)
private theorem hi1_67 : T 1 67 ≤ 402464905450901000289821688594433 := upper_step hi1_66 p402464905450901000289821688594433 (by decide +kernel)
private theorem hi1_68 : T 1 68 ≤ 1207394716363328325455921767514113 := upper_step hi1_67 p1207394716363328325455921767514113 (by decide +kernel)
private theorem hi1_69 : T 1 69 ≤ 3622184149220440350457039251570689 := upper_step hi1_68 p3622184149220440350457039251570689 (by decide +kernel)
private theorem hi1_70 : T 1 70 ≤ 10866552449021362598437575576256513 := upper_step hi1_69 p10866552449021362598437575576256513 (by decide +kernel)
private theorem hi1_71 : T 1 71 ≤ 32599657348145509719889875482705921 := upper_step hi1_70 p32599657348145509719889875482705921 (by decide +kernel)
private theorem hi1_72 : T 1 72 ≤ 97798972045277110393620423296155649 := upper_step hi1_71 p97798972045277110393620423296155649 (by decide +kernel)
private theorem hi1_73 : T 1 73 ≤ 293396916136700246613709284607787009 := upper_step hi1_72 p293396916136700246613709284607787009 (by decide +kernel)
private theorem hi1_74 : T 1 74 ≤ 880190748411763012843097968938582017 := upper_step hi1_73 p880190748411763012843097968938582017 (by decide +kernel)
private theorem hi1_75 : T 1 75 ≤ 2640572245248284991090151170443837441 := upper_step hi1_74 p2640572245248284991090151170443837441 (by decide +kernel)
private theorem hi2_0 : T 2 0 ≤ 5 := by rw [A229610Lower.start2]
private theorem hi2_1 : T 2 1 ≤ 17 := upper_step hi2_0 p17 (by decide +kernel)
private theorem hi2_2 : T 2 2 ≤ 53 := upper_step hi2_1 p53 (by decide +kernel)
private theorem hi2_3 : T 2 3 ≤ 163 := upper_step hi2_2 p163 (by decide +kernel)
private theorem hi2_4 : T 2 4 ≤ 491 := upper_step hi2_3 p491 (by decide +kernel)
private theorem hi2_5 : T 2 5 ≤ 1481 := upper_step hi2_4 p1481 (by decide +kernel)
private theorem hi2_6 : T 2 6 ≤ 4447 := upper_step hi2_5 p4447 (by decide +kernel)
private theorem hi2_7 : T 2 7 ≤ 13367 := upper_step hi2_6 p13367 (by decide +kernel)
private theorem hi2_8 : T 2 8 ≤ 40111 := upper_step hi2_7 p40111 (by decide +kernel)
private theorem hi2_9 : T 2 9 ≤ 120349 := upper_step hi2_8 p120349 (by decide +kernel)
private theorem hi2_10 : T 2 10 ≤ 361069 := upper_step hi2_9 p361069 (by decide +kernel)
private theorem hi2_11 : T 2 11 ≤ 1083211 := upper_step hi2_10 p1083211 (by decide +kernel)
private theorem hi2_12 : T 2 12 ≤ 3249641 := upper_step hi2_11 p3249641 (by decide +kernel)
private theorem hi2_13 : T 2 13 ≤ 9748927 := upper_step hi2_12 p9748927 (by decide +kernel)
private theorem hi2_14 : T 2 14 ≤ 29246797 := upper_step hi2_13 p29246797 (by decide +kernel)
private theorem hi2_15 : T 2 15 ≤ 87740407 := upper_step hi2_14 p87740407 (by decide +kernel)
private theorem hi2_16 : T 2 16 ≤ 263221229 := upper_step hi2_15 p263221229 (by decide +kernel)
private theorem hi2_17 : T 2 17 ≤ 789663709 := upper_step hi2_16 p789663709 (by decide +kernel)
private theorem hi2_18 : T 2 18 ≤ 2368991137 := upper_step hi2_17 p2368991137 (by decide +kernel)
private theorem hi2_19 : T 2 19 ≤ 7106973469 := upper_step hi2_18 p7106973469 (by decide +kernel)
private theorem hi2_20 : T 2 20 ≤ 21320920421 := upper_step hi2_19 p21320920421 (by decide +kernel)
private theorem hi2_21 : T 2 21 ≤ 63962761267 := upper_step hi2_20 p63962761267 (by decide +kernel)
private theorem hi2_22 : T 2 22 ≤ 191888283869 := upper_step hi2_21 p191888283869 (by decide +kernel)
private theorem hi2_23 : T 2 23 ≤ 575664851609 := upper_step hi2_22 p575664851609 (by decide +kernel)
private theorem hi2_24 : T 2 24 ≤ 1726994554841 := upper_step hi2_23 p1726994554841 (by decide +kernel)
private theorem hi2_25 : T 2 25 ≤ 5180983664551 := upper_step hi2_24 p5180983664551 (by decide +kernel)
private theorem hi2_26 : T 2 26 ≤ 15542950993721 := upper_step hi2_25 p15542950993721 (by decide +kernel)
private theorem hi2_27 : T 2 27 ≤ 46628852981201 := upper_step hi2_26 p46628852981201 (by decide +kernel)
private theorem hi2_28 : T 2 28 ≤ 139886558944897 := upper_step hi2_27 p139886558944897 (by decide +kernel)
private theorem hi2_29 : T 2 29 ≤ 419659676841857 := upper_step hi2_28 p419659676841857 (by decide +kernel)
private theorem hi2_30 : T 2 30 ≤ 1258979030538241 := upper_step hi2_29 p1258979030538241 (by decide +kernel)
private theorem hi2_31 : T 2 31 ≤ 3776937091630081 := upper_step hi2_30 p3776937091630081 (by decide +kernel)
private theorem hi2_32 : T 2 32 ≤ 11330811274903553 := upper_step hi2_31 p11330811274903553 (by decide +kernel)
private theorem hi2_33 : T 2 33 ≤ 33992433824997377 := upper_step hi2_32 p33992433824997377 (by decide +kernel)
private theorem hi2_34 : T 2 34 ≤ 101977301475360769 := upper_step hi2_33 p101977301475360769 (by decide +kernel)
private theorem hi2_35 : T 2 35 ≤ 305931904429719553 := upper_step hi2_34 p305931904429719553 (by decide +kernel)
private theorem hi2_36 : T 2 36 ≤ 917795713298464769 := upper_step hi2_35 p917795713298464769 (by decide +kernel)
private theorem hi2_37 : T 2 37 ≤ 2753387139969318913 := upper_step hi2_36 p2753387139969318913 (by decide +kernel)
private theorem hi2_38 : T 2 38 ≤ 8260161419956191233 := upper_step hi2_37 p8260161419956191233 (by decide +kernel)
private theorem hi2_39 : T 2 39 ≤ 24780484260051025921 := upper_step hi2_38 p24780484260051025921 (by decide +kernel)
private theorem hi2_40 : T 2 40 ≤ 74341452780832555009 := upper_step hi2_39 p74341452780832555009 (by decide +kernel)
private theorem hi2_41 : T 2 41 ≤ 223024358342900318209 := upper_step hi2_40 p223024358342900318209 (by decide +kernel)
private theorem hi2_42 : T 2 42 ≤ 669073075039572590593 := upper_step hi2_41 p669073075039572590593 (by decide +kernel)
private theorem hi2_43 : T 2 43 ≤ 2007219225135092334593 := upper_step hi2_42 p2007219225135092334593 (by decide +kernel)
private theorem hi2_44 : T 2 44 ≤ 6021657675472385867777 := upper_step hi2_43 p6021657675472385867777 (by decide +kernel)
private theorem hi2_45 : T 2 45 ≤ 18064973026479434629121 := upper_step hi2_44 p18064973026479434629121 (by decide +kernel)
private theorem hi2_46 : T 2 46 ≤ 54194919080198513098753 := upper_step hi2_45 p54194919080198513098753 (by decide +kernel)
private theorem hi2_47 : T 2 47 ≤ 162584757245766679920641 := upper_step hi2_46 p162584757245766679920641 (by decide +kernel)
private theorem hi2_48 : T 2 48 ≤ 487754271737506198192129 := upper_step hi2_47 p487754271737506198192129 (by decide +kernel)
private theorem hi2_49 : T 2 49 ≤ 1463262815223926027714561 := upper_step hi2_48 p1463262815223926027714561 (by decide +kernel)
private theorem hi2_50 : T 2 50 ≤ 4389788445683322955235329 := upper_step hi2_49 p4389788445683322955235329 (by decide +kernel)
private theorem hi2_51 : T 2 51 ≤ 13169365337112641028489217 := upper_step hi2_50 p13169365337112641028489217 (by decide +kernel)
private theorem hi2_52 : T 2 52 ≤ 39508096011892076945866753 := upper_step hi2_51 p39508096011892076945866753 (by decide +kernel)
private theorem hi2_53 : T 2 53 ≤ 118524288036890091674664961 := upper_step hi2_52 p118524288036890091674664961 (by decide +kernel)
private theorem hi2_54 : T 2 54 ≤ 355572864111303593721593857 := upper_step hi2_53 p355572864111303593721593857 (by decide +kernel)
private theorem hi2_55 : T 2 55 ≤ 1066718592357132466743410689 := upper_step hi2_54 p1066718592357132466743410689 (by decide +kernel)
private theorem hi2_56 : T 2 56 ≤ 3200155777093352448413663233 := upper_step hi2_55 p3200155777093352448413663233 (by decide +kernel)
private theorem hi2_57 : T 2 57 ≤ 9600467331303701243284684801 := upper_step hi2_56 p9600467331303701243284684801 (by decide +kernel)
private theorem hi2_58 : T 2 58 ≤ 28801401994050715318302539777 := upper_step hi2_57 p28801401994050715318302539777 (by decide +kernel)
private theorem hi2_59 : T 2 59 ≤ 86404205982440376331059331073 := upper_step hi2_58 p86404205982440376331059331073 (by decide +kernel)
private theorem hi2_60 : T 2 60 ≤ 259212617959715035167701598209 := upper_step hi2_59 p259212617959715035167701598209 (by decide +kernel)
private theorem hi2_61 : T 2 61 ≤ 777637853879217163097142722561 := upper_step hi2_60 p777637853879217163097142722561 (by decide +kernel)
private theorem hi2_62 : T 2 62 ≤ 2332913561643127866438310690817 := upper_step hi2_61 p2332913561643127866438310690817 (by decide +kernel)
private theorem hi2_63 : T 2 63 ≤ 6998740685027958387958817488897 := upper_step hi2_62 p6998740685027958387958817488897 (by decide +kernel)
private theorem hi2_64 : T 2 64 ≤ 20996222055683394346272012894209 := upper_step hi2_63 p20996222055683394346272012894209 (by decide +kernel)
private theorem hi2_65 : T 2 65 ≤ 62988666167769606057690711195649 := upper_step hi2_64 p62988666167769606057690711195649 (by decide +kernel)
private theorem hi2_66 : T 2 66 ≤ 188965998506204956992644533190657 := upper_step hi2_65 p188965998506204956992644533190657 (by decide +kernel)
private theorem hi2_67 : T 2 67 ≤ 566897995518836231906818114191361 := upper_step hi2_66 p566897995518836231906818114191361 (by decide +kernel)
private theorem hi2_68 : T 2 68 ≤ 1700693986597681828492974061780993 := upper_step hi2_67 p1700693986597681828492974061780993 (by decide +kernel)
private theorem hi2_69 : T 2 69 ≤ 5102081959858568320428738512683009 := upper_step hi2_68 p5102081959858568320428738512683009 (by decide +kernel)
private theorem hi2_70 : T 2 70 ≤ 15306245879594594427217694118903809 := upper_step hi2_69 p15306245879594594427217694118903809 (by decide +kernel)
private theorem hi2_71 : T 2 71 ≤ 45918737639794369708987186432442369 := upper_step hi2_70 p45918737639794369708987186432442369 (by decide +kernel)
private theorem hi2_72 : T 2 72 ≤ 137756212919628672184070780848439297 := upper_step hi2_71 p137756212919628672184070780848439297 (by decide +kernel)
private theorem hi2_73 : T 2 73 ≤ 413268638763381709443904244788756481 := upper_step hi2_72 p413268638763381709443904244788756481 (by decide +kernel)
private theorem hi2_74 : T 2 74 ≤ 1239805916303141080892569997994360833 := upper_step hi2_73 p1239805916303141080892569997994360833 (by decide +kernel)
private theorem hi2_75 : T 2 75 ≤ 3719417748962011515830946363082801153 := upper_step hi2_74 p3719417748962011515830946363082801153 (by decide +kernel)
private theorem hi3_0 : T 3 0 ≤ 13 := by rw [A229610Lower.start3]
private theorem hi3_1 : T 3 1 ≤ 41 := upper_step hi3_0 p41 (by decide +kernel)
private theorem hi3_2 : T 3 2 ≤ 127 := upper_step hi3_1 p127 (by decide +kernel)
private theorem hi3_3 : T 3 3 ≤ 383 := upper_step hi3_2 p383 (by decide +kernel)
private theorem hi3_4 : T 3 4 ≤ 1151 := upper_step hi3_3 p1151 (by decide +kernel)
private theorem hi3_5 : T 3 5 ≤ 3457 := upper_step hi3_4 p3457 (by decide +kernel)
private theorem hi3_6 : T 3 6 ≤ 10391 := upper_step hi3_5 p10391 (by decide +kernel)
private theorem hi3_7 : T 3 7 ≤ 31177 := upper_step hi3_6 p31177 (by decide +kernel)
private theorem hi3_8 : T 3 8 ≤ 93553 := upper_step hi3_7 p93553 (by decide +kernel)
private theorem hi3_9 : T 3 9 ≤ 280673 := upper_step hi3_8 p280673 (by decide +kernel)
private theorem hi3_10 : T 3 10 ≤ 842021 := upper_step hi3_9 p842021 (by decide +kernel)
private theorem hi3_11 : T 3 11 ≤ 2526077 := upper_step hi3_10 p2526077 (by decide +kernel)
private theorem hi3_12 : T 3 12 ≤ 7578239 := upper_step hi3_11 p7578239 (by decide +kernel)
private theorem hi3_13 : T 3 13 ≤ 22734737 := upper_step hi3_12 p22734737 (by decide +kernel)
private theorem hi3_14 : T 3 14 ≤ 68204249 := upper_step hi3_13 p68204249 (by decide +kernel)
private theorem hi3_15 : T 3 15 ≤ 204612757 := upper_step hi3_14 p204612757 (by decide +kernel)
private theorem hi3_16 : T 3 16 ≤ 613838293 := upper_step hi3_15 p613838293 (by decide +kernel)
private theorem hi3_17 : T 3 17 ≤ 1841514887 := upper_step hi3_16 p1841514887 (by decide +kernel)
private theorem hi3_18 : T 3 18 ≤ 5524544681 := upper_step hi3_17 p5524544681 (by decide +kernel)
private theorem hi3_19 : T 3 19 ≤ 16573634053 := upper_step hi3_18 p16573634053 (by decide +kernel)
private theorem hi3_20 : T 3 20 ≤ 49720902163 := upper_step hi3_19 p49720902163 (by decide +kernel)
private theorem hi3_21 : T 3 21 ≤ 149162706499 := upper_step hi3_20 p149162706499 (by decide +kernel)
private theorem hi3_22 : T 3 22 ≤ 447488119501 := upper_step hi3_21 p447488119501 (by decide +kernel)
private theorem hi3_23 : T 3 23 ≤ 1342464358519 := upper_step hi3_22 p1342464358519 (by decide +kernel)
private theorem hi3_24 : T 3 24 ≤ 4027393075579 := upper_step hi3_23 p4027393075579 (by decide +kernel)
private theorem hi3_25 : T 3 25 ≤ 12082179226961 := upper_step hi3_24 p12082179226961 (by decide +kernel)
private theorem hi3_26 : T 3 26 ≤ 36246537681889 := upper_step hi3_25 p36246537681889 (by decide +kernel)
private theorem hi3_27 : T 3 27 ≤ 108739613046593 := upper_step hi3_26 p108739613046593 (by decide +kernel)
private theorem hi3_28 : T 3 28 ≤ 326218839142913 := upper_step hi3_27 p326218839142913 (by decide +kernel)
private theorem hi3_29 : T 3 29 ≤ 978656517431297 := upper_step hi3_28 p978656517431297 (by decide +kernel)
private theorem hi3_30 : T 3 30 ≤ 2935969552309249 := upper_step hi3_29 p2935969552309249 (by decide +kernel)
private theorem hi3_31 : T 3 31 ≤ 8807908656947201 := upper_step hi3_30 p8807908656947201 (by decide +kernel)
private theorem hi3_32 : T 3 32 ≤ 26423725970931713 := upper_step hi3_31 p26423725970931713 (by decide +kernel)
private theorem hi3_33 : T 3 33 ≤ 79271177913434113 := upper_step hi3_32 p79271177913434113 (by decide +kernel)
private theorem hi3_34 : T 3 34 ≤ 237813533740367873 := upper_step hi3_33 p237813533740367873 (by decide +kernel)
private theorem hi3_35 : T 3 35 ≤ 713440601226084353 := upper_step hi3_34 p713440601226084353 (by decide +kernel)
private theorem hi3_36 : T 3 36 ≤ 2140321803691098113 := upper_step hi3_35 p2140321803691098113 (by decide +kernel)
private theorem hi3_37 : T 3 37 ≤ 6420965411088498689 := upper_step hi3_36 p6420965411088498689 (by decide +kernel)
private theorem hi3_38 : T 3 38 ≤ 19262896233315827713 := upper_step hi3_37 p19262896233315827713 (by decide +kernel)
private theorem hi3_39 : T 3 39 ≤ 57788688700148809729 := upper_step hi3_38 p57788688700148809729 (by decide +kernel)
private theorem hi3_40 : T 3 40 ≤ 173366066102258368513 := upper_step hi3_39 p173366066102258368513 (by decide +kernel)
private theorem hi3_41 : T 3 41 ≤ 520098198309660786689 := upper_step hi3_40 p520098198309660786689 (by decide +kernel)
private theorem hi3_42 : T 3 42 ≤ 1560294594939317125121 := upper_step hi3_41 p1560294594939317125121 (by decide +kernel)
private theorem hi3_43 : T 3 43 ≤ 4680883784820635729921 := upper_step hi3_42 p4680883784820635729921 (by decide +kernel)
private theorem hi3_44 : T 3 44 ≤ 14042651354520962990081 := upper_step hi3_43 p14042651354520962990081 (by decide +kernel)
private theorem hi3_45 : T 3 45 ≤ 42127954063889306484737 := upper_step hi3_44 p42127954063889306484737 (by decide +kernel)
private theorem hi3_46 : T 3 46 ≤ 126383862194193360224257 := upper_step hi3_45 p126383862194193360224257 (by decide +kernel)
private theorem hi3_47 : T 3 47 ≤ 379151586585431938957313 := upper_step hi3_46 p379151586585431938957313 (by decide +kernel)
private theorem hi3_48 : T 3 48 ≤ 1137454759763167764545537 := upper_step hi3_47 p1137454759763167764545537 (by decide +kernel)
private theorem hi3_49 : T 3 49 ≤ 3412364279302697433169921 := upper_step hi3_48 p3412364279302697433169921 (by decide +kernel)
private theorem hi3_50 : T 3 50 ≤ 10237092838076317578559489 := upper_step hi3_49 p10237092838076317578559489 (by decide +kernel)
private theorem hi3_51 : T 3 51 ≤ 30711278514321311712411649 := upper_step hi3_50 p30711278514321311712411649 (by decide +kernel)
private theorem hi3_52 : T 3 52 ≤ 92133835544168999881277441 := upper_step hi3_51 p92133835544168999881277441 (by decide +kernel)
private theorem hi3_53 : T 3 53 ≤ 276401506632823658992631809 := upper_step hi3_52 p276401506632823658992631809 (by decide +kernel)
private theorem hi3_54 : T 3 54 ≤ 829204519902270889163489281 := upper_step hi3_53 p829204519902270889163489281 (by decide +kernel)
private theorem hi3_55 : T 3 55 ≤ 2487613559718071666558894081 := upper_step hi3_54 p2487613559718071666558894081 (by decide +kernel)
private theorem hi3_56 : T 3 56 ≤ 7462840679184614297161433089 := upper_step hi3_55 p7462840679184614297161433089 (by decide +kernel)
private theorem hi3_57 : T 3 57 ≤ 22388522037742994075833860097 := upper_step hi3_56 p22388522037742994075833860097 (by decide +kernel)
private theorem hi3_58 : T 3 58 ≤ 67165566113274018223775285249 := upper_step hi3_57 p67165566113274018223775285249 (by decide +kernel)
private theorem hi3_59 : T 3 59 ≤ 201496698343118689598561058817 := upper_step hi3_58 p201496698343118689598561058817 (by decide +kernel)
private theorem hi3_60 : T 3 60 ≤ 604490095032886890903541645313 := upper_step hi3_59 p604490095032886890903541645313 (by decide +kernel)
private theorem hi3_61 : T 3 61 ≤ 1813470285124024945811975569409 := upper_step hi3_60 p1813470285124024945811975569409 (by decide +kernel)
private theorem hi3_62 : T 3 62 ≤ 5440410855429144451913965633537 := upper_step hi3_61 p5440410855429144451913965633537 (by decide +kernel)
private theorem hi3_63 : T 3 63 ≤ 16321232566384278762128872046593 := upper_step hi3_62 p16321232566384278762128872046593 (by decide +kernel)
private theorem hi3_64 : T 3 64 ≤ 48963697701324940401065915842561 := upper_step hi3_63 p48963697701324940401065915842561 (by decide +kernel)
private theorem hi3_65 : T 3 65 ≤ 146891093104251522364303390801921 := upper_step hi3_64 p146891093104251522364303390801921 (by decide +kernel)
private theorem hi3_66 : T 3 66 ≤ 440673279319690542864624963813377 := upper_step hi3_65 p440673279319690542864624963813377 (by decide +kernel)
private theorem hi3_67 : T 3 67 ≤ 1322019837961285237882720037634049 := upper_step hi3_66 p1322019837961285237882720037634049 (by decide +kernel)
private theorem hi3_68 : T 3 68 ≤ 3966059513899203404717486459846657 := upper_step hi3_67 p3966059513899203404717486459846657 (by decide +kernel)
private theorem hi3_69 : T 3 69 ≤ 11898178541910116705881593414156289 := upper_step hi3_68 p11898178541910116705881593414156289 (by decide +kernel)
private theorem hi3_70 : T 3 70 ≤ 35694535626212031498897484054265857 := upper_step hi3_69 p35694535626212031498897484054265857 (by decide +kernel)
private theorem hi3_71 : T 3 71 ≤ 107083606880591154220600485281267713 := upper_step hi3_70 p107083606880591154220600485281267713 (by decide +kernel)
private theorem hi3_72 : T 3 72 ≤ 321250820647515860304970944423657473 := upper_step hi3_71 p321250820647515860304970944423657473 (by decide +kernel)
private theorem hi3_73 : T 3 73 ≤ 963752461946023242646304892148252673 := upper_step hi3_72 p963752461946023242646304892148252673 (by decide +kernel)
private theorem hi3_74 : T 3 74 ≤ 2891257385842905431217373193143582721 := upper_step hi3_73 p2891257385842905431217373193143582721 (by decide +kernel)
private theorem hi3_75 : T 3 75 ≤ 8673772157627848210860519171756654593 := upper_step hi3_74 p8673772157627848210860519171756654593 (by decide +kernel)
end A229610Upper

open OMA.S_oeis_a229610 in
theorem OMA.solution : OMA.R_oeis_a229610_R1.H2 := by
  intro i
  fin_cases i
  · change (T 0 75 : ℝ)/3^(76:ℕ) < (0.928656 : ℝ)*(1-(3:ℝ)/100000000)
    have h : (T 0 75 : ℝ) ≤ 1694610608715323026997811650972614657 := by exact_mod_cast A229610Upper.hi0_75
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right h (by positivity)) ?_
    norm_num
  · change (T 1 75 : ℝ)/3^(76:ℕ) < (1.447048 : ℝ)*(1-(3:ℝ)/100000000)
    have h : (T 1 75 : ℝ) ≤ 2640572245248284991090151170443837441 := by exact_mod_cast A229610Upper.hi1_75
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right h (by positivity)) ?_
    norm_num
  · change (T 2 75 : ℝ)/3^(76:ℕ) < (2.038261 : ℝ)*(1-(3:ℝ)/100000000)
    have h : (T 2 75 : ℝ) ≤ 3719417748962011515830946363082801153 := by exact_mod_cast A229610Upper.hi2_75
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right h (by positivity)) ?_
    norm_num
  · change (T 3 75 : ℝ)/3^(76:ℕ) < (4.753272 : ℝ)*(1-(3:ℝ)/100000000)
    have h : (T 3 75 : ℝ) ≤ 8673772157627848210860519171756654593 := by exact_mod_cast A229610Upper.hi3_75
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right h (by positivity)) ?_
    norm_num
