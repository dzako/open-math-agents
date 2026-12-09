import OMAStatements.S_mo_419171
import Mathlib

theorem KeyL {X : Type} [AddCommGroup X] [Module ℝ X] (D : Set X)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • x + (1 - θ) • y ∈ D)
    (h φ : X → ℝ)
    (hh : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → h (θ • x + (1 - θ) • y) ≤ θ * h x + (1 - θ) * h y)
    (hφ : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → φ (θ • x + (1 - θ) • y) ≤ θ * φ x + (1 - θ) * φ y)
    (H : ∀ z ∈ D, φ z ≤ 0 → 0 ≤ h z) (x y : X) (hx : x ∈ D) (hy : y ∈ D)
    (hpx : 0 < φ x) (hpy : φ y < 0) : -h x / φ x ≤ h y / (-φ y) := by
  set θ := -φ y / (φ x - φ y) with hθ
  have hpos : 0 < φ x - φ y := by linarith
  have h0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
  have h1 : θ ≤ 1 := by rw [div_le_one hpos]; linarith
  have h1' : 1 - θ = φ x / (φ x - φ y) := by rw [hθ]; field_simp; ring
  have hz := hD x hx y hy θ h0 h1
  have e1 := hφ x hx y hy θ h0 h1
  have e2 := hh x hx y hy θ h0 h1
  have e3 : θ * φ x + (1 - θ) * φ y = 0 := by rw [h1', hθ]; field_simp; ring
  have e4 := H _ hz (by linarith)
  have e5 : 0 ≤ θ * h x + (1 - θ) * h y := by linarith
  rw [h1', hθ] at e5
  have e6 : 0 ≤ -φ y * h x + φ x * h y := by
    have : -φ y / (φ x - φ y) * h x + φ x / (φ x - φ y) * h y = (-φ y * h x + φ x * h y) / (φ x - φ y) := by
      field_simp
    rw [this] at e5
    exact (div_nonneg_iff.mp e5).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hpos))
  rw [div_le_div_iff₀ hpx (by linarith)]
  nlinarith

theorem LemL {X : Type} [AddCommGroup X] [Module ℝ X] (D : Set X)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • x + (1 - θ) • y ∈ D)
    (h φ : X → ℝ)
    (hh : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → h (θ • x + (1 - θ) • y) ≤ θ * h x + (1 - θ) * h y)
    (hφ : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → φ (θ • x + (1 - θ) • y) ≤ θ * φ x + (1 - θ) * φ y)
    (H : ∀ z ∈ D, φ z ≤ 0 → 0 ≤ h z) (y0 : X) (hy0 : y0 ∈ D) (hy0' : φ y0 < 0) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ D, 0 ≤ h x + m * φ x := by
  set S : Set ℝ := insert 0 {r | ∃ x ∈ D, 0 < φ x ∧ r = -h x / φ x}
  have hS : ∀ y ∈ D, φ y < 0 → ∀ r ∈ S, r ≤ h y / (-φ y) := by
    intro y hy hpy r hr
    rcases hr with rfl | ⟨x, hx, hpx, rfl⟩
    · exact div_nonneg (H y hy hpy.le) (by linarith)
    · exact KeyL D hD h φ hh hφ H x y hx hy hpx hpy
  have hb : BddAbove S := ⟨_, hS y0 hy0 hy0'⟩
  refine ⟨sSup S, le_csSup hb (Set.mem_insert _ _), ?_⟩
  intro x hx
  rcases lt_trichotomy (φ x) 0 with hlt | heq | hgt
  · have := csSup_le (Set.insert_nonempty _ _) (hS x hx hlt)
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  · rw [heq]; simpa using H x hx heq.le
  · have := le_csSup hb (Set.mem_insert_of_mem _ ⟨x, hx, hgt, rfl⟩)
    rw [div_le_iff₀ hgt] at this
    nlinarith

theorem LemE {X : Type} [AddCommGroup X] [Module ℝ X] (h : X → ℝ) (b : X →ₗ[ℝ] ℝ) (d : ℝ)
    (hh : ∀ x y : X, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → h (θ • x + (1 - θ) • y) ≤ θ * h x + (1 - θ) * h y)
    (H : ∀ z, b z + d = 0 → 0 ≤ h z) (x0 : X) (hx0 : b x0 + d = 0) :
    ∃ v : ℝ, ∀ x, 0 ≤ h x + v * (b x + d) := by
  have refl : ∀ y, b ((2:ℝ) • x0 - y) + d = -(b y + d) := by
    intro y; rw [map_sub, map_smul, smul_eq_mul]; linarith
  by_cases hex : ∃ y1, b y1 + d < 0
  · obtain ⟨y1, hy1⟩ := hex
    set T : Set ℝ := {r | ∃ y, b y + d < 0 ∧ r = h y / (-(b y + d))}
    have hD : ∀ x ∈ (Set.univ : Set X), ∀ y ∈ (Set.univ : Set X), ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • x + (1 - θ) • y ∈ (Set.univ : Set X) := by
      intros; trivial
    have hφ : ∀ x ∈ (Set.univ : Set X), ∀ y ∈ (Set.univ : Set X), ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (fun z => b z + d) (θ • x + (1 - θ) • y) ≤ θ * (fun z => b z + d) x + (1 - θ) * (fun z => b z + d) y := by
      intro x _ y _ θ _ _
      simp only [map_add, map_smul, smul_eq_mul]; linarith
    have hψ : ∀ x y : X, ∀ θ : ℝ, b (θ • x + (1 - θ) • y) + d = θ * (b x + d) + (1 - θ) * (b y + d) := by
      intro x y θ; simp only [map_add, map_smul, smul_eq_mul]; ring
    have key : ∀ x y, 0 < b x + d → b y + d < 0 → -h x / (b x + d) ≤ h y / (-(b y + d)) := by
      intro x y hx hy
      -- restrict to the segment: apply KeyL on D = univ with phi = psi, using exact zeros
      set θ := -(b y + d) / ((b x + d) - (b y + d)) with hθ
      have hpos : 0 < (b x + d) - (b y + d) := by linarith
      have h0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
      have h1 : θ ≤ 1 := by rw [div_le_one hpos]; linarith
      have h1' : 1 - θ = (b x + d) / ((b x + d) - (b y + d)) := by rw [hθ]; field_simp; ring
      have e3 : θ * (b x + d) + (1 - θ) * (b y + d) = 0 := by rw [h1', hθ]; field_simp; ring
      have e4 := H _ ((hψ x y θ).trans e3)
      have e2 := hh x y θ h0 h1
      have e5 : 0 ≤ θ * h x + (1 - θ) * h y := by linarith
      rw [h1', hθ] at e5
      have e6 : 0 ≤ -(b y + d) * h x + (b x + d) * h y := by
        have : -(b y + d) / ((b x + d) - (b y + d)) * h x + (b x + d) / ((b x + d) - (b y + d)) * h y = (-(b y + d) * h x + (b x + d) * h y) / ((b x + d) - (b y + d)) := by
          field_simp
        rw [this] at e5
        exact (div_nonneg_iff.mp e5).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hpos))
      rw [div_le_div_iff₀ hx (by linarith)]
      nlinarith
    have hx1 : 0 < b ((2:ℝ) • x0 - y1) + d := by rw [refl]; linarith
    have hb : BddBelow T := ⟨-h ((2:ℝ) • x0 - y1) / (b ((2:ℝ) • x0 - y1) + d), by
      rintro r ⟨y, hy, rfl⟩; exact key _ y hx1 hy⟩
    have hne : T.Nonempty := ⟨_, y1, hy1, rfl⟩
    refine ⟨sInf T, fun x => ?_⟩
    rcases lt_trichotomy (b x + d) 0 with hlt | heq | hgt
    · have := csInf_le hb ⟨x, hlt, rfl⟩
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
    · rw [heq]; simpa using H x heq
    · have := le_csInf hne (by rintro r ⟨y, hy, rfl⟩; exact key x y hgt hy)
      rw [div_le_iff₀ hgt] at this
      nlinarith
  · push Not at hex
    refine ⟨0, fun x => ?_⟩
    have e1 := hex x
    have e2 := hex ((2:ℝ) • x0 - x)
    rw [refl] at e2
    simpa using H x (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg ⟨x0, hgx0, hax0, hbx0⟩ hP
  have cvx : ∀ (F : X → ℝ), ConvexOn ℝ Set.univ F → ∀ x y : X, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → F (θ • x + (1 - θ) • y) ≤ θ * F x + (1 - θ) * F y := by
    intro F hF x y θ h0 h1
    have := hF.2 (Set.mem_univ x) (Set.mem_univ y) h0 (by linarith : (0:ℝ) ≤ 1 - θ) (by ring)
    simpa [smul_eq_mul] using this
  have lin : ∀ (L : X →ₗ[ℝ] ℝ) (e : ℝ) (x y : X) (θ : ℝ), L (θ • x + (1 - θ) • y) + e = θ * (L x + e) + (1 - θ) * (L y + e) := by
    intro L e x y θ; simp only [map_add, map_smul, smul_eq_mul]; ring
  -- step 1
  set D1 : Set X := {x | a x + c ≤ 0 ∧ b x + d = 0}
  have hD1 : ∀ x ∈ D1, ∀ y ∈ D1, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • x + (1 - θ) • y ∈ D1 := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ θ h0 h1
    refine ⟨?_, ?_⟩
    · rw [lin]; nlinarith
    · rw [lin, hx2, hy2]; ring
  obtain ⟨l, hl0, hl⟩ := LemL D1 hD1 (fun x => f x - p) g
    (fun x _ y _ θ h0 h1 => by have := cvx f hf x y θ h0 h1; linarith)
    (fun x _ y _ θ h0 h1 => cvx g hg x y θ h0 h1)
    (fun z hz hgz => by have := hP z hgz hz.1 hz.2; linarith) x0 ⟨hax0, hbx0⟩ hgx0
  -- step 2
  set D2 : Set X := {x | b x + d = 0}
  have hD2 : ∀ x ∈ D2, ∀ y ∈ D2, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • x + (1 - θ) • y ∈ D2 := by
    intro x hx y hy θ h0 h1
    show _ = _
    rw [lin, show b x + d = 0 from hx, show b y + d = 0 from hy]; ring
  have hh2 : ∀ x ∈ D2, ∀ y ∈ D2, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (fun x => f x - p + l * g x) (θ • x + (1 - θ) • y) ≤ θ * (fun x => f x - p + l * g x) x + (1 - θ) * (fun x => f x - p + l * g x) y := by
    intro x _ y _ θ h0 h1
    have e1 := cvx f hf x y θ h0 h1
    have e2 := cvx g hg x y θ h0 h1
    simp only
    nlinarith [mul_le_mul_of_nonneg_left e2 hl0]
  have step2 : ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ D2, 0 ≤ f x - p + l * g x + m * (a x + c) := by
    by_cases hex : ∃ y ∈ D2, a y + c < 0
    · obtain ⟨y0, hy0, hy0'⟩ := hex
      exact LemL D2 hD2 (fun x => f x - p + l * g x) (fun x => a x + c) hh2
        (fun x _ y _ θ _ _ => (lin a c x y θ).le)
        (fun z hz haz => hl z ⟨haz, hz⟩) y0 hy0 hy0'
    · push Not at hex
      refine ⟨0, le_refl _, fun x hx => ?_⟩
      have hx' : (2:ℝ) • x0 - x ∈ D2 := by
        show _ = _
        rw [map_sub, map_smul, smul_eq_mul]; have : b x + d = 0 := hx; linarith
      have e := hex _ hx'
      rw [map_sub, map_smul, smul_eq_mul] at e
      have := hl x ⟨by linarith, hx⟩
      simpa using this
  obtain ⟨m, hm0, hm⟩ := step2
  -- step 3
  obtain ⟨v, hv⟩ := LemE (fun x => f x - p + l * g x + m * (a x + c)) b d
    (fun x y θ h0 h1 => by
      have e1 := cvx f hf x y θ h0 h1
      have e2 := cvx g hg x y θ h0 h1
      have e3 := lin a c x y θ
      rw [e3]
      nlinarith [mul_le_mul_of_nonneg_left e2 hl0])
    (fun z hz => hm z hz) x0 hbx0
  refine ⟨l, m, v, hl0, hm0, fun x => ?_⟩
  have := hv x
  linarith
