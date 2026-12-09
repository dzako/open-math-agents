import OMAStatements.S_mo_477089
import Mathlib

def OMA.latt (n : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | n ∣ z.1 + 2 * z.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change n ∣ a.1 + 2 * a.2 at ha
    change n ∣ b.1 + 2 * b.2 at hb
    change n ∣ (a + b).1 + 2 * (a + b).2
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨k + m, by simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
  neg_mem' := by
    intro a ha
    change n ∣ a.1 + 2 * a.2 at ha
    change n ∣ (-a).1 + 2 * (-a).2
    obtain ⟨k, hk⟩ := ha
    exact ⟨-k, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩

theorem OMA.mem_latt (n : ℤ) (z : ℤ × ℤ) : z ∈ OMA.latt n ↔ n ∣ z.1 + 2 * z.2 := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨OMA.latt 5, fun z => ?_⟩, ⟨OMA.latt 7, fun z => ?_⟩⟩
  · obtain ⟨a, b⟩ := z
    refine existsUnique_of_exists_of_unique ?_ ?_
    · have h : (a + 2 * b) % 5 = 0 ∨ (a + 2 * b) % 5 = 1 ∨ (a + 2 * b) % 5 = 2 ∨
          (a + 2 * b) % 5 = 3 ∨ (a + 2 * b) % 5 = 4 := by omega
      rcases h with h | h | h | h | h
      · exact ⟨((a, b), (0, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.plus], by simp⟩
      · exact ⟨((a - 1, b), (1, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.plus], by simp⟩
      · exact ⟨((a, b - 1), (0, 1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.plus], by simp⟩
      · exact ⟨((a, b + 1), (0, -1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.plus], by ext <;> simp⟩
      · exact ⟨((a + 1, b), (-1, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.plus], by ext <;> simp⟩
    · rintro ⟨⟨l1, l2⟩, ⟨p1, p2⟩⟩ ⟨⟨m1, m2⟩, ⟨r1, r2⟩⟩ ⟨hl, hp, hs⟩ ⟨hm, hr, hs'⟩
      rw [OMA.mem_latt] at hl hm
      simp only [OMA.S_mo_477089.plus, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hr
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hs hs'
      simp only at hl hm
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Prod.mk.injEq, and_true, true_and] <;> omega
  · obtain ⟨a, b⟩ := z
    refine existsUnique_of_exists_of_unique ?_ ?_
    · have h : (a + 2 * b) % 7 = 0 ∨ (a + 2 * b) % 7 = 1 ∨ (a + 2 * b) % 7 = 2 ∨
          (a + 2 * b) % 7 = 3 ∨ (a + 2 * b) % 7 = 4 ∨ (a + 2 * b) % 7 = 5 ∨
          (a + 2 * b) % 7 = 6 := by omega
      rcases h with h | h | h | h | h | h | h
      · exact ⟨((a, b), (0, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by simp⟩
      · exact ⟨((a - 1, b), (1, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by simp⟩
      · exact ⟨((a, b - 1), (0, 1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by simp⟩
      · exact ⟨((a - 1, b - 1), (1, 1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by simp⟩
      · exact ⟨((a + 1, b + 1), (-1, -1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by ext <;> simp⟩
      · exact ⟨((a, b + 1), (0, -1)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by ext <;> simp⟩
      · exact ⟨((a + 1, b), (-1, 0)), by rw [OMA.mem_latt]; simp; omega, by simp [OMA.S_mo_477089.rosette], by ext <;> simp⟩
    · rintro ⟨⟨l1, l2⟩, ⟨p1, p2⟩⟩ ⟨⟨m1, m2⟩, ⟨r1, r2⟩⟩ ⟨hl, hp, hs⟩ ⟨hm, hr, hs'⟩
      rw [OMA.mem_latt] at hl hm
      simp only [OMA.S_mo_477089.rosette, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hr
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hs hs'
      simp only at hl hm
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Prod.mk.injEq, and_true, true_and] <;> omega
