import OMAStatements.S_mo_203469
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra hcon
  push Not at hcon
  apply hg
  constructor
  intro Z u v huv
  obtain ⟨P, e, a, he, h1⟩ := hcon Z u
  obtain ⟨Q, e', a', he', h2⟩ := hcon P (e ≫ v)
  have h3 : (e' ≫ a) ≫ (f ≫ g) = a' ≫ (f ≫ g) := by
    calc (e' ≫ a) ≫ (f ≫ g) = e' ≫ ((a ≫ f) ≫ g) := by simp only [Category.assoc]
      _ = e' ≫ ((e ≫ u) ≫ g) := by rw [h1]
      _ = e' ≫ ((e ≫ v) ≫ g) := by simp only [Category.assoc, huv]
      _ = (e' ≫ (e ≫ v)) ≫ g := by simp only [Category.assoc]
      _ = (a' ≫ f) ≫ g := by rw [h2]
      _ = a' ≫ (f ≫ g) := by simp only [Category.assoc]
  have h4 : e' ≫ a = a' := (cancel_mono (f ≫ g)).mp h3
  have h5 : (e' ≫ e) ≫ u = (e' ≫ e) ≫ v := by
    calc (e' ≫ e) ≫ u = e' ≫ (e ≫ u) := by simp only [Category.assoc]
      _ = e' ≫ (a ≫ f) := by rw [h1]
      _ = (e' ≫ a) ≫ f := by simp only [Category.assoc]
      _ = a' ≫ f := by rw [h4]
      _ = e' ≫ (e ≫ v) := h2.symm
      _ = (e' ≫ e) ≫ v := by simp only [Category.assoc]
  haveI := he
  haveI := he'
  exact (cancel_epi (e' ≫ e)).mp h5
