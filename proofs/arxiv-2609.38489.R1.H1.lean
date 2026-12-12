import OMAReductions.R_arxiv_2609_38489_R1

open Finset OMA.S_arxiv_2609_38489

theorem OMA.solution : OMA.R_arxiv_2609_38489_R1.H1 := by
  intro m n k f U V h tree
  induction k generalizing U V with
  | zero =>
    rw [searchable] at tree ⊢
    exact (card_le_card_of_injOn (map f) (fun _ hx => h _ hx) (map_injective f).injOn).trans tree
  | succ k ih =>
    rw [searchable] at tree ⊢
    obtain ⟨t,child⟩ := tree
    let s := univ.filter (fun x => f x ∈ t)
    refine ⟨s,fun a => ih _ _ ?_ (child a)⟩
    intro p hp
    obtain ⟨hu,he⟩ := mem_filter.mp hp
    have eq : p.map f ∩ t = (p ∩ s).map f := by
      ext x
      simp only [mem_inter,mem_map,s,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,ht⟩
        exact ⟨y,⟨hy,ht⟩,rfl⟩
      · rintro ⟨y,⟨hy,ht⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,ht⟩
    exact mem_filter.mpr ⟨h p hu,by rw [eq,card_map]; exact he⟩
