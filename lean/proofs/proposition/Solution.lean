import Target
import Mathlib

open Set Cardinal

private theorem SidonContinuum.realSetCardLE (U : Set ℝ) :
    Cardinal.mk U ≤ continuum := by
  simpa only [Cardinal.mk_real] using (Cardinal.mk_set_le U)

private theorem SidonContinuum.maximalAvoidance
    (S U : Set ℝ) (hU : Cardinal.mk U = continuum) (hout : U ⊆ Sᶜ)
    (hdiag : ∀ x ∈ U, x + x ∉ S)
    (κ : Cardinal) (hκ : κ < continuum)
    (hbad : ∀ a : ℝ, Cardinal.mk {x : ℝ | x ∈ U ∧ a + x ∈ S} ≤ κ) :
    ∃ A : Set ℝ, A ⊆ Sᶜ ∧ Cardinal.mk A = continuum ∧
      ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  classical
  let good : Set (Set ℝ) := {A | A ⊆ U ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S}
  obtain ⟨A, hA⟩ := zorn_subset good (by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun t ht => subset_sUnion_of_mem ht⟩
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
      exact (hc ht).1 hxt
    · intro a ha b hb
      obtain ⟨t, ht, hat⟩ := mem_sUnion.mp ha
      obtain ⟨u, hu, hbu⟩ := mem_sUnion.mp hb
      rcases chain.total ht hu with htu | hut
      · exact (hc hu).2 a (htu hat) b hbu
      · exact (hc ht).2 a hat b (hut hbu))
  have goodA : A ⊆ U ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := hA.prop
  refine ⟨A, goodA.1.trans hout, le_antisymm (SidonContinuum.realSetCardLE A) ?_, goodA.2⟩
  by_contra! hsmall
  let bad (a : A) : Set ℝ := {x | x ∈ U ∧ (a : ℝ) + x ∈ S}
  have hbadUnion : Cardinal.mk (⋃ a, bad a) < continuum := by
    apply (Cardinal.mk_iUnion_le bad).trans_lt
    exact Cardinal.mul_lt_of_lt aleph0_le_continuum hsmall (lt_of_le_of_lt
      (ciSup_le' fun a => hbad a) hκ)
  have hcover : U ⊆ A ∪ ⋃ a, bad a := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · refine Or.inr (by_contra fun hm => hxA ?_)
      have hcross : ∀ a ∈ A, a + x ∉ S := by
        intro a ha hax
        exact hm (mem_iUnion.mpr ⟨⟨a, ha⟩, hx, hax⟩)
      have hi : insert x A ∈ good := by
        refine ⟨insert_subset hx goodA.1, ?_⟩
        intro a ha b hb
        have ha' : a = x ∨ a ∈ A := mem_insert_iff.mp ha
        have hb' : b = x ∨ b ∈ A := mem_insert_iff.mp hb
        rcases ha' with ha' | ha'
        · subst a
          rcases hb' with hb' | hb'
          · subst b
            exact hdiag x hx
          · simpa only [add_comm x b] using hcross b hb'
        · rcases hb' with hb' | hb'
          · subst b
            exact hcross a ha'
          · exact goodA.2 a ha' b hb'
      have hsub : insert x A ⊆ A := hA.le_of_ge hi (subset_insert x A)
      exact hsub (mem_insert x A)
  have hsmallCover := (Cardinal.mk_union_le A (⋃ a, bad a)).trans_lt
    (Cardinal.add_lt_of_lt aleph0_le_continuum hsmall hbadUnion)
  exact (hU.not_lt ((Cardinal.mk_le_mk_of_subset hcover).trans_lt hsmallCover))

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro S hsum hsidon
  by_cases hsmall : Cardinal.mk S < continuum
  · let twice : Set ℝ := {x | x + x ∈ S}
    have htwice : Cardinal.mk twice ≤ Cardinal.mk S := by
      refine Cardinal.mk_le_of_injective (f := fun x : twice => (⟨x.val + x.val, x.property⟩ : S)) ?_
      intro x y h
      apply Subtype.ext
      have heq := congrArg Subtype.val h
      change x.val + x.val = y.val + y.val at heq
      linarith
    have havoid : Cardinal.mk ↥(S ∪ twice) < continuum :=
      (Cardinal.mk_union_le S twice).trans_lt
        (Cardinal.add_lt_of_lt aleph0_le_continuum hsmall (htwice.trans_lt hsmall))
    let U : Set ℝ := (S ∪ twice)ᶜ
    have hU : Cardinal.mk U = continuum := by
      change Cardinal.mk ↥((S ∪ twice)ᶜ : Set ℝ) = continuum
      rw [Cardinal.mk_compl_of_infinite]
      · exact Cardinal.mk_real
      · simpa only [Cardinal.mk_real] using havoid
    refine SidonContinuum.maximalAvoidance S U hU ?_ ?_ (Cardinal.mk S) hsmall ?_
    · exact fun x hx hxs => hx (Or.inl hxs)
    · exact fun x hx hxx => hx (Or.inr hxx)
    · intro a
      refine Cardinal.mk_le_of_injective
        (f := fun x : {x : ℝ | x ∈ U ∧ a + x ∈ S} => (⟨a + x.val, x.property.2⟩ : S)) ?_
      intro x y h
      apply Subtype.ext
      exact add_left_cancel (congrArg Subtype.val h)
  · have hS : Cardinal.mk S = continuum :=
      le_antisymm (SidonContinuum.realSetCardLE S) (le_of_not_gt hsmall)
    have hnon : S.Nontrivial := by
      by_contra hn
      have hs : Cardinal.mk S ≤ 1 := (Set.not_nontrivial_iff.mp hn).cardinalMk_le_one
      exact (one_lt_aleph0.trans aleph0_lt_continuum).not_ge (hS ▸ hs)
    obtain ⟨t, ht, u, hu, htu⟩ := hnon
    let G (v : ℝ) : Set ℝ := {s ∈ S | (v - s) + (v - s) ∉ S}
    let B : Set ℝ := {s ∈ S | (t - s) + (t - s) ∈ S ∧ (u - s) + (u - s) ∈ S}
    have hB : B.Subsingleton := by
      intro s hs s' hs'
      rcases hsidon (t - s + (t - s)) hs.2.1 (u - s' + (u - s')) hs'.2.2
        (t - s' + (t - s')) hs'.2.1 (u - s + (u - s)) hs.2.2 (by ring) with h | h
      · linarith [h.1]
      · exact False.elim (htu (by linarith [h.1]))
    have hv : ∃ v ∈ S, Cardinal.mk (G v) = continuum := by
      by_contra! h
      have ht' := lt_of_le_of_ne (SidonContinuum.realSetCardLE (G t)) (h t ht)
      have hu' := lt_of_le_of_ne (SidonContinuum.realSetCardLE (G u)) (h u hu)
      have cover : S ⊆ (G t ∪ G u) ∪ B := by
        intro s hs
        by_cases hts : t - s + (t - s) ∈ S
        · by_cases hus : u - s + (u - s) ∈ S
          · exact Or.inr ⟨hs, hts, hus⟩
          · exact Or.inl (Or.inr ⟨hs, hus⟩)
        · exact Or.inl (Or.inl ⟨hs, hts⟩)
      have hsmallB : Cardinal.mk B < continuum :=
        hB.cardinalMk_le_one.trans_lt (one_lt_aleph0.trans aleph0_lt_continuum)
      have hsmallUnion := (Cardinal.mk_union_le (G t) (G u)).trans_lt
        (Cardinal.add_lt_of_lt aleph0_le_continuum ht' hu')
      exact hS.not_lt ((Cardinal.mk_le_mk_of_subset cover).trans_lt
        ((Cardinal.mk_union_le (G t ∪ G u) B).trans_lt
          (Cardinal.add_lt_of_lt aleph0_le_continuum hsmallUnion hsmallB)))
    obtain ⟨v, hv, hG⟩ := hv
    let U : Set ℝ := (fun s : ℝ => v - s) '' G v
    have hU : Cardinal.mk U = continuum :=
      (Cardinal.mk_image_eq (by
        intro a b hab
        change v - a = v - b at hab
        linarith)).trans hG
    refine SidonContinuum.maximalAvoidance S U hU ?_ ?_ ℵ₀ aleph0_lt_continuum ?_
    · rintro x ⟨s, hs, rfl⟩ hx
      apply hsum s hs.1 (v - s) hx
      convert hv using 1
      ring
    · rintro x ⟨s, hs, rfl⟩
      exact hs.2
    · intro a
      let bad : Set ℝ := {x | x ∈ U ∧ a + x ∈ S}
      apply le_aleph0_iff_set_countable.mpr
      change bad.Countable
      by_cases hnonempty : bad.Nonempty
      · obtain ⟨x, hx⟩ := hnonempty
        obtain ⟨s, hs, hsx⟩ := hx.1
        have hsub : bad ⊆ {x, v - (a + x)} := by
          intro y hy
          obtain ⟨t, ht, hty⟩ := hy.1
          have hsumEq : t + (a + y) = s + (a + x) := by linarith
          rcases hsidon t ht.1 (a + y) hy.2 s hs.1 (a + x) hx.2 hsumEq with h | h
          · exact Or.inl (by linarith [h.1])
          · exact Or.inr (mem_singleton_iff.mpr (by linarith [h.1]))
        exact ((Set.finite_singleton _).insert _).countable.mono hsub
      · rw [Set.not_nonempty_iff_eq_empty.mp hnonempty]
        exact Set.countable_empty
