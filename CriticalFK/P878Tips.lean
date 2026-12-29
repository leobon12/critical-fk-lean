import CriticalFK.P878Rows

/-! P878: tip units split (descending induction), distinct keys. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P878
open I01

theorem tip_key_cases {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    {κ : S12.CoordinateKey} (hκ : κ ∈ c.key.schema.first) (ht : IsTip κ) :
    (∃ a, (a,0) ∈ c.key.marks ∧ κ = sourceKey a) ∨
    ∃ i p, mosaicPieceAt x P c.key.requests m i = some p ∧ p.request.isSweep = true ∧
      (κ = .sweepLeft (sweepRank (mosaicRequests c.key.requests) i) ∨
       κ = .sweepRight (sweepRank (mosaicRequests c.key.requests) i)) := by
  rcases List.mem_append.mp hκ with h | h
  · right
    obtain ⟨h, hf⟩ := List.mem_filter.mp h
    obtain ⟨⟨a, i⟩, hi, h⟩ := List.mem_flatMap.mp h
    have ha := List.mem_zipIdx_iff_getElem?.mp hi
    obtain ⟨p, hp, hr⟩ := piece_exists (x := x) (P := P) (m := m) ha
    refine ⟨i, p, hp, ?_⟩
    rw [hr]
    cases a <;> simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at h
    case sweep => exact ⟨rfl, h⟩
    all_goals subst h; simp_all [IsTip]
  · left
    obtain ⟨⟨a, j⟩, ha, rfl⟩ := List.mem_map.mp h
    have hj : j = 0 := ht
    subst hj
    exact ⟨a, ha, rfl⟩

/-- Descending induction in time: all tip units split. -/
theorem tips_split {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    {N : IntVec c.key.schema.first.length →ₗ[ℤ] ((b : Fin c.blocks) → IntVec (c.dim b))}
    (hN : ColumnsAt c x P m N)
    (hadj : ∀ i i', Adjacent x P c.key.requests m i i' →
      outerVec c i - outerVec c i' ∈ Splits N)
    (h : ∀ κ ∈ c.key.schema.first, IsTip κ → TipVector c x P m κ)
    (κ : S12.CoordinateKey) (ht : IsTip κ) : keyVec c κ ∈ Splits N := by
  have key (n : ℕ) : ∀ κ, IsTip κ → (Finset.univ.filter fun l : Fin c.key.schema.first.length =>
      keyTime c x P m κ < keyTime c x P m c.key.schema.first[l]).card = n →
      keyVec c κ ∈ Splits N := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro κ ht hn
      by_cases hκ : κ ∈ c.key.schema.first
      · obtain ⟨u, hu, o, ho, hv⟩ := h κ hκ ht
        have hu' : u ∈ Splits N := by
          refine (Submodule.span_le.mpr ?_ : _ ≤ Splits N) hu
          rintro v ⟨κ', ht', hlt, rfl⟩
          by_cases hκ' : κ' ∈ c.key.schema.first
          · refine ih _ ?_ κ' ht' rfl
            rw [← hn]
            obtain ⟨l, hl, he⟩ := List.mem_iff_getElem.mp hκ'
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).mpr
              ⟨⟨l, hl⟩, ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hlt.trans (Finset.mem_filter.mp hk).2⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change _ < keyTime c x P m (c.key.schema.first[l])
              rw [he]; exact hlt
            · intro hk
              have := (Finset.mem_filter.mp hk).2
              change _ < keyTime c x P m (c.key.schema.first[l]) at this
              rw [he] at this
              exact lt_irrefl _ this
          · have h0 : keyVec c κ' = 0 := by
              funext l
              have : c.key.schema.first[l] ≠ κ' := fun h => hκ' (h ▸ List.getElem_mem l.isLt)
              simp only [keyVec, ite_eq_right this, Pi.zero_apply]
            change keyVec c κ' ∈ Splits N
            rw [h0]; exact Submodule.zero_mem _
        have ho' : o ∈ Splits N := by
          refine (Submodule.span_le.mpr ?_ : _ ≤ Splits N) ho
          rintro v ⟨i, i', H, rfl⟩
          exact hadj i i' H
        have hs := splits_of_singlePatch N _ (hv N hN)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs ho') hu'
        simpa using this
      · have h0 : keyVec c κ = 0 := by
          funext l
          have : c.key.schema.first[l] ≠ κ := fun h => hκ (h ▸ List.getElem_mem l.isLt)
          simp only [keyVec, ite_eq_right this, Pi.zero_apply]
        rw [h0]; exact Submodule.zero_mem _
  exact key _ κ ht rfl

/-- The keys of a chart are distinct, so the unit of a position is the unit of its key. -/
theorem keys_nodup {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) : c.key.schema.first.Nodup := by
  have h₁ : (mosaicSchema (mosaicRequests c.key.requests)).first.Nodup := hx.1.2.2.2.2.2.2.2.1
  have hm : c.key.marks.Nodup := by
    rw [← hx.2]
    exact List.nodup_dedup _
  refine List.nodup_append.mpr ⟨h₁.filter _, hm.map ?_, ?_⟩
  · rintro ⟨a, j⟩ ⟨a', j'⟩ h
    simp only [S12.CoordinateKey.freshMark.injEq, Encodable.encode_inj] at h
    exact Prod.ext h.1 h.2
  · rintro κ hκ κ' hκ' rfl
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hκ'
    simp at hκ

theorem keyVec_getElem {c : FiniteChartCode} (hn : c.key.schema.first.Nodup)
    (l : Fin c.key.schema.first.length) :
    keyVec c c.key.schema.first[l] = Pi.single l 1 := by
  funext k
  simp only [keyVec, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => Fin.ext ((List.Nodup.getElem_inj_iff hn).mp h), fun h => by rw [h]⟩

theorem isTip_of_family {κ : S12.CoordinateKey} (h : P553.coordinateFamily κ = 3) : IsTip κ := by
  cases κ <;> simp_all [P553.coordinateFamily, IsTip]

theorem source_family (a : S12.Address) : P553.coordinateFamily (sourceKey a) ≠ 3 := by
  simp [sourceKey, P553.coordinateFamily]

end CriticalFK.P878
