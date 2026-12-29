import CriticalFK.P221ChartMesh

/-! A shared internal raw hierarchy determines entire local depth histories.
The change from its own depth to an even origin retains only a parity bit. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem sameInternal_rawDrawing (C D : UnroutedCaller)
    (he : SameInternalHierarchy C D)
    (hC : RawDirichletReads C.node) (hD : RawDirichletReads D.node) (n : ℕ) :
    rawDrawing C.node.domain C.node.mean C.node.field n =
      rawDrawing D.node.domain D.node.mean D.node.field n := by
  unfold rawDrawing
  apply congrArg closure
  congr 1
  · rw [he.1]
  · apply iUnion_congr
    intro a
    apply iUnion_congr
    intro ha
    have hd := (he.2.2 a).1
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hne, hz⟩
      have hne' := hd ▸ hne
      have hf := sameInternal_halfLayer C D he a
        ⟨(hC a hne).2.1.frontier, (hC a hne).2.1.closure⟩
        ⟨(hD a hne').2.1.frontier, (hD a hne').2.1.closure⟩
      exact ⟨hne', hf ▸ hz⟩
    · rintro ⟨hne, hz⟩
      have hne' := hd.symm ▸ hne
      have hf := sameInternal_halfLayer C D he a
        ⟨(hC a hne').2.1.frontier, (hC a hne').2.1.closure⟩
        ⟨(hD a hne).2.1.frontier, (hD a hne).2.1.closure⟩
      exact ⟨hne', hf.symm ▸ hz⟩

theorem wallSublevel_origin_change (d : DepthReader) (J : AuxiliaryField)
    (root : ℕ) (old new n : ℤ) :
    wallSublevel d J root new n = wallSublevel d J root old (n + new - old) := by
  unfold wallSublevel
  apply iUnion_congr
  intro i
  have he : ((d (comparisonWalls J) root i).toNat : ℤ) - new ≤ n ↔
      ((d (comparisonWalls J) root i).toNat : ℤ) - old ≤ n + new - old := by omega
  rw [he]

theorem finite_histories_with_even_origins (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (origins : ℕ → ℤ) (O : Set ℂ)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ O)).Finite) :
    ∃ evenOrigins : ℕ → ℤ, (∀ s, Even (evenOrigins s)) ∧
      (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
        (evenOrigins s) n) ∩ O)).Finite := by
  refine ⟨fun s => 2 * (origins s / 2), fun s => ⟨origins s / 2, by ring⟩, ?_⟩
  let read (p : (ℤ → Set ℂ) × ℤ) := fun n => p.1 (n - p.2)
  apply ((hf.prod (finite_Icc (0 : ℤ) 1)).image read).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨(_, origins s % 2), ⟨⟨s, rfl⟩, ?_⟩, funext fun n => ?_⟩
  · change 0 ≤ origins s % 2 ∧ origins s % 2 ≤ 1
    omega
  dsimp only [read]
  have he : n + 2 * (origins s / 2) - origins s = n - origins s % 2 := by omega
  rw [wallSublevel_origin_change d (J s) (roots s) (origins s)
    (2 * (origins s / 2)) n, he]

/-- Before the common caller depth no graph wall enters its domain; from
that depth onward its entire raw drawing is common. The raw/full-wall
identification is an explicit premise, including for exterior base sides. -/
theorem finite_histories_of_shared_internal {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (C : ℕ → UnroutedCaller)
    (hcommon : ∀ s, SameInternalHierarchy (C s) (C 0))
    (hR : ∀ s, RawDirichletReads (C s).node)
    (hdisj : ∀ s, Disjoint (points (C s).node.domain)
      (pt ⁻¹' fullWallBall (comparisonWalls (J s)) (roots s) (C s).depth))
    (hraw : ∀ s n, (pt ⁻¹' fullWallBall (comparisonWalls (J s)) (roots s)
        ((C s).depth + n)) ∩ points (C s).node.domain =
      rawDrawing (C s).node.domain (C s).node.mean (C s).node.field n ∩
        points (C s).node.domain)
    (O : Set ℂ) (hO : O ⊆ points (C 0).node.domain) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
        (origins s) n) ∩ O)).Finite := by
  apply finite_histories_with_even_origins d J roots (fun s => ((C s).depth : ℤ)) O
  let F (n : ℤ) : Set ℂ := if 0 ≤ n then
    rawDrawing (C 0).node.domain (C 0).node.mean (C 0).node.field n.toNat ∩ O else ∅
  apply (finite_singleton F).subset
  rintro _ ⟨s, rfl⟩
  apply mem_singleton_iff.mpr
  funext n
  change (pt ⁻¹' wallSublevel d (J s) (roots s) ((C s).depth : ℤ) n) ∩ O = F n
  have hOs : O ⊆ points (C s).node.domain := (hcommon s).1.symm ▸ hO
  by_cases hn : 0 ≤ n
  · have hcast : (((C s).depth + n.toNat : ℕ) : ℤ) - (C s).depth = n := by omega
    have he := wallSublevel_eq_fullWallBall hd (J s) (roots s)
      ((C s).depth + n.toNat) ((C s).depth : ℤ)
    rw [hcast] at he
    rw [he]
    have hloc := congrArg (fun A : Set ℂ => A ∩ O) (hraw s n.toNat)
    have hi (A : Set ℂ) : (A ∩ points (C s).node.domain) ∩ O = A ∩ O := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hOs h.2⟩, h.2⟩⟩
    rw [hi, hi, sameInternal_rawDrawing (C s) (C 0) (hcommon s) (hR s) (hR 0)] at hloc
    exact hloc.trans (if_pos hn).symm
  · have hneg : n < 0 := lt_of_not_ge hn
    change _ = if 0 ≤ n then _ else _
    rw [if_neg hn]
    by_cases hab : 0 ≤ ((C s).depth : ℤ) + n
    · rw [wallSublevel_eq_nat hd _ _ _ _ hab]
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx, hxO⟩
      have hm : (((C s).depth : ℤ) + n).toNat ≤ (C s).depth := by omega
      exact (hdisj s).le_bot ⟨hOs hxO, fullWallBall_mono _ _ hm hx⟩
    · rw [wallSublevel_empty_of_negative _ _ _ _ _ (lt_of_not_ge hab)]
      simp

end CriticalFK.P221
