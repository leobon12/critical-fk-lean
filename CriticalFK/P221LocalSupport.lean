import CriticalFK.P221Support

/-! The local-wall input which supplies support alongside the reference mask.
Finite occupied-slot depth is retained from `ShieldAt`. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem portion_trace_nonempty (a : DirectedPortion) : a.trace.Nonempty :=
  ⟨a.start, 0, by norm_num [unitInterval], rfl⟩

theorem localArcDepth_finite_iff (d : DepthReader) (J : S10.AuxiliaryField)
    (root : ℕ) (a : DirectedPortion)
    (hf : ∀ i, (comparisonWalls J i).isSome → d (comparisonWalls J) root i < ⊤) :
    localArcDepth d J root a < ⊤ ↔
      ∃ i, a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i := by
  constructor
  · intro h
    by_contra hn
    have : IsEmpty {i : ℕ // a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i} :=
      ⟨fun i => hn ⟨i.val, i.property⟩⟩
    simp [localArcDepth] at h
  · rintro ⟨i, ha, hi⟩
    have ho : (comparisonWalls J i).isSome := by
      cases he : comparisonWalls J i with
      | none =>
        have := (portion_trace_nonempty a).mono hi
        simp [wallTrace, he] at this
      | some W => simp
    exact (iInf_le _ (⟨i, ha, hi⟩ : {i : ℕ //
      a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i})).trans_lt (hf i ho)

theorem localPortion_of_contained_trace {S : S10.WallSystem} {U : Set Sph}
    (hU : IsOpen U) {a : DirectedPortion} (ha : a.Nontrivial) (hAU : a.trace ⊆ U)
    {i : ℕ} {W : S10.Wall} (hi : S i = some W) (hA : a.trace ⊆ wallTrace S i) :
    S10.LocalPortion U S a W.level W.left := by
  have hAT : a.trace ⊆ W.loop.trace := by simpa [wallTrace, hi] using hA
  have hopen : a.openTrace ⊆ a.trace := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩
  refine ⟨ha, hopen.trans hAU, W, ⟨i, hi⟩, hAT, rfl, ?_⟩
  intro z hz
  exact ⟨U, hU, hAU (hopen hz), subset_rfl, rfl⟩

/-- Equality of local portions transports existence of a containing wall.
No geometric validity of that wall, or equality of its remote completion,
is required for this implication. -/
theorem containing_wall_of_sameLocalWalls {S T : S10.WallSystem} {U : Set Sph}
    (hU : IsOpen U) (hst : S10.SameLocalWalls U S T)
    {a : DirectedPortion} (ha : a.Nontrivial) (hAU : a.trace ⊆ U)
    (hA : ∃ i, a.trace ⊆ wallTrace S i) :
    ∃ j, a.trace ⊆ wallTrace T j := by
  obtain ⟨i, hi⟩ := hA
  cases he : S i with
  | none =>
    have := (portion_trace_nonempty a).mono hi
    simp [wallTrace, he] at this
  | some W =>
    have hloc := (hst a W.level W.left).mp
      (localPortion_of_contained_trace hU ha hAU he hi)
    obtain ⟨_, _, V, ⟨j, hj⟩, hAV, _⟩ := hloc
    exact ⟨j, by simpa [wallTrace, hj] using hAV⟩

theorem relativeArraysWithSupport_of_localWalls {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {U : Window} {z : ℂ} {V B : Window}
    {shields : List SharedShield} (hs : ShieldAt d J roots U z V B shields)
    {H : SharedShield} (hH : H ∈ shields) (hr : RelativeArrays d J roots H)
    (hlocal : ∀ s, S10.SameLocalWalls (onSphere B)
      (comparisonWalls (J s)) (comparisonWalls (J 0))) :
    RelativeArraysWithSupport d J roots H := by
  refine ⟨hr, ?_⟩
  intro s a ha hi
  have hgeom := (hs.2.2.2.2.2.1 H hH)
  have hinside : H.inside ⊆ onSphere B := (hgeom.2.1.1 0).1.trans hgeom.1
  have hB : IsOpen (onSphere B) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ B.isOpen
  have hfinite := hs.2.2.2.2.2.2.2.2
  rw [localArcDepth_finite_iff d _ _ a (hfinite s),
    localArcDepth_finite_iff d _ _ a (hfinite 0)]
  constructor
  · rintro ⟨i, -, hA⟩
    obtain ⟨j, hj⟩ := containing_wall_of_sameLocalWalls hB (hlocal s) ha
      (hi.trans hinside) ⟨i, hA⟩
    exact ⟨j, ha, hj⟩
  · rintro ⟨i, -, hA⟩
    obtain ⟨j, hj⟩ := containing_wall_of_sameLocalWalls hB
      (fun a c left => (hlocal s a c left).symm) ha (hi.trans hinside) ⟨i, hA⟩
    exact ⟨j, ha, hj⟩

end CriticalFK.P221
