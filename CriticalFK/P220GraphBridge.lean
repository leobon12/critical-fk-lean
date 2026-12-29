import CriticalFK.P220Differences
import CriticalFK.S10StatementsGraph

/-! The S10 gasket-graph / S11 occurrence-route adapter for finite reachability.
The Jordan-window restriction of L6.9 is retained explicitly. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem comparisonWalls_even (J : S10.AuxiliaryField) (n : ℕ) :
    comparisonWalls J (2 * n) = S10.walls true J n := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [comparisonWalls, hmod, hdiv]

theorem comparisonWalls_odd (J : S10.AuxiliaryField) (n : ℕ) :
    comparisonWalls J (2 * n + 1) = S10.walls false J n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [comparisonWalls, hmod, hdiv]

theorem comparisonWalls_occurs (J : S10.AuxiliaryField) (p : Bool) (W : S10.Wall)
    (h : S10.Occurs (S10.walls p J) W) : S10.Occurs (comparisonWalls J) W := by
  obtain ⟨n, hn⟩ := h
  cases p
  · exact ⟨2 * n + 1, (comparisonWalls_odd J n).trans hn⟩
  · exact ⟨2 * n, (comparisonWalls_even J n).trans hn⟩

theorem graphAt_vertex_trace (J : S10.AuxiliaryField) (W : S10.Wall) (s : Side)
    (hW : S10.Occurs (S10.walls false J) W) (L : ST3.Loop)
    (hL : (S10.graphAt J W s).vertex L) :
    ∃ i, wallTrace (comparisonWalls J) i = L.trace := by
  rcases hL with rfl | ⟨V, hV, rfl⟩ | ⟨V, hV, rfl, _⟩
  · obtain ⟨i, hi⟩ := comparisonWalls_occurs J false W hW
    exact ⟨i, by simp [wallTrace, hi, S10.graphAt]⟩
  · obtain ⟨i, hi⟩ := comparisonWalls_occurs J false V hV.1
    exact ⟨i, by simp [wallTrace, hi]⟩
  · obtain ⟨i, hi⟩ := comparisonWalls_occurs J true V hV
    exact ⟨i, by simp [wallTrace, hi]⟩

theorem graphDepth_self_zero {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (h : (wallTrace S root).Nonempty) :
    d S root root = 0 := by
  obtain ⟨z, hz⟩ := h
  apply le_antisymm _ zero_le
  rw [hd]
  apply (iInf_le _ (⟨z, hz⟩ : {z // z ∈ wallTrace S root})).trans
  apply (iInf_le _ (⟨z, hz⟩ : {z // z ∈ wallTrace S root})).trans
  exact (fullWallDistance_zero S root z z hz hz).le

theorem graphDepth_finite_of_contact {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root i j : ℕ)
    (h : (wallTrace S i ∩ wallTrace S j).Nonempty) (hf : d S root i < ⊤) :
    d S root j < ⊤ :=
  (graphDepth_contact_le hd S root i j h).trans_lt (by simpa using hf)

theorem wallWalk_finite {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (G : S10.WallGraph)
    (hverts : ∀ L, G.vertex L → ∃ i, wallTrace S i = L.trace)
    {L M : ST3.Loop} {n : ℕ} (hw : S10.WallWalk G L M n)
    (i j : ℕ) (hi : wallTrace S i = L.trace) (hj : wallTrace S j = M.trace)
    (hf : d S root i < ⊤) : d S root j < ⊤ := by
  induction hw generalizing i j with
  | nil L hL =>
    apply graphDepth_finite_of_contact hd S root i j _ hf
    rw [hi, hj, inter_self]
    exact range_nonempty _
  | @cons L M N n h rest ih =>
    obtain ⟨k, hk⟩ := hverts M h.2.1
    have hcontact : (wallTrace S i ∩ wallTrace S k).Nonempty := by
      rw [hi, hk]
      exact h.2.2.2
    exact ih k j hk hj (graphDepth_finite_of_contact hd S root i k hcontact hf)

theorem finite_of_gasket_distance {d : DepthReader} (hd : IsGraphDepth d)
    (J : S10.AuxiliaryField) (W V : S10.Wall) (s : Side)
    (hW : S10.Occurs (S10.walls false J) W) (root i : ℕ)
    (hroot : comparisonWalls J root = some W) (hi : comparisonWalls J i = some V)
    (hf : S10.graphDistance (S10.graphAt J W s) V.loop < ⊤) :
    d (comparisonWalls J) root i < ⊤ := by
  obtain ⟨b, ⟨n, rfl, hn⟩, _⟩ := sInf_lt_iff.mp hf
  have hr : wallTrace (comparisonWalls J) root = W.loop.trace := by
    simp [wallTrace, hroot]
  have ht : wallTrace (comparisonWalls J) i = V.loop.trace := by
    simp [wallTrace, hi]
  apply wallWalk_finite hd _ root (S10.graphAt J W s)
    (graphAt_vertex_trace J W s hW) hn root i hr ht
  rw [graphDepth_self_zero hd _ root (by rw [hr]; exact range_nonempty _)]
  simp

/-- Uses only the finite-distance conjunct `L6_9_balls.2.2`, and preserves
its bounded Jordan-side hypothesis. This does not assert connectivity between
different gasket graphs or justify a random-domain conditional-law transfer. -/
theorem gasket_reachability_of (h : S10.L6_9) (d : DepthReader) (hd : IsGraphDepth d) :
    ∀ᵐ J ∂S10.auxiliaryLaw, ∀ W,
      S10.Occurs (S10.walls false J) W → ∀ s : Side,
      S10.IsJordanWindow (S10.sideWindow W s) → ∀ root i V,
      comparisonWalls J root = some W → comparisonWalls J i = some V →
      (S10.graphAt J W s).vertex V.loop → d (comparisonWalls J) root i < ⊤ := by
  filter_upwards [h.1] with J hJ
  intro W hW s hs root i V hr hi hV
  exact finite_of_gasket_distance hd J W V s hW root i hr hi
    ((hJ W hW s hs).2.2 V.loop hV)

end CriticalFK.P220
