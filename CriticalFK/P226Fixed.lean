import CriticalFK.P226Turn
import CriticalFK.P226Param
import CriticalFK.P226Fields
import CriticalFK.S11StatementsAssembly

/-!
# P226: P6.13 for two fixed domains

`exists_fam`: the countable family of the tests. `ae_plane`: the branch of an ordinary field is ridden. `sameFld_plane`: the fields which
agree in `V` give the same half-plane fields over `V`. `centered_core`: the equality and the strict extension on one event.
Results: `P6_13_source_of`, `P6_13_markers_of`, `P6_13_continuation_of`, `P6_13_fixed_of`. None has a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open QuantumZipper (Hbar)

theorem exists_fam : ∃ F : ℕ → Set Sph, Fam F := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hB := TopologicalSpace.isBasis_countableBasis Sph
  have hne : (TopologicalSpace.countableBasis Sph).Nonempty := by
    obtain ⟨B, hB', -⟩ := hB.exists_subset_of_mem_open (mem_univ (pt 0)) isOpen_univ
    exact ⟨B, hB'⟩
  obtain ⟨b, hb⟩ := (TopologicalSpace.countable_countableBasis Sph).exists_eq_range hne
  refine ⟨fun i => closure (b i), fun i => isClosed_closure, fun m N hN => ?_⟩
  obtain ⟨K, hK, hKc, hKN⟩ := exists_mem_nhds_isClosed_subset hN
  obtain ⟨B, hB', hm, hBK⟩ := hB.mem_nhds_iff.1 hK
  obtain ⟨i, rfl⟩ : B ∈ range b := hb ▸ hB'
  exact ⟨i, mem_of_superset ((hB.isOpen hB').mem_nhds hm) subset_closure, (closure_minimal hBK hKc).trans hKN⟩

theorem cht_of {φ : SphereMap} {R : Set Sph} {x y : Sph} (h : StripChart φ R x y) : Cht φ R := ⟨h.1.1.1, h.1.1.2, h.2⟩

theorem pole_not_on (U : Window) : pole ∉ onSphere U := by
  rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

theorem isOpen_on (U : Window) : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen

theorem fol_selected {U : Window} {x y : Sph} {f : SphereMap} (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) :
    Fol f (S10.chordChart U x y) := by
  have hs := selected_strip hU hf
  exact N13_1Fin.chord_unique (pole_not_on U) hf hs.1 (fun p hp h => hs.2 hp zero_closure (h.trans hs.1.2.1.symm))
    fun p hp h => hs.2 hp N17_2Chart.pole_mem (h.trans hs.1.2.2.symm)

variable {C : Set Sample} {F : ℕ → Set Sph}

theorem ae_plane {U : Window} {x y : Sph} {f : SphereMap} (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y)
    {P : Measure PlaneField} (hP : S11.OrdinaryPlaneLaw U 0 P) (hC : Carrier 4 C) (hF : Fam F) :
    ∀ᵐ h ∂P, ∃ X κ, Ridden C (S10.chordChart U x y) X (halfPlaneRead U x y h) F (S11.planeBranch U 0 x y h) κ := by
  have hs := cht_of (selected_strip hU hf)
  have h1 := ae_ridden (F := F) hC hF.1 hs.cont hs.inj
  have h2 : P.map (halfPlaneRead U x y) = wd.field 4 := ordinaryPlaneLaw_read hU hf hP
  rw [← h2] at h1
  filter_upwards [ae_of_ae_map (measurable_halfPlaneRead hU hf).aemeasurable h1] with h hh
  have e : S11.planeBranch U 0 x y h = (graphPath 4 wd (halfPlaneRead U x y h)).map (S10.chordChart U x y) := by
    unfold S11.planeBranch S10.branch halfPlaneRead
    simp only [zero_mul, neg_zero]
  rw [e]; exact hh

/-- The half-plane field of a window, read in a further chart over `V`. -/
theorem read_piece {φ : SphereMap} {U V W : Window} (h : Cht φ (onSphere U)) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (points W))
    (hi : InjOn G (points W)) (hm : MapsTo G (points W) H) (hV : ∀ z ∈ points W, φ (pt (G z)) ∈ onSphere V) (k : PlaneField) :
    pullAdd W G (fun _ => 0) (pullAdd hWin (localCoord φ) (fun _ => 0) (restrictField U k)) =
      pullAdd W (localCoord φ ∘ G) (fun _ => 0) (restrictField V k) := by
  have hc := Hydro.isConformalBijection_localCoord h.unif
  have d' : DifferentiableOn ℂ (localCoord φ ∘ G) (points W) := hc.1.comp hd hm
  have i' : InjOn (localCoord φ ∘ G) (points W) := hc.2.injOn.comp hi hm
  have mU : MapsTo (localCoord φ ∘ G) (points W) (points U) := hc.2.mapsTo.comp hm
  have mV : MapsTo (localCoord φ ∘ G) (points W) (points V) := fun z hz => by
    obtain ⟨w, hw, e⟩ := hV z hz
    show value (φ (pt (G z))) ∈ points V
    rw [← e]; exact hw
  have cc : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points W) := continuousOn_const
  rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) hc.1 hc.2.injOn hc.2.mapsTo continuousOn_const hd hi hm cc]
  simp only [add_zero]
  rw [N27_5.pullAdd_restrict_left (U := ⊤) (V := U) le_top d' i' mU cc, N27_5.pullAdd_restrict_left (U := ⊤) (V := V) le_top d' i' mV cc]

theorem sameFld_plane {φ ψ : SphereMap} {U D V : Window} (h : Two φ ψ (onSphere U) (onSphere D) (onSphere V)) {k₁ k₂ : PlaneField}
    (he : restrictField V k₁ = restrictField V k₂) :
    SameFld φ ψ (onSphere V) (pullAdd hWin (localCoord φ) (fun _ => 0) (restrictField U k₁))
      (pullAdd hWin (localCoord ψ) (fun _ => 0) (restrictField D k₂)) := by
  intro W hW hWV
  have hsub : points W ⊆ {z : ℂ | z ∈ H ∧ φ (pt z) ∈ onSphere V} := fun z hz => ⟨hW hz, hWV z hz⟩
  have hs : ∀ z ∈ points W, ψ (pt (ch φ ψ z)) = φ (pt z) := fun z hz => by
    rw [(h.ch_spec (H_sub (hW hz)) (hWV z hz) (h.ne_pole (hW hz) (hWV z hz))).1]
    exact (h.spec (N27_4Fin.pt_bar (H_sub (hW hz))) (hWV z hz)).2
  rw [← N21_2.pullAdd_id_restrict (U := hWin) (V := W) (fun z hz => hW hz),
    read_piece h.A differentiableOn_id (injOn_id _) (fun z hz => hW hz) hWV,
    read_piece h.B (h.ch_diff.mono hsub) (h.ch_inj.mono hsub) (fun z hz => h.ch_up (hW hz) (hWV z hz)) (fun z hz => by rw [hs z hz]; exact hWV z hz), he]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z _ => rfl
  show value (φ (pt z)) = value (ψ (pt (ch φ ψ z)))
  rw [hs z hz]

/-- **P6.13 for two fixed domains, with the strict extension, on one event.** -/
theorem centered_core : ForCenteredMatchedPaths fun _ _ _ _ _ p q s t u v => p.part s t = q.part u v ∧
    ∀ a : Curve, a.Nontrivial → a.Prefix (p.part s t) → a.Prefix (q.part u v) → a ≠ p.part s t → a ≠ q.part u v →
      ∃ b : Curve, a.StrictPrefix b ∧ b.Prefix (p.part s t) ∧ b.Prefix (q.part u v) := by
  intro U D V x y z w f g hU hD _ _ hf hg P _ hPU hPD
  obtain ⟨C, hC, G, Q, E, hL⟩ := exists_loaded (show (0 : ℝ) < 4 by norm_num)
  obtain ⟨F, hF⟩ := exists_fam
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (ae_plane hU hf hPU hC hF),
    ae_of_ae_map measurable_snd.aemeasurable (ae_plane hD hg hPD hC hF)] with h h1 h2
  obtain ⟨X, κ, A⟩ := h1
  obtain ⟨Y, ν, B⟩ := h2
  intro he s t u v
  dsimp only
  intro hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hm
  have hm' : S11.MatchingInside (onSphere U) (onSphere D) V f g (S11.planeBranch U 0 x y h.1) (S11.planeBranch D 0 z w h.2) s t u v :=
    ⟨m1, m2, m3, m4, m5, m6, m8⟩
  have T : Two (S10.chordChart U x y) (S10.chordChart D z w) (onSphere U) (onSphere D) (onSphere V) :=
    ⟨cht_of (selected_strip hU hf), cht_of (selected_strip hD hg), isOpen_on V, pole_not_on V, m7⟩
  have hs := sameFld_plane T he
  exact ⟨matched_eq hF hL T hs A B (fol_selected hU hf) (fol_selected hD hg) hm',
    fun a => matched_grow hF hL T hs A B (fol_selected hU hf) (fol_selected hD hg) hm' a⟩

theorem mono_paths {K L : Window → Window → Window → SphereMap → SphereMap → Curve → Curve → ℝ → ℝ → ℝ → ℝ → Prop}
    (hKL : ∀ U D V f g p q s t u v, K U D V f g p q s t u v → L U D V f g p q s t u v) (h : ForCenteredMatchedPaths K) :
    S11.ForMatchedPaths L := by
  refine (forMatchedPaths_center_iff L).2 ?_
  intro U D V x y z w f g hU hD hxy hzw hf hg P hP hPU hPD
  filter_upwards [h U D V x y z w f g hU hD hxy hzw hf hg P hP hPU hPD] with k hk he s t u v
  exact fun hm => hKL _ _ _ _ _ _ _ _ _ _ _ (hk he s t u v hm)

/-- **P6.13-source.** -/
theorem P6_13_source_of : CriticalFK.S11.P6_13_source :=
  mono_paths (fun _ _ _ _ _ _ _ _ _ _ _ h _ => h.1) centered_core

/-- **P6.13-markers.** -/
theorem P6_13_markers_of : CriticalFK.S11.P6_13_markers :=
  mono_paths (fun _ _ _ _ _ _ _ _ _ _ _ h _ => h.1) centered_core

/-- **G2, the strict common extension.** -/
theorem P6_13_continuation_of : CriticalFK.S11.P6_13_continuation :=
  mono_paths (fun _ _ _ _ _ _ _ _ _ _ _ h => h.2) centered_core

/-- **P6.13 for two fixed domains.** -/
theorem P6_13_fixed_of : CriticalFK.S11.P6_13_fixed :=
  mono_paths (K := _) (L := fun _ _ _ _ _ p q s t u v => p.part s t = q.part u v) (fun _ _ _ _ _ _ _ _ _ _ _ h => h.1) centered_core

end CriticalFK.P226
