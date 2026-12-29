import CriticalFK.P1906Side

/-! P1906: `P534.side_tree`, `side_primary`, `unit_spatial` for `SideCore` (word for word). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
section primary
open S48 S08 I01 P661 P534

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

variable {Φ : FanSpace T Z} {R : Raw Z Y}

/-- What holds on almost every fan holds on both sides. -/
theorem side_raw (hq : Measurable R.q) (hμ : SideCore Φ (R.law.map R.q)) (h : IsFan Φ) {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) :
    ∀ᵐ y ∂(R.law), ∀ s, p ((R.q y).2.2 s) := ae_of_ae_map hq.aemeasurable (hμ.fan h hp)

/-- The tree of the extraction (after `P1637.tree_facts`). -/
theorem side_tree [StandardBorelSpace Ω] [StandardBorelSpace Z] (hF : I01.FiniteFanRealization) (h : IsFan Φ)
    (h0 : Φ.start = none) (hs : ∀ j, 0 < R.scale j) (hsl : Tendsto R.scale atTop atTop) (hx : ∀ j, Measurable (R.x j))
    (hq : Measurable R.q) (hμ : SideCore Φ (R.law.map R.q)) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Placed Φ R y) :
    (∀ A, AEMeasurable (R.node Φ A) R.law) ∧ (∀ᵐ y ∂(R.law), R.Conv Φ y) ∧ (∀ᵐ y ∂(R.law), GoodAt Φ R y) ∧
      (∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j))) ∧
      ∀ᵐ y ∂(R.law), R.tree Φ y = P1637.coreTree Φ (R.q y) := by
  have good := side_raw hq hμ h (side_good fanNodes h)
  have hc : ∀ᵐ y ∂(R.law), R.Conv Φ y := by
    filter_upwards [hy, good] with y h1 h2 using conv_of h0 hsl h1.2 h1.1 fun s => (h2 s).1
  have hf : ∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) := fun j =>
    (finite_measurable hF (hs j)).comp (hx j)
  have hN := node_aemeasurable hf hc
  refine ⟨hN, hc, ?_, hf, (tree_version hN).mono fun y hy => funext hy⟩
  filter_upwards [tree_version hN, good, hy] with y h1 h2 h3 using ⟨h1, fun s => (h2 s).1, h3.1⟩

/-- **The primary clauses for exact sizes.** -/
theorem side_primary [StandardBorelSpace Ω] [StandardBorelSpace Z] (hF : I01.FiniteFanRealization) (hM : S48.FanMesh)
    (h : IsFan Φ) (h0 : Φ.start = none) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hsc : R.scale = unitScale ∘ n)
    (hp : IsProbabilityMeasure R.law) (hx : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = exactPalmLaw (n j) (R.scale j))
    (hq : Measurable R.q) (hμ : SideCore Φ (R.law.map R.q)) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Placed Φ R y)
    (hgeom : S48.PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H) (hfree : SourceClause (R.data Φ)) :
    IsUnitPrimaryExtraction n (R.data Φ) := by
  have hs : ∀ j, 0 < R.scale j := fun j => by rw [hsc]; exact unitScale_pos _
  have hsl : Tendsto R.scale atTop atTop := by rw [hsc]; exact unitScale_tendsto.comp hn
  have hP := P1361.mixedLength_prob
  have hd := mixedLength_diffuse
  have hΦ : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have good := side_raw hq hμ h (side_good fanNodes h)
  obtain ⟨hN, hc, hg, hf, -⟩ := side_tree hF h h0 hs hsl (fun j => (hx j).1) hq hμ hy
  have geometry : ExplorationMesh (R.data Φ) ∧ PrimaryCellsFill (R.data Φ) ∧
      PrimaryRequests (R.data Φ) ∧ PrimaryObservationCauchy (R.data Φ) := by
    apply hgeom (R.limit Φ)
    filter_upwards [hc, hg] with y h1 h2
    refine ⟨fun A => ?_, fun side a => ?_⟩
    · change Tendsto _ atTop (𝓝 (R.tree Φ y A))
      rw [h2.version A]
      exact h1 A
    · cases side <;> cases a <;> rfl
  have hstill : ∀ᵐ y ∂(R.law), Still ((R.data Φ).limit y).tree := by
    have h1 : ∀ᵐ y ∂(R.law), ∀ (s : Bool) (a : List ℕ) (r : ℚ), 0 < Real.toNNReal (r : ℝ) → 0 < (R.q y).2.1 →
        S07.CornerRegular (Φ.path ((R.q y).2.2 s) a) →
        ContinuousAt (fun u => limPath (Φ.path ((R.q y).2.2 s) a) ((R.q y).2.1 * Φ.size ((R.q y).2.2 s) a) u) (Real.toNNReal (r : ℝ)) := by
      refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ae_all_iff.2 fun r => ?_
      by_cases hr : 0 < Real.toNNReal (r : ℝ)
      · obtain ⟨b, hb⟩ := (Measure.ae_ae_of_ae_prod (no_jump (m := mixedLength) h s a hr)).exists
        exact (ae_of_ae_map hq.aemeasurable (hμ.pair h (p := fun v => 0 < v.1 → S07.CornerRegular (Φ.path v.2 a) →
          ContinuousAt (fun u => limPath (Φ.path v.2 a) (v.1 * Φ.size v.2 a) u) (Real.toNNReal (r : ℝ))) s hb)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hr
    filter_upwards [h1, hg] with y h2 h3 A
    refine ⟨treeLim Φ (R.q y) A, h3.version A, fun r => ?_⟩
    change ContinuousAt (fun s => limPath (Φ.path ((R.q y).2.2 (sideOf A).1) (sideOf A).2) _ s) _
    have hv := (h3.side (sideOf A).1).regular (sideOf A).2
    rcases eq_or_ne (Real.toNNReal (r : ℝ)) 0 with hr | hr
    · rw [hr]
      exact limPath_cont hv fun a hJ => by simpa using hJ.1
    · exact h2 _ _ r (pos_iff_ne_zero.2 hr) h3.pos hv
  refine ⟨hn, hsc, hx, unit_D7_1 h0 hp hN hg hfree, encoding_of (good.mono fun y h s => (h s).1), ?_,
    joint_of (R.data Φ) hp hf (tree_measurable hN) (fun y n => ?_) hstill ?_, ?_, ?_, geometry⟩
  · filter_upwards [good, side_raw hq hμ h (hM Ω Z T Φ h)] with y h1 h2
    exact mesh_of (fun s a => (h1 s).2 a) h2 _ fun A a ha => ha.1
  · change readNode n.unpair.2 _ = timeRead _ _
    exact read_eq _ _
  · filter_upwards [hc, hg] with y h1 h2 A
    have e : ((R.data Φ).limit y).tree A = R.node Φ A y := h2.version A
    rw [e]; exact h1 A
  · filter_upwards [hy] with y h1 using cells_of h1.2
  · filter_upwards [hy, hg, hc] with y h1 h2 h3 A using labels_of h0 h1.2 h2 h3 A

end primary

section spatial
open S08 S48 I01 P1637 P1702 P534

theorem side_spatial (hM : CriticalFK.S48.FanMesh) {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (hΦ : IsFan Φ) (h0 : Φ.start = none)
    [MeasurableSpace Y] {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {n : ℕ → ℕ}
    (hx : IsUnitPrimaryExtraction n x.primary) (hq : Measurable q) (hμ : SideCore Φ (x.primary.law.map q))
    (h : ∀ᵐ y ∂x.primary.law, 0 < (q y).2.1 ∧ Welded Φ (q y).2 (e y) ∧ Upright (e y) ∧ P661.Placed Φ (rawOf x q e) y ∧
        Fits Φ (q y).2 (e y) (embeddedPart x y)) : ∀ᵐ y ∂x.primary.law, BareSpatial x y := by
  obtain ⟨hn, hsc, hfin, -, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hx
  have hP : ∀ j, 0 < x.primary.scale j := fun j => by rw [hsc]; exact unitScale_pos _
  have hs : Tendsto x.primary.scale atTop atTop := by rw [hsc]; exact unitScale_tendsto.comp hn
  have core : ∀ {p : Core Z → Prop}, (∀ᵐ c ∂x.primary.law.map q, p c) → ∀ᵐ y ∂x.primary.law, p (q y) := fun h1 => ae_of_ae_map hq.aemeasurable h1
  have hgood : ∀ᵐ y ∂x.primary.law, ∀ j, FiniteGood (x.primary.finite j y) := ae_all_iff.2 fun j => by
    have h1 := (P1164.exact_ac_pair (n j) (hP j)).ae_le (finiteGood_ae (x.primary.scale j))
    rw [← (hfin j).2] at h1
    exact ae_of_ae_map (hfin j).1.aemeasurable h1
  filter_upwards [h, core (hμ.typical hM hΦ), core (hμ.fan hΦ (P1378.fine_ae hM hΦ)), hgood, hlab, hmesh, hreq,
    core (hμ.fan hΦ (P913.sampleGood_ae hΦ))] with y ⟨a1, a2, a3, a4, a5⟩ a6 a7 a8 a9 a10 a11 a12
  have hr : Ready Φ x q e y := by
    refine ⟨h0, a3, a4, a5, a6.tame, a7, a12, a8, ⟨hP, hs, a1, a2, fun ε hε => ⟨a4.flags ε hε, a4.callers ε hε⟩,
      fun a => (a9 a).2.2.2, fun side a => ?_⟩, ?_, ?_⟩
    · change gluedCell Φ (q y).2 (e y) (sideAddress side a) = _
      have h1 : P661.sideOf (sideAddress side a) = (side, a) := by cases side <;> cases a <;> rfl
      unfold gluedCell
      rw [h1]
    · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
      rw [ae_dirac_eq, eventually_pure]
      exact a10
    · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
      rw [ae_dirac_eq, eventually_pure]
      exact a11
  exact hr.bare P1728.Gap1_of P1729.Gap2_of P1730.Gap3_of P1731.Gap4_of P1732.Gap5_of

end spatial
end CriticalFK.P1906
#print axioms CriticalFK.P1906.side_primary
#print axioms CriticalFK.P1906.side_spatial
