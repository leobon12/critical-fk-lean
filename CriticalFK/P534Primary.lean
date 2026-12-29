import CriticalFK.P534Placed
import CriticalFK.P661

/-! P534: **the primary clauses for maps of exact size**, from one placement of an exact pair (after `P661.extraction_of`). The only
clause which is not read from the placement is the freshness of the sources (`SourceClause`). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S48 S08 I01 P661

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

/-- Last clause of `S12.D7_1`: a fresh source is uniform given the past of its address. -/
def SourceClause {Ω' : Type} [MeasurableSpace Ω'] (x : PrimaryData Ω') : Prop :=
  ∀ (A : S12.Address) (S : Set Ω'), MeasurableSet[primaryPast x A] S →
    (∀ ω ∈ S, S12.FreshBirth (primaryExperiment x) ω A ∧ 0 < (x.limit ω).perimeter A) → ∀ B : Set ℝ, MeasurableSet B →
      x.law (S ∩ {ω | ∃ u ∈ B, (x.limit ω).source A = some u}) = x.law S * volume (B ∩ Ioo 0 1)

theorem unit_D7_1 {Φ : FanSpace T Z} {R : Raw Z Y} (h0 : Φ.start = none) (hp : IsProbabilityMeasure R.law)
    (hN : ∀ A, AEMeasurable (R.node Φ A) R.law) (hg : ∀ᵐ y ∂(R.law), GoodAt Φ R y) (hfree : SourceClause (R.data Φ)) :
    S12.D7_1 (primaryExperiment (R.data Φ)) := by
  have hT := tree_measurable hN
  refine ⟨hp, hT, ?_, fun _ _ => ⟨hT, rfl⟩, ?_, ?_⟩
  · filter_upwards [hg] with y hy
    refine ⟨⟨_, hy.version []⟩, ?_, fun A v hv => ?_⟩
    · change 0 < (R.limit Φ y).perimeter []
      rw [(limit_facts hy.version h0 hy.side []).1]
      change 0 < _ * (1 : ℝ)
      rw [mul_one]; exact hy.pos
    · have h1 : (Sum.inr v : Unit ⊕ S12.PrimaryNode) = R.node Φ A y := (Eq.symm hv).trans (hy.version A)
      refine ⟨by rw [Sum.inr.inj h1]; rfl, ?_⟩
      change _ = (R.limit Φ y).area A
      have h2 : (R.limit Φ y).tree A = .inr v := hv
      unfold PrimaryLimit.area PrimaryLimit.node
      rw [h2]; rfl
  · filter_upwards [hg] with y hy
    refine ⟨fun A j _ => ⟨_, hy.version A⟩, fun A => ?_⟩
    change (R.limit Φ y).source A = _
    unfold PrimaryLimit.source
    congr
  · exact fun A S hS hf B hB => hfree A S hS hf B hB

variable {Φ : FanSpace T Z} {R : Raw Z Y}

/-- What holds on almost every fan holds on both sides. -/
theorem raw_side (hq : Measurable R.q) (hμ : UnitCore Φ (R.law.map R.q)) (h : IsFan Φ) {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) :
    ∀ᵐ y ∂(R.law), ∀ s, p ((R.q y).2.2 s) := ae_of_ae_map hq.aemeasurable (hμ.fan h hp)

/-- The tree of the extraction (after `P1637.tree_facts`). -/
theorem unit_tree [StandardBorelSpace Ω] [StandardBorelSpace Z] (hF : I01.FiniteFanRealization) (h : IsFan Φ)
    (h0 : Φ.start = none) (hs : ∀ j, 0 < R.scale j) (hsl : Tendsto R.scale atTop atTop) (hx : ∀ j, Measurable (R.x j))
    (hq : Measurable R.q) (hμ : UnitCore Φ (R.law.map R.q)) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Placed Φ R y) :
    (∀ A, AEMeasurable (R.node Φ A) R.law) ∧ (∀ᵐ y ∂(R.law), R.Conv Φ y) ∧ (∀ᵐ y ∂(R.law), GoodAt Φ R y) ∧
      (∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j))) ∧
      ∀ᵐ y ∂(R.law), R.tree Φ y = P1637.coreTree Φ (R.q y) := by
  have good := raw_side hq hμ h (side_good fanNodes h)
  have hc : ∀ᵐ y ∂(R.law), R.Conv Φ y := by
    filter_upwards [hy, good] with y h1 h2 using conv_of h0 hsl h1.2 h1.1 fun s => (h2 s).1
  have hf : ∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) := fun j =>
    (finite_measurable hF (hs j)).comp (hx j)
  have hN := node_aemeasurable hf hc
  refine ⟨hN, hc, ?_, hf, (tree_version hN).mono fun y hy => funext hy⟩
  filter_upwards [tree_version hN, good, hy] with y h1 h2 h3 using ⟨h1, fun s => (h2 s).1, h3.1⟩

/-- **The primary clauses for exact sizes.** -/
theorem unit_primary [StandardBorelSpace Ω] [StandardBorelSpace Z] (hF : I01.FiniteFanRealization) (hM : S48.FanMesh)
    (h : IsFan Φ) (h0 : Φ.start = none) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hsc : R.scale = unitScale ∘ n)
    (hp : IsProbabilityMeasure R.law) (hx : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = exactPalmLaw (n j) (R.scale j))
    (hq : Measurable R.q) (hμ : UnitCore Φ (R.law.map R.q)) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Placed Φ R y)
    (hgeom : S48.PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H) (hfree : SourceClause (R.data Φ)) :
    IsUnitPrimaryExtraction n (R.data Φ) := by
  have hs : ∀ j, 0 < R.scale j := fun j => by rw [hsc]; exact unitScale_pos _
  have hsl : Tendsto R.scale atTop atTop := by rw [hsc]; exact unitScale_tendsto.comp hn
  have hP := P1361.mixedLength_prob
  have hd := mixedLength_diffuse
  have hΦ : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have good := raw_side hq hμ h (side_good fanNodes h)
  obtain ⟨hN, hc, hg, hf, -⟩ := unit_tree hF h h0 hs hsl (fun j => (hx j).1) hq hμ hy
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
  · filter_upwards [good, raw_side hq hμ h (hM Ω Z T Φ h)] with y h1 h2
    exact mesh_of (fun s a => (h1 s).2 a) h2 _ fun A a ha => ha.1
  · change readNode n.unpair.2 _ = timeRead _ _
    exact read_eq _ _
  · filter_upwards [hc, hg] with y h1 h2 A
    have e : ((R.data Φ).limit y).tree A = R.node Φ A y := h2.version A
    rw [e]; exact h1 A
  · filter_upwards [hy] with y h1 using cells_of h1.2
  · filter_upwards [hy, hg, hc] with y h1 h2 h3 A using labels_of h0 h1.2 h2 h3 A

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_primary
