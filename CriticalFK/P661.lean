import CriticalFK.P661Clauses
import CriticalFK.P661Nodes
import CriticalFK.P661Times
import CriticalFK.P661Borel
import CriticalFK.I01StatementsPrimary
import CriticalFK.S48StatementsStep

/-! P661: **the early part of the extraction of I01** (`S48.PairExtraction`), from the placement of the pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

/-- Finite nodes are measurable functions of the finite sample. -/
theorem finite_measurable (hF : I01.FiniteFanRealization) {P : ℝ} (hP : 0 < P) :
    Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := by
  obtain ⟨-, hp, h⟩ := hF P hP
  obtain ⟨_, -, h1, -⟩ := h.exists
  exact Measurable.of_eval h1

/-- A sum type is left through its second part. -/
def nodePart : Unit ⊕ S12.PrimaryNode → S12.PrimaryNode :=
  Sum.elim (fun _ => (0, false, false, 0, 0, 0, GMCTilings.stepPath 1 fun _ => 0, fun _ => .inl (), fun _ => .inl ())) id

theorem nodePart_continuous : Continuous nodePart := continuous_const.sumElim continuous_id

theorem node_aemeasurable {Φ : FanSpace T Z} {R : Raw Z Y}
    (hf : ∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j))) (hc : ∀ᵐ y ∂(R.law), R.Conv Φ y)
    (A : S12.Address) : AEMeasurable (R.node Φ A) R.law := by
  refine measurable_inr.comp_aemeasurable (f := fun y => treeLim Φ (R.q y) A) ?_
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun j y => nodePart (finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) A)) (fun j => ?_) ?_
  · exact (nodePart_continuous.measurable.comp ((measurable_pi_apply A).comp (hf j))).aemeasurable
  · filter_upwards [hc] with y hy
    exact (nodePart_continuous.tendsto _).comp (hy A)

theorem read_eq (n : ℕ) (u : Unit ⊕ S12.PrimaryNode) : readNode n.unpair.2 u = timeRead (readTime n) u := by
  cases u <;> rfl

/-- The extraction from one placement. -/
theorem extraction_of [StandardBorelSpace Ω] [StandardBorelSpace Z] [StandardBorelSpace Y] (hF : I01.FiniteFanRealization) (hM : S48.FanMesh)
    (hn : FanNodes) {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {R : Raw Z Y} (hp : IsProbabilityMeasure R.law)
    (hs : ∀ j, 0 < R.scale j) (hsl : Tendsto R.scale atTop atTop) (hx : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = pairLaw (R.scale j))
    (hq : Measurable R.q) (hl : R.law.map R.q = fairBit.prod (pairFanLaw Φ)) (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Placed Φ R y)
    (hgeom : S48.PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H) :
    IsPrimaryExtraction (R.data Φ) := by
  have hΦ := h.2.2.2.1
  have hm : IsProbabilityMeasure mixedLength := by
    have h1 : IsProbabilityMeasure (R.law.map R.q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 hp
    rw [hl] at h1
    have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    have hb : fairBit univ = 1 := by
      simp only [fairBit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    have h2 := h1.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, hb, one_mul,
      measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one] at h2
    exact ⟨h2⟩
  have hd := mixedLength_diffuse
  have hl' : R.law.map R.q = fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)) := hl
  -- what holds on each side
  have side : ∀ {p : Z → Prop}, (∀ᵐ z ∂Φ.law, p z) → ∀ᵐ y ∂(R.law), ∀ s, p ((R.q y).2.2 s) := fun {p} hp => ae_all_iff.2 fun s => by
    have h1 : ∀ᵐ q ∂(Measure.map R.q R.law), p (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hp))
    exact ae_of_ae_map hq.aemeasurable h1
  have good := side (side_good hn h)
  have hc : ∀ᵐ y ∂(R.law), R.Conv Φ y := by
    filter_upwards [hy, good] with y h1 h2 using conv_of h0 hsl h1.2 h1.1 fun s => (h2 s).1
  have hf : ∀ j, Measurable fun y => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) := fun j =>
    (finite_measurable hF (hs j)).comp (hx j).1
  have hN := node_aemeasurable hf hc
  have hg : ∀ᵐ y ∂(R.law), GoodAt Φ R y := by
    filter_upwards [tree_version hN, good, hy] with y h1 h2 h3 using ⟨h1, fun s => (h2 s).1, h3.1⟩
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
      · have h2 := no_jump (m := mixedLength) h s a hr
        rw [← hl'] at h2
        exact (ae_of_ae_map hq.aemeasurable h2).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hr
    filter_upwards [h1, hg] with y h2 h3 A
    refine ⟨treeLim Φ (R.q y) A, h3.version A, fun r => ?_⟩
    change ContinuousAt (fun s => limPath (Φ.path ((R.q y).2.2 (sideOf A).1) (sideOf A).2) _ s) _
    have hv := (h3.side (sideOf A).1).regular (sideOf A).2
    rcases eq_or_ne (Real.toNNReal (r : ℝ)) 0 with hr | hr
    · rw [hr]
      exact limPath_cont hv fun a hJ => by simpa using hJ.1
    · exact h2 _ _ r (pos_iff_ne_zero.2 hr) h3.pos hv
  refine ⟨hsl, fun j => ⟨hs j, hx j⟩, data_D7_1 h h0 hp hq hl' hN hg, encoding_of (good.mono fun y h s => (h s).1), ?_,
    joint_of (R.data Φ) hp hf (tree_measurable hN) (fun y n => ?_) hstill ?_, ?_, ?_, geometry⟩
  · filter_upwards [good, side (hM Ω Z T Φ h)] with y h1 h2
    exact mesh_of (fun s a => (h1 s).2 a) h2 _ fun A a ha => ha.1
  · change readNode n.unpair.2 _ = timeRead _ _
    exact read_eq _ _
  · filter_upwards [hc, hg] with y h1 h2 A
    have e : ((R.data Φ).limit y).tree A = R.node Φ A y := h2.version A
    rw [e]; exact h1 A
  · filter_upwards [hy] with y h1 using cells_of h1.2
  · filter_upwards [hy, hg, hc] with y h1 h2 h3 A using labels_of h0 h1.2 h2 h3 A

/-- **T10, `S48.PairExtraction`**, from `S48.PairPlacement`, including its finite spatial estimates and the caller clauses needed by the node limit. Every node of a fan is typical for the tree: `P660.node_law`. -/
theorem PairExtraction_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanExists) (h3 : CriticalFK.S48.PairPlacement)
    (h4 : CriticalFK.S48.FanMesh) (h5 : CriticalFK.I01.FiniteFanRealization) :
    CriticalFK.S48.PairExtraction := by
  intro P hP hPl
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := h2 Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6, a7⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, ?_⟩
  refine extraction_of (R := R) h5 h4 fanNodes h h0 a1 (fun j => hP _) (hPl.comp hs.tendsto_atTop) a2 (a4.prodMk a3) a5 ?_ a7
  filter_upwards [a6] with y ⟨b1, _, b2, b3⟩
  exact ⟨b1, b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩

end CriticalFK.P661

#print axioms CriticalFK.P661.PairExtraction_of
