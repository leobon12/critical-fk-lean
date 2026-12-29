import CriticalFK.P766JP854Point
import CriticalFK.P155Right

/-! Copy of `P854Meas` for the path `jumpReadout` (P766).
P854: measurability on the space of the samples: the events, the disk and the field of a cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P854
open CriticalFK.P470
open S05 S07 S11 S44 P470
open F04 (positiveQuadrant)

/-! ### The samples -/

theorem std_sample : StandardBorelSpace (S05.D × Fld dWin) ∧ StandardBorelSpace (MarkedD × Fld dWin) := by
  have s1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have s2 : StandardBorelSpace MarkedD := P155.marked_standard
  have s3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have s4 : StandardBorelSpace S05.D := inferInstance
  exact ⟨inferInstance, inferInstance⟩

theorem emb (ρ : ℝ) : MeasurableEmbedding (inp ρ) := by
  obtain ⟨h1, h2⟩ := std_sample
  refine (measurable_inp ρ).measurableEmbedding fun ω ω' h => ?_
  exact Prod.ext (congrArg (fun w : MarkedD × Fld dWin => w.1.1) h) (congrArg (fun w : MarkedD × Fld dWin => w.2) h)

/-- The cut sample of the view `z`. -/
abbrev sg (z : ℝ × ℝ) (ω : S05.D × Fld dWin) : CutSample := S44.signedSample 0 (inp (ratio z) ω)

variable {z : ℝ × ℝ}

theorem sg_law (H : Hyp) (hz : z ∈ positiveQuadrant) : AEMeasurable (sg z) (Pw (total z)) ∧ (Pw (total z)).map (sg z) = S44.cutLaw z := by
  obtain ⟨hσ, hσl⟩ := H.trans.2.2 z hz 0
  change AEMeasurable _ (sL z) at hσ
  change (sL z).map _ = _ at hσl
  rw [← inp_law hz] at hσ hσl
  refine ⟨hσ.comp_measurable (measurable_inp _), ?_⟩
  rw [← hσl, AEMeasurable.map_map_of_aemeasurable hσ (measurable_inp _).aemeasurable]; rfl

theorem bR_om (_ : Hyp) (hz : Typ z) : AEMeasurable (fun ω => bR (inp (ratio z) ω)) (Pw (total z)) := by
  have h := hz.meas
  rw [← inp_law hz.pos] at h
  exact h.comp_measurable (measurable_inp _)

/-- The event of the `n`-th cut, on the space of the samples. -/
abbrev SN (n : ℕ) (z : ℝ × ℝ) : Set (S05.D × Fld dWin) := {ω | NCut n (sg z ω).1 (sg z ω).2}

theorem SN_eq (H : Hyp) (hz : z ∈ positiveQuadrant) {n : ℕ} {B : Set CutSample} (hB : ∀ᵐ p ∂S44.cutLaw z, p ∈ B ↔ NCut n p.1 p.2) :
    SN n z =ᵐ[Pw (total z)] sg z ⁻¹' B := by
  obtain ⟨hs, hsl⟩ := sg_law H hz
  rw [← hsl] at hB
  exact eventuallyEqSet_iff.2 ((ae_of_ae_map hs hB).mono fun ω h => h.symm)

theorem SN_null (H : Hyp) (hz : z ∈ positiveQuadrant) (n : ℕ) : NullMeasurableSet (SN n z) (Pw (total z)) := by
  obtain ⟨B, hBm, hB, -, -⟩ := H.fresh_law hz n
  exact ((sg_law H hz).1.nullMeasurable hBm).congr (SN_eq H hz hB).symm

theorem SN_restrict (hz : z ∈ positiveQuadrant) (n : ℕ) :
    (sL z).restrict {w | NCut n w.1 (gE w)} = ((Pw (total z)).restrict (SN n z)).map (inp (ratio z)) := by
  rw [← inp_law hz, (emb _).restrict_map]; rfl

theorem transfer {Ω W P K : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P] [MeasurableSpace K] {μ : Measure Ω} {i : Ω → W}
    (hi : Measurable i) {σ : W → P} {k : W → K} {m : Measure W} (hm : m = μ.map i) (hσ : AEMeasurable σ m) (hk : AEMeasurable k m) {ν : Measure (P × K)}
    (h : m.map (fun w => (σ w, k w)) = ν) : AEMeasurable (fun ω => k (i ω)) μ ∧ μ.map (fun ω => (σ (i ω), k (i ω))) = ν := by
  subst hm
  refine ⟨hk.comp_measurable hi, ?_⟩
  rw [← h, AEMeasurable.map_map_of_aemeasurable (hσ.prodMk hk) hi.aemeasurable]; rfl

theorem cutLaw_fin (hz : z ∈ positiveQuadrant) (B : Set CutSample) : IsFiniteMeasure ((S44.cutLaw z).restrict B) := by
  have := J_prob hz
  have := critLaw_prob
  have : IsProbabilityMeasure (S44.cutLaw z) := by unfold S44.cutLaw; infer_instance
  infer_instance

/-- The fresh field, on the space of the samples. -/
theorem fresh_om (H : Hyp) (hz : z ∈ positiveQuadrant) (n : ℕ) :
    AEMeasurable (fun ω => kF n (sg z ω).1 (sg z ω).2 ω.2) ((Pw (total z)).restrict (SN n z)) ∧
    ∃ ν : Measure CutSample, IsFiniteMeasure ν ∧
      ((Pw (total z)).restrict (SN n z)).map (fun ω => (sg z ω, kF n (sg z ω).1 (sg z ω).2 ω.2)) = ν.prod (levelLaw 0) := by
  obtain ⟨B, -, -, hk, hM⟩ := H.fresh_law hz n
  have hσ : AEMeasurable (S44.signedSample 0) ((sL z).restrict {w | NCut n w.1 (gE w)}) := (H.trans.2.2 z hz 0).1.mono_measure Measure.restrict_le_self
  obtain ⟨a, b⟩ := transfer (measurable_inp (ratio z)) (SN_restrict hz n) hσ hk hM
  exact ⟨a, _, cutLaw_fin hz B, b⟩

/-- The second mark in the cut disk, on the space of the samples. -/
theorem mark_om (H : Hyp) (hz : z ∈ positiveQuadrant) (n : ℕ) {y : MarkedD → ℂ} (hy : Measurable y) :
    AEMeasurable (fun ω => yN n (y (sg z ω).1) (sg z ω)) ((Pw (total z)).restrict (SN n z)) := by
  obtain ⟨hs, hsl⟩ := sg_law H hz
  obtain ⟨B, hBm, hB, -, -⟩ := H.fresh_law hz n
  have hY := (H.marks_meas hz n hy hBm hB).2
  rw [← hsl, Measure.restrict_map_of_aemeasurable hs hBm] at hY
  rw [Measure.restrict_congr_set (SN_eq H hz hB)]
  exact hY.comp_aemeasurable (hs.mono_measure Measure.restrict_le_self)

theorem meas_pside : Measurable fun c : PinchDisk S05.D => c.side := measurable_snd.snd.fst.comp (comap_measurable _)
theorem meas_pdisk : Measurable fun c : PinchDisk S05.D => c.disk := measurable_fst.comp (comap_measurable _)

theorem offs (w : MarkedD × Fld dWin) (n : ℕ) : (bR w).exploration.offspring n = (rawCut 2 w.1 (gE w) n).map (pinchChild 2 w.1 (gE w)) := rfl

/-- The event that the `n`-th cut is the remaining disk. -/
theorem IO_null (H : Hyp) (a : Bool) (r : ℝ) (z₀ : ℝ × ℝ) (hz : Typ z) (n : ℕ) :
    NullMeasurableSet {ω | IO a r z₀ n (sg z ω)} (Pw (total z)) := by
  have hb := bR_om H hz
  have ho := (P155.meas_offspring n).comp_aemeasurable hb
  have h1 := (MoT.S06P1.measurable_elim true meas_ppos).comp_aemeasurable ho
  have h2 := (MoT.S06P1.measurable_elim a meas_pside).comp_aemeasurable ho
  have h3 := (MoT.S06P1.measurable_elim (0 : ℝ≥0) P155.meas_ptime).comp_aemeasurable ho
  have h4 := (measurable_hit (!a) (frO a r z₀)).comp_aemeasurable (aem_len hb)
  have hm : MeasurableSet {q : Bool × Bool × ℝ≥0 × ℝ≥0∞ | q.1 = false ∧ q.2.1 = !a ∧ (q.2.2.1 : ℝ≥0∞) = q.2.2.2} :=
    (measurable_fst (measurableSet_singleton false)).inter ((measurable_snd.fst (measurableSet_singleton (!a))).inter
      (measurableSet_eq_fun measurable_snd.snd.fst.coe_nnreal_ennreal measurable_snd.snd.snd))
  refine ((h1.prodMk (h2.prodMk (h3.prodMk h4))).nullMeasurable hm).congr (ae_of_all _ fun ω => propext ?_)
  show (((bR (inp (ratio z) ω)).exploration.offspring n).elim true _ = false ∧ ((bR (inp (ratio z) ω)).exploration.offspring n).elim a _ = !a ∧
    ((((bR (inp (ratio z) ω)).exploration.offspring n).elim 0 _ : ℝ≥0) : ℝ≥0∞) = hO a r z₀ (sg z ω)) ↔ IO a r z₀ n (sg z ω)
  rw [offs]
  unfold IO
  rcases h : rawCut 2 (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) n with _ | c
  · have h' : rawCut 2 (sg z ω).1 (sg z ω).2 n = none := h
    simp [h']
  · have h' : rawCut 2 (sg z ω).1 (sg z ω).2 n = some c := h
    rw [h']
    exact ⟨fun ⟨k1, k2, k3⟩ => ⟨c, rfl, k1, k2, k3⟩, fun ⟨c', e, k1, k2, k3⟩ => by obtain rfl := Option.some.inj e; exact ⟨k1, k2, k3⟩⟩

theorem IO_cut {a : Bool} {r : ℝ} {z₀ : ℝ × ℝ} {n : ℕ} {p : CutSample} (h : IO a r z₀ n p) : NCut n p.1 p.2 := h.imp fun _ k => ⟨k.1, k.2.1⟩

/-- The disk of the `n`-th cut. -/
theorem dO_aem (H : Hyp) (z₀ : ℝ × ℝ) (hz : Typ z) (n : ℕ) :
    AEMeasurable (fun ω => dO z₀ n (sg z ω)) ((Pw (total z)).restrict (SN n z)) := by
  have hS := SN_null H hz.pos n
  have hY := mark_om H hz.pos n (y := fun d => lab (ratio z₀) d.1) ((measurable_lab _).comp measurable_fst)
  have h1 := (MoT.S06P1.measurable_elim (((0, 0, 0), 0) : S05.D) meas_pdisk).comp_aemeasurable
    ((P155.meas_offspring n).comp_aemeasurable ((bR_om H hz).mono_measure (Measure.restrict_le_self (s := SN n z))))
  refine (h1.prodMk hY).congr ((ae_restrict_iff'₀ hS).2 (ae_of_all _ fun ω hω => ?_))
  obtain ⟨c, hc, -⟩ := hω
  show (((bR (inp (ratio z) ω)).exploration.offspring n).elim _ _, yN n _ _) = _
  rw [offs, show rawCut 2 (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) n = some c from hc]
  show _ = dO z₀ n (sg z ω)
  unfold dO yN
  rw [hc]; rfl

end CriticalFK.P766.J.P854
