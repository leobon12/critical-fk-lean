import CriticalFK.P933Clock
import CriticalFK.P474InversePrefixes
import CriticalFK.P933Plan
import CriticalFK.P474Families
import CriticalFK.P149CornerLaw
import CriticalFK.P231Lengths

/-! The inverse of an additive count clock, restricted to surviving levels. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P983
open P933

theorem inverse_tail {f g : ℝ≥0 → ℝ} {σ b t s : ℝ≥0}
    (hb : 0 < b) (hs : 0 < s)
    (hpre : ∀ r ≤ σ, f r ≤ t)
    (htail : ∀ r, f (σ + r) = (t : ℝ) + g (b * r))
    (hne : ∃ r, (s : ℝ) < g r) :
    sInf {r | ((t + s : ℝ≥0) : ℝ) < f r} =
      σ + sInf {r | (s : ℝ) < g r} / b := by
  have he : {r | ((t + s : ℝ≥0) : ℝ) < f r} =
      (fun r => σ + r / b) '' {r | (s : ℝ) < g r} := by
    ext r
    constructor
    · intro hr
      have hσ : σ ≤ r := by
        by_contra hn
        have hp := hpre r (le_of_not_ge hn)
        have hs' : (0 : ℝ) < s := hs
        simp only [mem_ofPred_eq, NNReal.coe_add] at hr
        linarith
      refine ⟨b * (r - σ), ?_, ?_⟩
      · have ht := htail (r - σ)
        rw [add_tsub_cancel_of_le hσ] at ht
        simpa only [mem_ofPred_eq, NNReal.coe_add, ht, add_lt_add_iff_left] using hr
      · change σ + (b * (r - σ)) / b = r
        rw [mul_div_cancel_left₀ _ (ne_of_gt hb), add_tsub_cancel_of_le hσ]
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_ofPred_eq, NNReal.coe_add, htail,
        mul_div_cancel₀ _ (ne_of_gt hb), add_lt_add_iff_left]
      exact hu
  rw [he]
  exact (Monotone.map_csInf_of_continuousAt
    (f := fun r : ℝ≥0 => σ + r / b)
    (continuous_const.add (continuous_id.div_const b)).continuousAt
    (fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right h (show 0 ≤ b from zero_le)))
    hne (OrderBot.bddBelow _)).symm

theorem duration_tail {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : ForkClocks D) :
    S05.duration 2 (redirectDisk z a u w) (redirectGeometry z c a u w) =
      (t : ℝ≥0∞) + S05.duration 2 (childDisk c a u w t D.ch)
        (childGeometry c a u w t D.ch) :=
  clock_sup_splice D.rate_pos H.nonneg H.before H.tail

theorem complete_tail {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : ForkClocks D) {s : ℝ≥0} (hs : 0 < s)
    (hl : (s : ℝ≥0∞) < S05.duration 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch)) :
    S05.completeAt 2 (redirectDisk z a u w) (redirectGeometry z c a u w) (t + s) =
      D.start + S05.completeAt 2 (childDisk c a u w t D.ch)
        (childGeometry c a u w t D.ch) s / D.rate := by
  apply inverse_tail D.rate_pos hs H.before H.tail
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hl
  refine ⟨r, ?_⟩
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hr
  exact Real.lt_toNNReal_iff_coe_lt.1 hr

/-- A stored path which is not zero agrees with the raw splits at almost every time. -/
theorem raw_of_ne {d : S05.MarkedD} {g : S05.Geometry}
    (hn : ∃ r, (S05.lengthReadout 2 d g).val r ≠ 0) :
    ∀ᵐ r : ℝ, 0 < r → (S05.lengthReadout 2 d g).val r.toNNReal = P475.rawSplit 2 d g r.toNNReal := by
  rw [S05.lengthReadout_two] at hn ⊢
  by_cases h : ∃ z : S05.LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = S05.rawSplit 2 d g t.toNNReal
  · obtain ⟨z, hz⟩ := h
    rw [S05.pathReadout_of hz]
    exact hz
  · obtain ⟨r, hr⟩ := hn
    refine (hr ?_).elim
    have he : S05.pathReadout 2 d g = S05.constantLengths 0 := by
      unfold S05.pathReadout
      exact dite_eq_right h
    rw [he]
    rfl

theorem signed_corner (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : S05.Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c,
      S07.CornerRegular (P474.inputPath c w) := by
  have hr := (P149.L5_1_of.2 z hz).2.1
  rw [← (P474.cuttingLaw h hz).2.1.2.1] at hr
  have hc := ae_of_ae_map
    (S07.measurable_branchPath.comp_aemeasurable (P474.cuttingLaw h hz).1.1) hr
  rw [← (ht.2.2 z hz c).2] at hc
  exact ae_of_ae_map (ht.2.2 z hz c).1 hc

theorem redirect_raw (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : S05.Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) {u : ℝ} (hu : 0 < u) (huz : u < S07.coordinate a z) :
    ∀ᵐ w ∂S07.signedInputLaw z c, ∀ᵐ r : ℝ, 0 < r →
      (redirected z c a u w).2.val r.toNNReal =
        P475.rawSplit 2 (redirectDisk z a u w) (redirectGeometry z c a u w) r.toNNReal := by
  have hv := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * S44.sideLabel z a u,
      (z.1 + z.2) * (1 - S44.sideLabel z a u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  have hc := signed_corner ht h hz' c
  rw [← P474.remark_split hz c (S44.sideLabel z a u)] at hc
  have hc' := ae_of_ae_map (P474.measurable_remark (S44.sideLabel z a u)).aemeasurable hc
  filter_upwards [hc'] with w hw
  apply raw_of_ne (d := redirectDisk z a u w) (g := redirectGeometry z c a u w)
  refine ⟨0, fun he => ?_⟩
  have hp := hw.2.2.2.1 0 (by simpa using hw.1)
  change (S05.lengthReadout 2 (redirectDisk z a u w)
    (redirectGeometry z c a u w)).val 0 ∈ F04.positiveQuadrant at hp
  rw [he] at hp
  exact (lt_irrefl (0 : ℝ)) hp.1

/-- The two remaining marked states at the corresponding capacity times. -/
def parentState {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (s : ℝ≥0) : S05.MarkedD :=
  P100.state 2 (redirectDisk z a u w) (redirectGeometry z c a u w)
    (D.start + S05.completeAt 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) s / D.rate)

def childState {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (s : ℝ≥0) : S05.MarkedD :=
  P100.state 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch)
    (S05.completeAt 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) s)

/-- Equality of fields and ordered boundary marks in two disk charts.
This contains no quantum boundary measure or length equality. -/
def StateCorrespondence (d e : S05.MarkedD) : Prop :=
  ∃ ψ : S04.DiskAut,
    S05.unitField 2 e.1.1 = MoT.chg 2 dWin (S04.autMap ψ) (S05.unitField 2 d.1.1) ∧
    S04.autMap ψ e.1.2 = d.1.2 ∧ S04.autMap ψ e.2 = d.2 ∧
    ‖e.1.2‖ = 1 ∧ ‖e.2‖ = 1 ∧ e.1.2 ≠ e.2

theorem split_of_correspondence {d e : S05.MarkedD} {g h : S05.Geometry}
    {r q : ℝ≥0} (hc : StateCorrespondence (P100.state 2 d g r) (P100.state 2 e h q))
    (hd : P231.Intr (P100.state 2 d g r).1.1)
    (he : P231.Intr (P100.state 2 e h q).1.1) :
    S05.splitAt 2 d g r = S05.splitAt 2 e h q := by
  obtain ⟨ψ, hu, es, et, n1, n2, hne⟩ := hc
  have hb := hd.boundary he hu
  have hm := hd.mass he hu
  have ha := P104.arc_mass ψ he.circle n1 n2 hne
  rw [← hb, es, et] at ha
  have ex : S04.arcMeasure ((P100.state 2 d g r).1.1.2.2 : Measure ℂ)
      (P100.state 2 d g r).1.2 (P100.state 2 d g r).2 univ =
    S04.arcMeasure ((P100.state 2 e h q).1.1.2.2 : Measure ℂ)
      (P100.state 2 e h q).1.2 (P100.state 2 e h q).2 univ := by
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact ha
  have esplit : ∀ (d : S05.MarkedD) (g : S05.Geometry) (s : ℝ≥0),
      S05.splitAt 2 d g s =
      ((S04.arcMeasure ((P100.state 2 d g s).1.1.2.2 : Measure ℂ)
        (P100.state 2 d g s).1.2 (P100.state 2 d g s).2 univ).toReal,
       (((P100.state 2 d g s).1.1.2.2 : Measure ℂ) univ).toReal -
        (S04.arcMeasure ((P100.state 2 d g s).1.1.2.2 : Measure ℂ)
          (P100.state 2 d g s).1.2 (P100.state 2 d g s).2 univ).toReal) := fun _ _ _ => rfl
  rw [esplit, esplit, ex, hm]

/-- Prove the legacy/a.e. reader equation for the actual selected negative
child, using its raw/pinched record and strict cut-label bounds (P933Cut).
P475.pathReadout_of_ne applies if this child's reader is nonzero; the parent's
nonzero reader alone is insufficient. No inverse-clock or state-correspondence proof is needed. -/
def Gap1 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < S07.coordinate a z → ∀ᵐ w ∂S07.signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ForkClocks D →
          S05.lengthReadout 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) =
            P475.pathReadout 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch)

/-- Compare the remaining charts inside the negative cut, transporting the
pulled field and the ordered tip/target primes. Use ForkData.trace, label,
raw_eq and pinched; P100Rem and P231Lengths.state_twin give the chart pattern.
Work at a.e. positive live elapsed quantum time; complete_tail supplies the
parent inverse time. No measure identification is needed. -/
def Gap2 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < S07.coordinate a z → ∀ᵐ w ∂S07.signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ForkClocks D →
          ∀ᵐ s : ℝ, 0 < s → (s.toNNReal : ℝ≥0∞) <
            S05.duration 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) →
              StateCorrespondence (parentState D s.toNNReal) (childState D s.toNNReal)

/-- Establish intrinsic boundary measures on the two remaining disks at a.e.
positive live elapsed time. Use the marked-past and offspring laws in P5_3,
P231Tests.ae_post_test/ae_child_test, P231Intrinsic and the P474PostSplits
measurable readers. Pull back to signedInputLaw with Q13_transport and remark_split.
Keep all crossing times inside the sample-a.e. assertion; use crossing_unique
or the countable cut records. Independent of Gap2. -/
def Gap3 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < S07.coordinate a z → ∀ᵐ w ∂S07.signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ForkClocks D →
          ∀ᵐ s : ℝ, 0 < s → (s.toNNReal : ℝ≥0∞) <
            S05.duration 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) →
              P231.Intr (parentState D s.toNNReal).1.1 ∧
                P231.Intr (childState D s.toNNReal).1.1

theorem raw_tail_of_states {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : ForkClocks D) {s : ℝ≥0} (hs : 0 < s)
    (hc : (s : ℝ≥0∞) < S05.duration 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) →
      StateCorrespondence (parentState D s) (childState D s))
    (hi : (s : ℝ≥0∞) < S05.duration 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) →
      P231.Intr (parentState D s).1.1 ∧ P231.Intr (childState D s).1.1) :
    P475.rawSplit 2 (redirectDisk z a u w) (redirectGeometry z c a u w) (t + s) =
      P475.rawSplit 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) s := by
  have hl : ((t + s : ℝ≥0) : ℝ≥0∞) <
      S05.duration 2 (redirectDisk z a u w) (redirectGeometry z c a u w) ↔
      (s : ℝ≥0∞) < S05.duration 2 (childDisk c a u w t D.ch)
        (childGeometry c a u w t D.ch) := by
    rw [duration_tail D H, ENNReal.coe_add]
    exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top
  unfold P475.rawSplit
  by_cases hs' : (s : ℝ≥0∞) < S05.duration 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch)
  · rw [ite_eq_left hs', ite_eq_left (hl.2 hs'), complete_tail D H hs hs']
    exact split_of_correspondence (hc hs') (hi hs').1 (hi hs').2
  · rw [ite_eq_right hs', ite_eq_right (mt hl.1 hs')]

theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P933.Gap4 := by
  intro ht h z hz c a u hu huz
  filter_upwards [redirect_raw ht h hz c a hu huz,
    h1 ht h z hz c a u hu huz, h2 ht h z hz c a u hu huz,
    h3 ht h z hz c a u hu huz] with w hr hread hchart hintr
  intro t hc D H
  refine ⟨hread t hc D H, ?_⟩
  have hr' : ∀ᵐ s : ℝ, 0 < (t : ℝ) + s → (redirected z c a u w).2.val ((t : ℝ) + s).toNNReal =
      P475.rawSplit 2 (redirectDisk z a u w) (redirectGeometry z c a u w) ((t : ℝ) + s).toNNReal :=
    (measurePreserving_add_left volume (t : ℝ)).quasiMeasurePreserving.ae hr
  filter_upwards [hchart t hc D H, hintr t hc D H, hr'] with s hcs his hrs hs
  have ht : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
    rw [Real.toNNReal_add t.coe_nonneg hs.le, Real.toNNReal_coe]
  rw [← ht, hrs (add_pos_of_nonneg_of_pos t.coe_nonneg hs), ht]
  exact raw_tail_of_states D H (Real.toNNReal_pos.2 hs) (hcs hs) (his hs)

end CriticalFK.P983
