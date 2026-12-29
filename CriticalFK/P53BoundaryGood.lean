import CriticalFK.P53BoundaryWeyl
import CriticalFK.P62BoundaryProbability
import MoT.S03A9AE
import CriticalFK.P47LocalConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53.Boundary
open MoT.S03A2 MoT.S03A1B P62.Boundary

def Good (I : Set ℝ) (μ : Measure ℝ) : Prop :=
  S04.LocalFiniteOn I μ ∧ (∀ x, μ {x} = 0) ∧
    ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ I → 0 < μ O

theorem good_weight {I : Set ℝ} (hI : IsOpen I) {μ : Measure ℝ} (H : Good I μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w I) (hp : ∀ x ∈ I, 0 < w x) :
    Good I (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  refine ⟨weighted_local hI H.1 hw,
    fun x => withDensity_absolutelyContinuous _ _ (H.2.1 x), ?_⟩
  intro O hO hn hs
  apply pos_iff_ne_zero.mpr
  intro hz
  have he := (withDensity_apply_eq_zero'
    (local_aemeasurable hI H.1.1 hw).ennreal_ofReal).mp hz
  have hh : {x | ENNReal.ofReal (w x) ≠ 0} ∩ O = O :=
    inter_eq_right.mpr fun x hx => (ENNReal.ofReal_pos.mpr (hp x (hs hx))).ne'
  rw [hh] at he
  exact (H.2.2 O hO hn hs).ne' he

def SequenceGood {U : Window} (a : ℕ → ℝ) (I : Set ℝ) (h : Fld U) : Prop :=
  (∀ n, EdgeEvent (a n) I h) ∧ ∃ μ : Measure ℝ,
    Vg I (fun n => S04.boundaryBelow (a n) I h) μ ∧ Good I μ

theorem sequenceGood_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    {h : Fld U} (H : SequenceGood a I h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U ∪ onLine I)) :
    SequenceGood a I (h + regular U u) := by
  obtain ⟨hg, μ, hv, hm⟩ := H
  have hc : ContinuousOn (fun x : ℝ => u (x : ℂ)) I :=
    hu.comp Complex.continuous_ofReal.continuousOn (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  refine ⟨fun n => (edge_weyl hI (hg n) hu).1,
    μ.withDensity (fun x => ENNReal.ofReal (Real.exp (u (x : ℂ)))), ?_,
    good_weight hI.1 hm hc.rexp (fun _ _ => Real.exp_pos _)⟩
  have he (n : ℕ) : S04.boundaryBelow (a n) I (h + regular U u) =
      (S04.boundaryBelow (a n) I h).withDensity
        (fun x => ENNReal.ofReal (Real.exp (a n / 2 * u (x : ℂ)))) := by
    simp only [S04.boundaryBelow, (edge_weyl hI (hg n) hu).2, withDensity_smul_measure]
  simp only [he]
  have hh : Tendsto (fun n => a n / 2) atTop (𝓝 (1 : ℝ)) := by
    convert ht.div_const 2 using 1 <;> norm_num
  simpa only [one_mul] using vague_exp hI.1 hv
    (fun n => below_local (ha n) I h) hc hh

theorem reference_good (hN : S32.F1_NoAtoms) (hF : S32.F3_FullSupport)
    {z r : ℝ} (hr : 0 < r) :
    ∀ᵐ Z ∂S01.diskLaw z r, Good (S32.edgeInterval z r) (S32.boundaryReference z r Z) := by
  filter_upwards [diskChaos_local z r, hN z r hr, hF z r hr] with Z hl hn hf
  have hp : 0 < ENNReal.ofReal S32.criticalExponent :=
    ENNReal.ofReal_pos.mpr S32.criticalExponent_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [S32.boundaryReference, Measure.smul_apply, hl.1]
  · intro K hK hKI
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hl.2 K hK hKI)
  · intro x
    simp [S32.boundaryReference, Measure.smul_apply, hn x]
  · intro O hO hn hOI
    exact ENNReal.mul_pos hp.ne' (hf O hO hOI hn).ne'

theorem mixed_good_subsequence (hN : S32.F1_NoAtoms) (hF : S32.F3_FullSupport)
    (hR : S32.R1_SignedRadius) {z r : ℝ} (hr : 0 < r)
    {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝[<] 2))
    {P : Measure (Fld (halfBallW z r))} (H : DomMixed z r P) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂P,
      SequenceGood (a ∘ ns) (S32.edgeInterval z r) h := by
  letI : IsProbabilityMeasure (S01.diskLaw z r) := diskLaw_probability z r
  have hconv : S04.LocalMeasureProbability (S01.diskLaw z r)
      (S32.edgeInterval z r) atTop
      (fun n Z => S04.boundaryBelow (a n) (S32.edgeInterval z r)
        (S03F1.evenFld (halfBallW z r) Z)) (S32.boundaryReference z r) :=
    fun f hf hc hs ε hε => ((hR z r hr).1 f hf hc hs ε hε).comp ht
  have hg := reference_good hN hF (z := z) hr
  obtain ⟨ns, hns, hv⟩ := exists_vague_subseq isOpen_Ioo
    (fun n Z => below_local (ha n).2 _ _) (hg.mono fun Z hZ => hZ.1) hconv
  have hgood : ∀ᵐ Z ∂S01.diskLaw z r,
      SequenceGood (a ∘ ns) (S32.edgeInterval z r)
        (S03F1.evenFld (halfBallW z r) Z) := by
    have hG := P47.disk_gff (z : ℂ) r
    filter_upwards [hv, hg, ae_all_iff.mpr (fun n =>
      MoT.S03A9A.ae_edge (ha (ns n)) hG)] with Z hv hg he
    exact ⟨fun n => ⟨(he n).lim, (he n).bands⟩, _, hv, hg⟩
  refine ⟨ns, hns, ?_⟩
  have hcl : IsClosed {w : ℂ | 0 ≤ w.im} :=
    isClosed_le continuous_const Complex.continuous_im
  letI : LocallyCompactSpace (halfA z r) :=
    (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  have hB : points (halfBallW z r) ⊆ halfA z r := fun w hw => ⟨hw.1, show 0 ≤ w.im from le_of_lt hw.2⟩
  have hA : points (halfBallW z r) ∪ onLine (S32.edgeInterval z r) ⊆ halfA z r := by
    rintro w (hw | ⟨x, hx, rfl⟩)
    · exact hB hw
    · exact ⟨MoT.S03A9A.real_ball.mpr hx, by simp⟩
  apply dom_event (A := halfA z r)
    (E := S03F1.evenFld (halfBallW z r))
    (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) hB (halfA_closure z r)
    (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le z r))
    (fun h u hu hh => sequenceGood_add (flat_half z r) (fun n => (ha (ns n)).2)
      ((tendsto_nhds_of_tendsto_nhdsWithin ht).comp hns.tendsto_atTop) hh (hu.mono hA))
    _ (S03S2.domMixed_iff.mp H)
  intro Ω _ Q Z hZ
  have hz := (S03S2.gff_iff_zb.mp hZ).2
  have he : Q.map Z = S01.diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
  rw [← he] at hgood
  exact ae_of_ae_map hz.measurable.aemeasurable hgood

end CriticalFK.P53.Boundary
