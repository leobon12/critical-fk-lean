import CriticalFK.P2124Numbers
import CriticalFK.P1192Transfer
import CriticalFK.P1291Local

/-! P2124: an entry of a sweep which stands at one jump (`Located`), sequences of samples, and general rules for `Surely`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2124
open I01 P564 P1192

/-- The step number n of a sweep, whose sides had the lengths b at the start and whose steps are w, is close to sp. -/
def StepNear {k : ℕ+} {M : ST1.Decorated k} (ε P : ℝ) (b : S08.SideLengths) (w : List F14.Step) (n : ℕ) (e : PeelEvent M) (sp : Spot) : Prop :=
  |(e.child.filling.1 : ℝ) / P - sp.size| < ε ∧
  match e.step with
  | .face _ _ => sp.up = true
  | .bridge s j => sp.up = false ∧ s = sp.side ∧ |(lowOf b w n s : ℝ) / P - sp.low| < ε ∧ |(landOf b w n j s : ℝ) / P - sp.land| < ε

/-- The entry r is the disk of a step of the sweep number `sp.piece`, close to sp. -/
def Hits (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (r : EntryMode × Option ℕ) (ε : ℝ) (sp : Spot) : Prop :=
  ∃ q d z n e, (finiteMosaicPieces x P c.key.requests m)[sp.piece]? = some q ∧ mosaicCaller x q.request.address = some d ∧ q.before = some z ∧
    q.events[n]? = some e ∧ r = (callerMode x.2.1 (detachedCaller x.2.1 d e), some e.child.filling.1) ∧
    StepNear ε P z.frame.lengths (q.events.map (·.step)) n e sp

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales)

/-- **The entry R stands at the jump sp** of one sweep, along all keys whose scales tend to s. -/
structure Located (R : EntryRead) (sp : Spot) : Prop where
  size : 0 < sp.size
  low : 0 ≤ sp.low
  sweep : ∃ a u v, requestAt c sp.piece = some (.sweep a u v)
  near : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z =>
    Hits c (p.finite j z.1) (p.scale j) z.2 (R (p.finite j z.1) (p.scale j) z.2) ε sp

variable {p c bound s}

theorem _root_.CriticalFK.P1192.Surely.eventually {A B : ℕ → Ω × MosaicMarks → Prop} (h : Surely p c bound s A) (N : ℕ)
    (hAB : ∀ j ≥ N, ∀ z, A j z → B j z) : Surely p c bound s B := fun κ hκ =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h κ hκ) (.of_forall fun _ => zero_le)
    ((eventually_ge_atTop N).mono fun j hj => measure_mono fun z hz hz' => hz (hAB j hj z hz'))

/-- **Rule of sequences.** The sets B N hold surely; along every sequence of samples which lies in B N from some place on, for every N, the
claim holds from some place on. Then the claim holds surely. -/
theorem surely_of_seq {A : ℕ → Ω × MosaicMarks → Prop} {B : ℕ → ℕ → Ω × MosaicMarks → Prop} (hB : ∀ N, Surely p c bound s (B N))
    (h : ∀ (J : ℕ → ℕ) (z : ℕ → Ω × MosaicMarks), (∀ n, n ≤ J n) → (∀ n, B n (J n) (z n)) → ∃ n, A (J n) (z n)) : Surely p c bound s A := by
  by_contra hA
  have h1 : ∀ N, ∃ j ≥ N, ∃ z, B N j z ∧ ¬ A j z := fun N => by
    by_contra h2
    push Not at h2
    exact hA ((hB N).eventually N h2)
  choose J hJ z hz hz' using h1
  obtain ⟨n, hn⟩ := h J z hJ hz
  exact hz' n hn

/-- What holds almost surely for the samples holds surely. -/
theorem surely_of_ae [IsProbabilityMeasure p.law] {T : ℕ → Ω × MosaicMarks → Prop} (hT : ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, T j z) :
    Surely p c bound s T := fun κ _ => by
  have : ∀ j, givenKey p c bound j (κ j) {z | ¬ T j z} = 0 := fun j =>
    ae_iff.1 ((cond_absolutelyContinuous (μ := finiteChartMeasure p c bound j)).ae_le (hT j))
  simp only [this]
  exact tendsto_const_nhds

/-- What holds surely holds at some sample, if there are keys. -/
theorem exists_of_surely {F : LocalReaders} {L : BlockLimits Ω} (h : IsBlockExtraction p F L) {κ : ℕ → RawChartKey c} (hκ : AlongKeys p c bound s κ)
    {A : ℕ → Ω × MosaicMarks → Prop} (hA : Surely p c bound s A) (N : ℕ) : ∃ j ≥ N, ∃ z, A j z := by
  obtain ⟨-, hfinL, hfin, -⟩ := h.2.2.2.2.2 c bound
  obtain ⟨j, h1, h2, h3⟩ := (hκ.1.and (((hA κ hκ).eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop N))).exists
  have := hfin j
  have hp : IsProbabilityMeasure (givenKey p c bound j (κ j)) := cond_isProbabilityMeasure h1.1
  refine ⟨j, h3, by_contra fun hn => ?_⟩
  have : {z | ¬ A j z} = univ := eq_univ_of_forall fun z hz => hn ⟨z, hz⟩
  rw [this, measure_univ] at h2
  exact lt_irrefl _ h2

/-- The target lists visit every slot. -/
theorem visits_ae (hp : IsPrimaryExtraction p) (j : ℕ) : ∀ᵐ ω ∂p.law, P1291.Visits (p.finite j ω).2.1.2 := by
  refine ae_of_ae_map (f := p.finite j) (p := fun x : PalmSample => P1291.Visits x.2.1.2) (hp.2.1 j).2.1.aemeasurable ?_
  rw [(hp.2.1 j).2.2]
  exact ae_of_ae_map (f := P562.palmTape) P562.palmTape_measurable.aemeasurable ((P562.pairLaw_tape_ac _).ae_le P1291.visits_ae)

/-- The chart is realized. -/
theorem surely_real {F : LocalReaders} {L : BlockLimits Ω} (h : IsBlockExtraction p F L) (B : BorelReads) :
    Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ P1291.Visits (p.finite j z.1).2.1.2 := by
  have : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  refine surely_of_ae fun j => ?_
  filter_upwards [ae_restrict_mem₀ (B.marks Ω p h.1 c bound j).1,
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (visits_ae h.1.1 j))] with z z1 z2
  exact ⟨z1.2, z2⟩
end

end CriticalFK.P2124
