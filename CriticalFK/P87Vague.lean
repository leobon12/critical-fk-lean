import MoT.S03A2A
import IGBlueprint.Lib.N76_1
import IGBlueprint.Lib.N76_1VagueCertificate
import LQGMetric.Papers.DFGPS.T12P2D
import QuantumZipper.Proofs.LQG.GoodSample
import CriticalFK.S04DefsLimits

/-! General facts on vague limits, on the line and in the plane at once: a
countable family of tests, almost sure limits along a subsequence, the pull
back by an injective map, and weights which tend to one. -/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.S03A2 IGBlueprint.Lib.N76_1VagueCertificate IGBlueprint.Lib.N76_1VagueLocal
open scoped ENNReal NNReal Classical
namespace CriticalFK.P87

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Countably many tests decide vague convergence on an open set. -/
theorem exists_family {U : Set X} (hU : IsOpen U) :
    ∃ F : Set (X → ℝ), F.Countable ∧ (∀ f ∈ F, LocalTest U f) ∧
      ∀ (m : ℕ → Measure X) (μ : Measure X), LocFin U m → μ Uᶜ = 0 →
        (∀ K, IsCompact K → K ⊆ U → μ K < ⊤) →
        (∀ f ∈ F, Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂μ))) → Vg U m μ := by
  obtain ⟨K, hK, hKU, -, -, -, hCover⟩ := exists_compact_cover hU
  choose D hDc hDt hDa using fun n => exists_dense_compact (U := U) (hK n)
  have hB (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) hU (hKU n)
  choose φ hφ1 hφc hφU hφr using hB
  refine ⟨⋃ n, (D n ∪ {⇑(φ n)}), countable_iUnion fun n => (hDc n).union (countable_singleton _),
    fun f hf => ?_, fun m μ hm h0 hfin hF => ⟨h0, hfin, fun f hf hfc hfU => ?_⟩⟩
  · obtain ⟨n, hn | hn⟩ := mem_iUnion.1 hf
    · exact (hDt n f hn).1
    · rw [mem_singleton_iff.1 hn]; exact ⟨(φ n).continuous, hφc n, hφU n⟩
  obtain ⟨n, hn⟩ := hCover (tsupport f) hfU hfc
  -- the masses of the compact set are bounded by the integrals of `φ n`
  have hφF := hF _ (mem_iUnion.2 ⟨n, Or.inr rfl⟩)
  have hφ0 : ∀ z, 0 ≤ φ n z := fun z => (hφr n z).1
  set C : ℝ := (∫ z, φ n z ∂μ) + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ ∫ z, φ n z ∂μ := integral_nonneg fun z => hφ0 z
    linarith
  have hbound : ∀ (ρ : Measure X), ρ (tsupport (φ n)) < ⊤ → ∀ g ∈ D n, ∀ η > 0,
      (∀ z, |f z - g z| ≤ η) → |∫ z, f z ∂ρ - ∫ z, g z ∂ρ| ≤ η * ∫ z, φ n z ∂ρ := by
    intro ρ hρ g hg η _ hη
    have hKs : K n ⊆ tsupport (φ n) := fun z hz => subset_tsupport _ (by
      rw [Function.mem_support, hφ1 n hz]; exact one_ne_zero)
    have h1 : Integrable f ρ := integrable_cc hf hfc (hn.trans hKs) hρ
    have h2 : Integrable g ρ :=
      integrable_cc (hDt n g hg).1.1 (hDt n g hg).1.2.1 ((hDt n g hg).2.trans hKs) hρ
    have h3 : Integrable (φ n) ρ := integrable_cc (φ n).continuous (hφc n) subset_rfl hρ
    rw [← integral_sub h1 h2, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (h1.sub h2).abs
      (h3.const_mul η) fun z => ?_)
    by_cases hz : z ∈ K n
    · simpa [hφ1 n hz] using hη z
    · have a1 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hn h)
      have a2 : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ((hDt n g hg).2 h)
      have := mul_nonneg ((abs_nonneg _).trans (hη z)) (hφ0 z)
      simpa [a1, a2] using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hDa n f ⟨hf, hfc, hfU⟩ hn (ε / (4 * C)) (by positivity)
  filter_upwards [hm _ (hφc n) (hφU n), (tendsto_order.1 hφF).2 C (by linarith),
    Metric.tendsto_nhds.1 (hF g (mem_iUnion.2 ⟨n, Or.inl hg⟩)) (ε / 4) (by positivity)] with j h1 h2 h3
  have b1 := hbound (m j) h1 g hg _ (by positivity) hfg
  have b2 := hbound μ (hfin _ (hφc n) (hφU n)) g hg _ (by positivity) hfg
  have e : ε / (4 * C) * C = ε / 4 := by field_simp
  have c1 : ε / (4 * C) * ∫ z, φ n z ∂m j ≤ ε / 4 := by
    rw [← e]; exact mul_le_mul_of_nonneg_left h2.le (by positivity)
  have c2 : ε / (4 * C) * ∫ z, φ n z ∂μ ≤ ε / 4 := by
    rw [← e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.dist_eq] at h3 ⊢
  have d1 := abs_le.1 (b1.trans c1)
  have d2 := abs_le.1 (b2.trans c2)
  have d3 := abs_lt.1 h3
  exact abs_lt.2 ⟨by linarith [d1.1, d2.2, d3.1], by linarith [d1.2, d2.1, d3.2]⟩

/-- The pull back of a measure by a map with the left inverse `G`; the measure
is read on the image of `V` only. -/
def pull (V : Set X) (F G : X → X) (m : Measure X) : Measure X :=
  ((m.restrict (F '' V)).map G).restrict V

/-- An injective map of an open set onto an open image, with continuous inverse. -/
structure Inj (V U : Set X) (F G : X → X) : Prop where
  openV : IsOpen V
  openI : IsOpen (F '' V)
  maps : MapsTo F V U
  cont : ContinuousOn F V
  contI : ContinuousOn G (F '' V)
  left : ∀ x ∈ V, G (F x) = x

variable {V U : Set X} {F G : X → X}

theorem Inj.injOn (h : Inj V U F G) : InjOn F V := fun x hx y hy e => by
  rw [← h.left x hx, e, h.left y hy]

theorem Inj.measurableSet (h : Inj V U F G) {B : Set X} (hB : MeasurableSet B) (hBV : B ⊆ V) :
    MeasurableSet (F '' B) := by
  have e : F '' B = F '' V ∩ G ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem F (hBV hx), by rw [mem_preimage, h.left x (hBV hx)]; exact hx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rw [mem_preimage, h.left x hx] at hy
      exact mem_image_of_mem F hy
  rw [e]
  have h2 : Measurable ((F '' V).domRestrict G) := h.contI.domRestrict.measurable
  convert h.openI.measurableSet.subtype_image (h2 hB) using 1
  ext y
  constructor
  · rintro ⟨hy, hyB⟩
    exact ⟨⟨y, hy⟩, hyB, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzB, rfl⟩
    exact ⟨hz, hzB⟩

theorem Inj.aemeas (h : Inj V U F G) (m : Measure X) {B : Set X} (hBV : B ⊆ V) :
    AEMeasurable G (m.restrict (F '' B)) :=
  (h.contI.aemeasurable h.openI.measurableSet).mono_measure
    (Measure.restrict_mono (image_mono hBV) le_rfl)

theorem Inj.pull_restrict (h : Inj V U F G) (m : Measure X) {B : Set X} (hB : MeasurableSet B)
    (hBV : B ⊆ V) : (pull V F G m).restrict B = (m.restrict (F '' B)).map G := by
  ext A hA
  rw [pull, Measure.restrict_restrict hB, inter_eq_left.2 hBV, Measure.restrict_apply hA,
    Measure.map_apply_of_aemeasurable (h.aemeas m subset_rfl) (hA.inter hB),
    Measure.map_apply_of_aemeasurable (h.aemeas m hBV) hA,
    Measure.restrict_apply' h.openI.measurableSet, Measure.restrict_apply' (h.measurableSet hB hBV)]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨h1, h2⟩, x, hx, rfl⟩
    have h2' : G (F x) ∈ B := h2
    rw [h.left x hx] at h2'
    exact ⟨h1, mem_image_of_mem F h2'⟩
  · rintro ⟨h1, x, hx, rfl⟩
    exact ⟨⟨h1, by show G (F x) ∈ B; rw [h.left x (hBV hx)]; exact hx⟩, mem_image_of_mem F (hBV hx)⟩

theorem Inj.pull_apply (h : Inj V U F G) (m : Measure X) {B : Set X} (hB : MeasurableSet B)
    (hBV : B ⊆ V) : pull V F G m B = m (F '' B) := by
  have e := congrArg (fun ρ : Measure X => ρ univ) (h.pull_restrict m hB hBV)
  simp only [Measure.restrict_apply_univ] at e
  rw [e, Measure.map_apply_of_aemeasurable (h.aemeas m hBV) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

theorem pull_off (hV : IsOpen V) (m : Measure X) : pull V F G m Vᶜ = 0 := by
  rw [pull, Measure.restrict_apply hV.measurableSet.compl]; simp

theorem Inj.eq_pull (h : Inj V U F G) {m n : Measure X} (hn : n Vᶜ = 0)
    (H : ∀ B ⊆ V, MeasurableSet B → n B = m (F '' B)) : n = pull V F G m := by
  have hr : ∀ ρ : Measure X, ρ Vᶜ = 0 → ρ.restrict V = ρ := fun ρ hρ =>
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hρ)
  rw [← hr n hn, ← hr _ (pull_off h.openV m)]
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    H _ inter_subset_right (hB.inter h.openV.measurableSet),
    h.pull_apply m (hB.inter h.openV.measurableSet) inter_subset_right]

theorem Inj.pull_finite (h : Inj V U F G) {m : Measure X} (hm : ∀ K, IsCompact K → K ⊆ U → m K < ⊤)
    {K : Set X} (hK : IsCompact K) (hKV : K ⊆ V) : pull V F G m K < ⊤ := by
  rw [h.pull_apply m hK.measurableSet hKV]
  exact hm _ (hK.image_of_continuousOn (h.cont.mono hKV)) ((image_mono hKV).trans h.maps.image_subset)

theorem Inj.vg (h : Inj V U F G) {m : ℕ → Measure X} {μ : Measure X} (H : Vg U m μ) :
    Vg V (fun n => pull V F G (m n)) (pull V F G μ) := by
  refine ⟨pull_off h.openV μ, fun K hK hKV => h.pull_finite H.2.1 hK hKV, fun f hf hfc hfV => ?_⟩
  obtain ⟨g1, g2, g3⟩ := IGBlueprint.Lib.N76_1.pull_test h.openI (F := G) (G := F) h.contI h.cont
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; rw [h.left x hx]; exact hx)
    (fun x hx => mem_image_of_mem F hx)
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; rw [h.left x hx]) h.left hf hfc hfV
  have key : ∀ ρ : Measure X, ∫ x, f x ∂pull V F G ρ =
      ∫ y, (if y ∈ F '' V then f (G y) else 0) ∂ρ := by
    intro ρ
    rw [pull, integral_restrict_tsupport hfV,
      integral_map (h.aemeas ρ subset_rfl) hf.aestronglyMeasurable]
    rw [← integral_indicator h.openI.measurableSet]
    rfl
  simp only [key]
  exact H.2.2 _ g1 g2 (g3.trans h.maps.image_subset)

theorem aemeas_of_off {Y : Type} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (hV : IsOpen V) {μ : Measure X} (hμ : μ Vᶜ = 0)
    {f : X → Y} (hf : ContinuousOn f V) : AEMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := V) (μ := μ) (by rw [ae_iff]; exact hμ)]
  exact hf.aemeasurable hV.measurableSet

/-- Weights with exponents which tend to zero do not change the vague limit. -/
theorem vague_weight (hV : IsOpen V) {m : ℕ → Measure X} {μ : Measure X}
    (h0 : ∀ n, m n Vᶜ = 0) (hm : ∀ n K, IsCompact K → K ⊆ V → m n K < ⊤) (H : Vg V m μ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {L : X → ℝ} (hL : ContinuousOn L V) :
    Vg V (fun n => (m n).withDensity (fun z => ENNReal.ofReal (Real.exp (c n * L z)))) μ := by
  refine ⟨H.1, H.2.1, fun f hf hfc hfU => ?_⟩
  have hconv := QuantumZipper.GoodSample.tendsto_integral_exp_mul hV
    (Eventually.of_forall hm) H.2.2 (v := fun n z => c n * L z) (v0 := fun _ => 0)
    continuousOn_const (Eventually.of_forall fun n => continuousOn_const.mul hL) ?_ hf hfc hfU
  · have he : ∀ n, (∫ z, f z ∂(m n).withDensity
          (fun z => ENNReal.ofReal (Real.exp (c n * L z)))) =
          ∫ z, Real.exp (c n * L z) * f z ∂m n := by
      intro n
      have hm' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (c n * L z))) (m n) :=
        (aemeas_of_off hV (h0 n) ((continuousOn_const (c := c n)).mul hL)).exp.ennreal_ofReal
      simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul₀ hm'
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    simpa only [he, Real.exp_zero, one_mul] using hconv
  · intro K hK hKU ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hL.mono hKU)
    have he : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
    filter_upwards [(tendsto_order.1 hc.abs).2 _ (by simpa using he)] with n hn z hz
    have hzM : |L z| ≤ |M| + 1 := by
      have := hM z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    simpa only [sub_zero, abs_mul] using
      (mul_le_mul_of_nonneg_left hzM (abs_nonneg (c n))).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < |M| + 1)).1 hn)

/-- **The deterministic passage to the limit.** The chart may be any one; it is
fixed while the parameter moves. -/
theorem Inj.limit (h : Inj V U F G) {m n : ℕ → Measure X} {μ ν : Measure X}
    (hm : ∀ k K, IsCompact K → K ⊆ U → m k K < ⊤) (Hm : Vg U m μ) (Hn : Vg V n ν)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {L : X → ℝ} (hL : ContinuousOn L V)
    (hcov : ∀ k, n k = (pull V F G (m k)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (c k * L z)))) : ν = pull V F G μ := by
  have h1 := vague_weight h.openV (fun k => pull_off h.openV (m k))
    (fun k K hK hKV => h.pull_finite (hm k) hK hKV) (h.vg Hm) hc hL
  simp only [← hcov] at h1
  exact Hn.unique h.openV h1

/-- Local convergence in probability of random measures gives almost sure
vague convergence along a subsequence of a given sequence of parameters. The
field `H` need only be almost everywhere measurable. -/
theorem exists_vague_subseq {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
    [IsFiniteMeasure P] {H : Ω → A} (hH : AEMeasurable H P) (hU : IsOpen U)
    {M : ℝ → A → Measure X} {N : A → Measure X} {l : Filter ℝ}
    (hN : ∀ᵐ h ∂P.map H, S04.LocalFiniteOn U (N h))
    (hM : S04.LocalMeasureProbability (P.map H) U l M N) {a : ℕ → ℝ} (ha : Tendsto a atTop l)
    (hf : ∀ n h K, IsCompact K → K ⊆ U → M (a n) h K < ⊤) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Vg U (fun n => M (a (ns n)) (H ω)) (N (H ω)) := by
  obtain ⟨T, hTc, hTt, hT⟩ := exists_family hU
  have : Countable T := hTc.to_subtype
  have hin : ∀ f : T, TendstoInMeasure P (fun n ω => ∫ x, f.1 x ∂M (a n) (H ω)) atTop
      (fun ω => ∫ x, f.1 x ∂N (H ω)) := by
    intro f
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (hM f.1 (hTt _ f.2).1 (hTt _ f.2).2.1 (hTt _ f.2).2.2 (ε / 2) (by positivity)).comp ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply hH _)
    have hω' : ε ≤ |∫ x, f.1 x ∂M (a n) (H ω) - ∫ x, f.1 x ∂N (H ω)| := hω
    show ε / 2 < |∫ x, f.1 x ∂M (a n) (H ω) - ∫ x, f.1 x ∂N (H ω)|
    linarith
  obtain ⟨ns, hns, hae⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all
    (μ := P) (ι := T) (E := fun _ => ℝ) hin
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, ae_of_ae_map hH hN] with ω h1 h2
  exact hT _ _ (fun K hK hKU => Eventually.of_forall fun n => hf (ns n) (H ω) K hK hKU)
    h2.1 h2.2 fun f hf => h1 ⟨f, hf⟩

end CriticalFK.P87
