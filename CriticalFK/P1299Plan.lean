import CriticalFK.P1299Defs
import CriticalFK.P563Plan
import CriticalFK.P562Records
import CriticalFK.P1299Keyed
import CriticalFK.P1299Gauss
import CriticalFK.P1297Outline
import CriticalFK.P1115
import CriticalFK.P505
import CriticalFK.P564Joint
import CriticalFK.P1118Repair
import CriticalFK.P1300Repair
import CriticalFK.P1302Repair

/-! Plan for `P563.Gap3`. The discrepancies of the nuisance chunks are identified by a shift; the
assembly below is complete. Three known faults of the present definitions do not make `P563.Gap3` false, but they break the comparison of raw keys
with the reference; so Gap1 to Gap3 speak about sound codes only, and Gap6 about the others. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1299
open I01

/-- The code has none of the three known faults: a terminal belongs to one block, one
neutral mark cuts one axis, a designated bridge owns its edges, and the interface of
a fresh retained disk does not show its source. As soon as the three repairs stand in
the definitions, EVERY separable code is sound, by unfolding. -/
def Sound (c : FiniteChartCode) : Prop :=
  P1118.SeparableNew c ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    P1302.MarksSeparate (mosaicRequests c.key.requests) m ∧
    (finiteMosaicPieces x P c.key.requests m).Pairwise
      (fun p q => Disjoint (P1300.ownedDarts p) (P1300.ownedDarts q)) ∧
    ∀ p ∈ finiteMosaicPieces x P c.key.requests m, P1300.inputs p = p.inputs

/-- LIKELIHOOD ON TUBES. On keys with bounded nuisance discrepancies Z and
macroscopic nuisance chunks, the clipped quotient of the actual and the reference mass of a raw key is
close in L¹(reference) to G(S) times `gaussRatio`, the quotient of the densities of N(0,2s) and N(0,1).
Idea: a chunk with n outer points and inner sum m has the weight of a sum of n geometric variables,
variance 2n (S08.L5_10, S08.E5_1); the reference has exp(-e²/(2P)). All other factors converge to
functions of S: ratios of partition functions S03.L3_2, S03.E3_3, endpoint masses S12.L7_8, fibre
masses S13.U7_4_gaussian (the fibre moves by a translation: P1299Lattice.column_absorbed). G may be
chosen after ε: replace the limit function by a bounded continuous one in L¹ of the limit of S. The
exact finite mass of a raw key comes from the peeling product (P562.Gap3/Gap4, P1300, P1302 `Numer`).
A chart whose law is singular to the reference would have G = 0. Compare P1300.KeyLikelihood. -/
def Gap1 : Prop :=
  OnBlockCharts fun p _ _ c => Sound c → ∀ bound, ∀ K > 0, ∀ M > 0, ∀ ε > 0,
    ∃ G : ChartScales →ᵇ ℝ, (∀ s, 0 ≤ G s) ∧ ∀ᶠ j in atTop,
      ∫ k in keyTube c (p.scale j) K,
        |(min (keyLikelihood p c bound j k) (ENNReal.ofReal M)).toReal -
          min (G (keyPair c (p.scale j) k).1 * gaussRatio (chunkScale c (keyPair c (p.scale j) k).1)
            (keyPair c (p.scale j) k).2) M| ∂completedReferenceLaw c (p.scale j) ≤ ε

/-- EXHAUSTION. Up to ε of the actual mass the likelihood of the raw key is at most M,
and every nuisance chunk has positive size. The second part is exact: a chunk of an admissible mosaic
has outerStart < outerStop (MosaicPiece.Valid) and S is read from the key (P562.KeyScalesExact_of,
definition of `requestCoordinates`: every chunk has its coordinate `.outer`). The first part is the
uniform integrability of the density: geometric-run tails S08.L5_10, S08.P5_11, localization S12.L7_12,
endpoint bounds S12.L7_8. -/
def Gap2 : Prop :=
  OnBlockCharts fun p _ _ c => Sound c → ∀ bound, ∀ ε > 0, ∃ M > 0, ∀ᶠ j in atTop,
    finiteChartMeasure p c bound j {z |
      ENNReal.ofReal M < keyLikelihood p c bound j (finiteKey p c j z) ∨
      ∃ i, chunkScale c (keyPair c (p.scale j) (finiteKey p c j z)).1 i ≤ 0} ≤ ENNReal.ofReal ε

/-- FRESH TAPES. Given the raw key, bounded functions of the private tapes of the
retained disks have a conditional mean which depends, up to a vanishing error, on the block atoms only.
Idea: the exact surgery keeps the key and resamples the retained disks; their tapes are then read through
an injective map of the fresh seeds, P1118 `Gap5_of_once`, P562TapeRepair, P1302Fresh, P1302Tape. Take
Ĥ(a) = ∫ H(a,u) d(blockSeedsLaw product). It follows at once from `P1300.FreshKeys` for sound codes; a
weaker dependence is asked here on purpose. -/
def Gap3 : Prop :=
  OnBlockCharts fun p _ _ c => Sound c → ∀ bound,
    ∀ H : ℕ → BlockAtoms c × (Fin c.blocks → BlockSeeds) → ℝ, (∀ j, Measurable (H j)) →
      (∀ j z, 0 ≤ H j z ∧ H j z ≤ 1) →
      ∃ H' : ℕ → BlockAtoms c → ℝ, (∀ j a, 0 ≤ H' j a ∧ H' j a ≤ 1) ∧
        ∀ (C : ℝ) (G : ℕ → RawChartKey c → ℝ), (∀ j k, |G j k| ≤ C) → Tendsto (fun j =>
          ∫ z, G j (finiteKey p c j z) * H j ((finiteKey p c j z).1, fun b =>
              actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2) ∂finiteChartMeasure p c bound j -
          ∫ z, G j (finiteKey p c j z) * H' j (finiteKey p c j z).1 ∂finiteChartMeasure p c bound j)
          atTop (𝓝 0)

/-- SHIFT OF THE REFERENCE. No random map and no extraction occurs. Given the block
atoms a, the explicit law `nuisanceLaw c P a` changes by exp(-(2Zh+h²)/2) when the nuisance discrepancies
move by n = ⌊h√P⌋. Idea: put Y ↦ Y + Σ n_i t_i with the vectors t_i of `column_absorbed`; this maps the
completion fibre of a to itself, changes S by O(1/√P), the fibre weights by 1+O(1/√P) on bounded keys,
and the endpoint factors by S12.L7_8_endpoints; the words with moved endpoints have close paths by
S12.L7_8_bridges. The normalizer of `nuisanceLaw` does not depend on the shift. Tails: P1297Endpoints
(`nuisanceMass_lengths_sum`), S13.U7_4_gaussian. The weights H read a only and are arbitrary. -/
def Gap4 : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∀ H : ℕ → BlockAtoms c → ℝ, (∀ j a, 0 ≤ H j a ∧ H j a ≤ 1) →
      ∀ (h : Nuis c → ℝ) (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ),
        (∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0) → Tendsto (fun j =>
          ∫ k, H j k.1 * q (keyPair c (P j) k) ∂completedReferenceLaw c (P j) -
          ∫ k, H j k.1 * (q ((keyPair c (P j) k).1, (keyPair c (P j) k).2 + h) *
            stdRatio h (keyPair c (P j) k).2) ∂completedReferenceLaw c (P j)) atTop (𝓝 0)

/-- TUBES OF THE REFERENCE. No random map and no extraction occurs. Under the explicit
completed reference the discrepancies Z of the nuisance chunks are bounded, and the sizes of the nuisance
chunks are of order P, up to small mass. Idea: Z is a discrete Gaussian of variance 1 with bounded
weights; Y is a discrete Gaussian of scale P on a coset of a lattice, S13.U7_4_gaussian, times bounded
endpoint factors. The coordinate `.outer i` is a nonzero functional: on the kernel of the block rows it
has a density, otherwise it is a nonzero combination of the block values, which have one
(D7_14_actual, S13.D7_14_fiber). The reference allows negative sizes, hence the absolute values. -/
def Gap5 : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∀ ε > 0, ∃ K > 0, ∀ᶠ j in atTop, completedReferenceLaw c (P j) {k | ∃ i,
      K < |(keyPair c (P j) k).2 i| ∨ |chunkScale c (keyPair c (P j) k).1 i| < K⁻¹ ∨
        K < |chunkScale c (keyPair c (P j) k).1 i|} ≤ ENNReal.ofReal ε

/-- CODES WITH A KNOWN FAULT. With the present definitions it is believed true as well (the faults tie durations,
ring ratios, bridge sizes or sources, never a nuisance discrepancy), but it would need its own proof. -/
def Gap6 : Prop :=
  OnBlockCharts fun p F L c => ¬ Sound c → ∀ bound, ∃ A : Measure (ChartRecord c),
    S03.WeakLimit (actualRecordLaw p F c bound) A ∧
    A.map (fun e => (e.1.1, e.2)) = (limitChartMeasure p c bound).map
      (fun z => ((L.cut c z).1, fun b => L.actual c b z))

/-- All payloads with their parameters from the block atoms and the tapes. -/
def pays (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (z : BlockAtoms c × (Fin c.blocks → BlockSeeds)) : Fin c.blocks → BlockParameter × BlockPayload :=
  fun b => (blockParameter (z.1 b) P, blockPayload (z.1 b) (z.2 b) P (r b))

/-- The discrepancies of the nuisance chunks as a sequence. -/
def ext (c : FiniteChartCode) (z : Nuis c → ℝ) : ℕ → ℝ := fun n =>
  if h : ∃ i : Nuis c, i.1.val = n then z h.choose else 0

theorem ext_continuous (c : FiniteChartCode) : Continuous (ext c) := by
  refine continuous_pi fun n => ?_
  unfold ext
  by_cases h : ∃ i : Nuis c, i.1.val = n
  · simp only [h, ↓reduceDIte]; exact continuous_apply _
  · simp only [h, ↓reduceDIte]; exact continuous_const

theorem ext_key (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    keyNuisance c P (rawChartKey c x P m) = ext c (keyPair c P (rawChartKey c x P m)).2 := by
  funext n
  unfold ext
  by_cases h : ∃ i : Nuis c, i.1.val = n
  · simp only [h, ↓reduceDIte, keyPair]
    rw [h.choose_spec]
  · simp only [h, ↓reduceDIte, keyNuisance]
    split
    · rename_i hn
      have hr : c.chunkRetained ⟨n, hn⟩ := by
        by_contra hr
        exact h ⟨⟨⟨n, hn⟩, hr⟩, rfl⟩
      simp [rawChartKey, hr]
    · rfl

theorem pairs_measurable (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable fun z : BlockAtoms c × (Fin c.blocks → BlockSeeds) => (z.1 b, z.2 b) := by
  have h₁ : Measurable fun z : BlockAtoms c × (Fin c.blocks → BlockSeeds) => z.1 b :=
    (measurable_of_countable fun k : BlockAtoms c => k b).comp measurable_fst
  have h₂ : Measurable fun z : BlockAtoms c × (Fin c.blocks → BlockSeeds) => z.2 b :=
    (measurable_pi_apply b).comp measurable_snd
  exact h₁.prodMk h₂

theorem pays_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    Measurable (pays c P r) := by
  refine measurable_pi_iff.2 fun b => ?_
  have h2 := hB.1 c b P (r b) (hr b)
  have h3 := P564.comp_at h2 (fun z : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
    (z.1 b, z.2 b)) (pairs_measurable c b)
  exact h3

/-- Bounded densities transport small sets, up to the mass of large densities. -/
theorem small_of_reference {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (α R : Measure A) [IsFiniteMeasure R] (M : ℝ) (T : Set A) :
    α (T ∩ {a | α {a} / R {a} ≤ ENNReal.ofReal M}) ≤ ENNReal.ofReal M * R T := by
  have hT : MeasurableSet T := (to_countable _).measurableSet
  rw [← Measure.restrict_apply hT]
  refine (le_cap_density α R M T).trans ?_
  rw [withDensity_apply _ hT, ← setLIntegral_const]
  exact lintegral_mono fun a => min_le_right _ _

/-- The assembly: `P563.Gap3` from the six pieces and two named Borel statements. -/
theorem Gap3_plan (hB : I01.BlockReadoutBorel) (hcb : I01.ChartCutBorel) (h1 : Gap1) (h2 : Gap2)
    (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) : P563.Gap3 := by
  intro Ω _ p F L hex c hc bound
  by_cases hS : Sound c
  swap
  · exact h6 Ω p F L hex c hc hS bound
  obtain ⟨hactual, hcut, hlim⟩ := hex.2.2.2
  obtain ⟨-, hfinL, hfin, hweak, -⟩ := hlim c bound
  have hscale : ∀ j, 0 < p.scale j := fun j => (hex.1.1.2.1 j).1
  have hinf : Tendsto p.scale atTop atTop := hex.1.1.1
  have hG := fun j => P1115.Gap1_of Ω p hex.1 c bound j
  let A : ℕ → Measure (Ω × MosaicMarks) := finiteChartMeasure p c bound
  have hkey : ∀ j, Measurable (finiteKey p c j) := fun j => (hG j).1
  let tapes : ℕ → Ω × MosaicMarks → Fin c.blocks → BlockSeeds := fun j z b =>
    actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2
  have htape : ∀ j, Measurable (tapes j) := fun j => P564.blockTapes_measurable (hex.1.1.2.1 j).2.1 c
  have hreal : ∀ j, ∀ᵐ z ∂A j, c.Realized (p.finite j z.1) (p.scale j) z.2 := fun j =>
    (ae_restrict_mem₀ (hG j).2.1).mono fun z hz => hz.2
  have hR : ∀ j, IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) := fun j =>
    P1297.completedReference_probability c _
  let pay : ℕ → Ω × MosaicMarks → Fin c.blocks → BlockParameter × BlockPayload := fun j z =>
    pays c (p.scale j) (F j c) ((finiteKey p c j z).1, tapes j z)
  have hpays : ∀ j, Measurable (pays c (p.scale j) (F j c)) := fun j =>
    pays_measurable hB c _ _ fun b => hex.2.1.1 j c b
  have hpay : ∀ j, Measurable (pay j) := fun j =>
    (hpays j).comp ((measurable_fst.comp (hkey j)).prodMk (htape j))
  have hrec : ∀ j, Measurable fun z => recordOf c (p.scale j) (F j c)
      (finiteKey p c j z, tapes j z) := fun j =>
    (P562.recordOf_measurable hB c _ _ fun b => hex.2.1.1 j c b).comp ((hkey j).prodMk (htape j))
  let ν : Measure (ChartScales × (Fin c.blocks → BlockParameter × BlockPayload)) :=
    (limitChartMeasure p c bound).map fun z => ((L.cut c z).1, fun b => L.actual c b z)
  have hνm : Measurable fun z => ((L.cut c z).1, fun b => L.actual c b z) :=
    (measurable_fst.comp (hcut c)).prodMk (measurable_pi_iff.2 fun b => hactual c b)
  have hν : IsFiniteMeasure ν := inferInstance
  -- the retained joint limit, with the scales read from the key
  have hjoint : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
    P564.finiteJoint_measurable (hex.1.1.2.1 j).2.1 (hscale j) P505.FiniteFanRealization_of hB hcb
      hex.2.1.1
  have hlimit : ∀ g : (ChartScales × (Fin c.blocks → BlockParameter × BlockPayload)) →ᵇ ℝ,
      Tendsto (fun j => ∫ z, g ((keyPair c (p.scale j) (finiteKey p c j z)).1, pay j z) ∂A j) atTop
        (𝓝 (∫ x, g x ∂ν)) := by
    intro g
    let π : C(BlockJoint c, ChartScales × (Fin c.blocks → BlockParameter × BlockPayload)) :=
      ⟨fun e => (e.2.2.1, e.2.1), (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd)⟩
    have hπ : Measurable π := (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)
    have a := hweak.2.2 (g.compContinuous π)
    have hgm : Measurable fun e => g.compContinuous π e := g.continuous.measurable.comp hπ
    have hLm : Measurable fun z => ((p.limit z.1).tree, (fun b => L.actual c b z), L.cut c z) :=
      (((hex.1.1.2.2.1.2.1 : Measurable fun ω => (p.limit ω).tree)).comp measurable_fst).prodMk
        ((measurable_pi_iff.2 fun b => hactual c b).prodMk (hcut c))
    have e1 : ∫ x, g x ∂ν = ∫ e, g.compContinuous π e ∂limitChartJoint p L c bound := by
      rw [limitChartJoint, integral_map hLm.aemeasurable hgm.aestronglyMeasurable,
        integral_map hνm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
      rfl
    rw [e1]
    refine a.congr fun j => ?_
    change ∫ e, g.compContinuous π e ∂(A j).map (finiteJointAt p F c j) = _
    rw [integral_map (hjoint j).aemeasurable hgm.aestronglyMeasurable]
    refine integral_congr_ae ((hreal j).mono fun z hz => ?_)
    have e := P562.KeyScalesExact_of c _ _ _ hc hz
    change g (finiteScales c (p.finite j z.1) (p.scale j) z.2, pay j z) = _
    rw [← e]
    rfl
  -- total masses
  obtain ⟨B, hBd⟩ : ∃ B, ∀ j, (A j).real univ ≤ B := by
    have a := hlimit (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at a
    obtain ⟨B, hB⟩ := a.bddAbove_range
    exact ⟨B, fun j => hB ⟨j, rfl⟩⟩
  have hlk : ∀ j k, keyLikelihood p c bound j k =
      (A j).map (finiteKey p c j) {k} / completedReferenceLaw c (p.scale j) {k} := fun j k => by
    rw [Measure.map_apply (hkey j) (measurableSet_singleton k)]; rfl
  have hmr : ∀ j (T : Set (RawChartKey c)), (A j).map (finiteKey p c j) T =
      A j (finiteKey p c j ⁻¹' T) := fun j T =>
    Measure.map_apply (hkey j) (to_countable _).measurableSet
  refine ⟨added (chunkScale c) (ext c) ν, ?_, added_fst (chunkScale_continuous c)
    (ext_continuous c) ν⟩
  have hAf : ∀ j, IsFiniteMeasure (actualRecordLaw p F c bound j) := fun j => by
    unfold actualRecordLaw; infer_instance
  refine added_limit (chunkScale_continuous c) (ext_continuous c) fun φ ψ hφ hψ => ?_
  let f : ChartScales × (Nuis c → ℝ) → ℝ := fun q => φ (q.1, ext c q.2)
  have hf : Continuous f :=
    hφ.1.comp (continuous_fst.prodMk ((ext_continuous c).comp continuous_snd))
  let g : ChartScales → ℝ := fun x => mean (chunkScale c x) fun y => f (x, y)
  have hf1 : ∀ q, |f q| ≤ 1 := fun q => by rw [abs_of_nonneg (hφ.2 _).1]; exact (hφ.2 _).2
  have hg : Continuous g := mean_continuous (chunkScale_continuous c) hf hf1
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => mean_abs_le _ fun z => hf1 _
  obtain ⟨H', hH', hfresh⟩ := h3 Ω p F L hex c hc hS bound
    (fun j z => ψ (pays c (p.scale j) (F j c) z)) (fun j => hψ.1.measurable.comp (hpays j))
    fun j z => hψ.2 _
  have key := keyed_fibres (μ := A) (key := finiteKey p c)
    (R := fun j => completedReferenceLaw c (p.scale j)) (pair := fun j => keyPair c (p.scale j))
    (v := fun j z => ψ (pay j z)) (w := fun j k => H' j k.1) (chunkScale_continuous c) hkey hBd
    (fun j => hψ.1.measurable.comp (hpay j)) (fun j z => (hψ.2 _).1) (fun j z => (hψ.2 _).2)
    (fun j k => (hH' j _).1) (fun j k => (hH' j _).2) hfresh ?_ ?_
    (h4 c hc p.scale hscale hinf H' hH') ?_ hf (fun q => (hφ.2 _).1) (fun q => (hφ.2 _).2)
  rotate_left
  · intro K hK M hM ε hε
    obtain ⟨G, hG0, hG⟩ := h1 Ω p F L hex c hc hS bound K hK M hM ε hε
    refine ⟨G, hG0, hG.mono fun j hj => ?_⟩
    simp only [hlk] at hj
    exact hj
  · intro ε hε
    obtain ⟨M, hM, h⟩ := h2 Ω p F L hex c hc hS bound ε hε
    refine ⟨M, hM, h.mono fun j hj => ENNReal.toReal_le_of_le_ofReal hε.le ?_⟩
    rw [hmr]
    refine (measure_mono fun z hz => ?_).trans hj
    refine Or.inl ?_
    rw [hlk]
    exact hz
  · intro ε hε
    obtain ⟨M, hM, h⟩ := h2 Ω p F L hex c hc hS bound (ε / 2) (by positivity)
    obtain ⟨K, hK, h'⟩ := h5 c hc p.scale hscale hinf (ε / (2 * M)) (by positivity)
    refine ⟨K, hK, (h.and h').mono fun j ⟨hj, hj'⟩ => ENNReal.toReal_le_of_le_ofReal hε.le ?_⟩
    let T : Set (RawChartKey c) := {k | ∃ i,
      K < |(keyPair c (p.scale j) k).2 i| ∨ |chunkScale c (keyPair c (p.scale j) k).1 i| < K⁻¹ ∨
        K < |chunkScale c (keyPair c (p.scale j) k).1 i|}
    let V : Set (RawChartKey c) := {k | ENNReal.ofReal M < keyLikelihood p c bound j k ∨
      ∃ i, chunkScale c (keyPair c (p.scale j) k).1 i ≤ 0}
    have hsub : {k | keyPair c (p.scale j) k ∉ tube (chunkScale c) K} ⊆ V ∪ (T ∩
        {k | (A j).map (finiteKey p c j) {k} / completedReferenceLaw c (p.scale j) {k} ≤
          ENNReal.ofReal M}) := by
      intro k hk
      by_cases hV : k ∈ V
      · exact Or.inl hV
      · simp only [V, mem_ofPred_eq, not_or, not_lt, not_exists, not_le] at hV
        refine Or.inr ⟨?_, by rw [mem_ofPred_eq, ← hlk]; exact hV.1⟩
        simp only [tube, mem_ofPred_eq, not_forall] at hk
        obtain ⟨i, hi⟩ := hk
        refine ⟨i, ?_⟩
        rw [abs_of_pos (hV.2 i)]
        by_contra hn
        simp only [not_or, not_lt] at hn
        exact hi ⟨hn.2.1, hn.2.2, hn.1⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have a1 : (A j).map (finiteKey p c j) V ≤ ENNReal.ofReal (ε / 2) := by rw [hmr]; exact hj
    have a2 := (small_of_reference ((A j).map (finiteKey p c j))
      (completedReferenceLaw c (p.scale j)) M T).trans (mul_le_mul' le_rfl hj')
    rw [← ENNReal.ofReal_mul hM.le] at a2
    refine (add_le_add a1 a2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring
  -- conclusion
  let Gb : (ChartScales × (Fin c.blocks → BlockParameter × BlockPayload)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ψ x.2 * g x.1)
      ((hψ.1.comp continuous_snd).mul (hg.comp continuous_fst)) 1 fun x => by
        rw [norm_mul]
        exact mul_le_one₀ (by rw [Real.norm_of_nonneg (hψ.2 _).1]; exact (hψ.2 _).2)
          (norm_nonneg _) (hg1 _)
  have hsum := key.add (hlimit Gb)
  rw [zero_add] at hsum
  refine hsum.congr fun j => ?_
  have hpm : Measurable fun z => keyPair c (p.scale j) (finiteKey p c j z) :=
    (measurable_of_countable (keyPair c (p.scale j))).comp (hkey j)
  have hvm : Measurable fun z => ψ (pay j z) := hψ.1.measurable.comp (hpay j)
  have hv1 : ∀ z, ‖ψ (pay j z)‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg (hψ.2 _).1]; exact (hψ.2 _).2
  have hgm : Measurable fun z => g (keyPair c (p.scale j) (finiteKey p c j z)).1 :=
    hg.measurable.comp (measurable_fst.comp hpm)
  have hfm : Measurable fun z => f (keyPair c (p.scale j) (finiteKey p c j z)) :=
    hf.measurable.comp hpm
  have i1 : Integrable (fun z => ψ (pay j z) * f (keyPair c (p.scale j) (finiteKey p c j z)))
      (A j) := Integrable.of_bound (hvm.mul hfm).aestronglyMeasurable 1 (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_one₀ (hv1 z) (norm_nonneg _) (hf1 _))
  have i2 : Integrable (fun z => ψ (pay j z) * g (keyPair c (p.scale j) (finiteKey p c j z)).1)
      (A j) := Integrable.of_bound (hvm.mul hgm).aestronglyMeasurable 1 (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_one₀ (hv1 z) (norm_nonneg _) (hg1 _))
  have e2 : ∫ z, ψ (pay j z) * (f (keyPair c (p.scale j) (finiteKey p c j z)) -
      g (keyPair c (p.scale j) (finiteKey p c j z)).1) ∂A j =
      ∫ z, ψ (pay j z) * f (keyPair c (p.scale j) (finiteKey p c j z)) ∂A j -
      ∫ z, ψ (pay j z) * g (keyPair c (p.scale j) (finiteKey p c j z)).1 ∂A j := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (.of_forall fun z => mul_sub _ _ _)
  change ∫ z, ψ (pay j z) * (f (keyPair c (p.scale j) (finiteKey p c j z)) -
      g (keyPair c (p.scale j) (finiteKey p c j z)).1) ∂A j +
      ∫ z, ψ (pay j z) * g (keyPair c (p.scale j) (finiteKey p c j z)).1 ∂A j = _
  rw [e2, sub_add_cancel]
  have hφm : Measurable fun e : ChartRecord c => φ e.1 * ψ e.2 :=
    (hφ.1.measurable.comp measurable_fst).mul (hψ.1.measurable.comp measurable_snd)
  unfold actualRecordLaw
  rw [integral_map (hrec j).aemeasurable hφm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ψ (pay j z) * φ (_, ext c _) = φ (keyScales c (p.scale j) (finiteKey p c j z),
    keyNuisance c (p.scale j) (finiteKey p c j z)) * ψ (pay j z)
  rw [show keyNuisance c (p.scale j) (finiteKey p c j z) = _ from ext_key c _ _ _, mul_comm]
  rfl

#print axioms Gap3_plan
end CriticalFK.P1299
