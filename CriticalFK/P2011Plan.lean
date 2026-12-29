import CriticalFK.P2011Chart
import CriticalFK.P2011Quiet
import CriticalFK.P660FanGood
import CriticalFK.P1854Final

/-! P2011, plan: `P1491.GapLevel` from four pieces. Proved here: the charts of an extraction converge in its own placements (`chart_settles`), the choice of ONE
sample which lies in infinitely many events, and the assembly. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal ProbabilityTheory
namespace CriticalFK.P2011
open I01 P579 P1491 S48

/-- One sample of the coupling along a sequence of scales `P`, seen with the time units `ρ`, and samples `w` whose main exploration is run by the root caller of
the colour `red`. -/
structure Scene {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) where
  P : ℕ → ℝ
  ρ : ℕ → ℝ
  a : ℝ
  pos : ∀ j, 0 < P j
  a_pos : 0 < a
  scale : Tendsto P atTop atTop
  clock : Tendsto ρ atTop atTop
  ratio : Tendsto (fun j => unitPerimeter (ρ j) / P j) atTop (𝓝 a)
  x : ℕ → PalmSample
  E : Bool → ST1.Sphere ≃ₜ ST1.Sphere
  H : ∀ j, Place (x j)
  run : Run Φ P x q E H
  m : ST1.Sphere ≃ₜ ST1.Sphere
  settles : Settles x H m
  κ : ℕ → ℝ
  small : Tendsto κ atTop (𝓝 0)
  red : Bool
  w : ℕ → PalmSample × TargetedSample
  seen : ∀ j, Seen (κ j) red (x j) (w j)
  J : ∀ j, JoinedDisk (w j).2.main.1 (w j).2.main.2
  h : ∀ j, ST1.FlagSphere (ST1.representative (J j).sample.1).1.val → ST1.Sphere
  joined : ∀ j, Coloured.joinedAt red (w j).2.main.2 = some (J j)
  chart : ∀ j, ChartFor red (w j).1 (w j).2 (J j) (h j)

namespace Scene
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)} (S : Scene Φ q)

/-- The drawn main explorations and their targets. -/
def G (j : ℕ) := drawnMain S.red (S.w j).2 (S.J j)
def target (j : ℕ) : ℕ := (S.w j).2.target

def EarlyAt (σ : ℕ → ℕ → ℕ) : Prop :=
  Early S.ρ S.G S.target S.h (q.1 / S.a) (stepOf Φ q S.red) (viewOf S.E S.m S.red) σ
def RestAt (σ : ℕ → ℕ → ℕ) : Prop := Rest S.G S.target S.h (stepOf Φ q S.red) (viewOf S.E S.m S.red) σ
end Scene

/-- THE COUPLED FANS ARE ONE EXTRACTION. For a given fan `Φ` with the estimates `Both` and an embedding kernel `K` whose input law has the exploration (K13, K15; `GapLevel_plan` takes both
from `H18.RealizedExists`) there is an extraction `ξ` whose finite pairs are near to `Φ` in the frames `H` (`Run`),
and whose placement is `H` up to one homeomorphism `g` of the sphere for each sample and an error which tends to zero.
Proof. Repeat the construction of `P1637` for THIS coupling. (1) `P660.placed` with `X = Both Φ` and `B = P1311.SlicedUpTo` gives `x`, `q`, `β`, `E`, `H`, `Run`; `PairSpatialEstimates` as in
`P660.PairPlacement_plan` (from the first half of `Both` get `FineAt AllFine` by `P1172Fine.allFine_of`). Compose with `(E false)⁻¹` to be `Upright`. (2) The proof of `P1637.bare_of` with this `Raw` in place of the
one from `PlacedAll` (`P1699` embedding kernel, `P1637.weld_homeo`, `placed_shift`: placement `g ∘ H`). (3) `P1703` changes only the placements, `P1704Main` only the marks of the finite maps (`fresh`); `Run` reads no marks (`P1704.finiteCaller_eq`).
New: the old and the new placement of `P1703` are uniformly close, since both put the flags and finite cells near to the same limit cells and all pieces outside of finitely many cells are small
(`DartFine`). (4) The input law is the shared one: `P1637.supply_of_all` for the same construction along the sizes 1, 2, 3, .. (as in `P1637Final`). -/
def Gap1 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → P660.DiskCoupled Φ (Both Φ) → ∀ K : ProbabilityTheory.Kernel (P1637.Core Z) EmbeddedPart, P1637.IsEmbedding Φ K →
    P1816.MixedShown ((P1637.coreLaw Φ ⊗ₘ K).map Prod.snd) → K13.HasExploration (K13.builtLaw Φ K) → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (ξ : RawSurfaceData Y) (q : Y → ℝ × (Bool → Z)) (E : Y → Bool → ST1.Sphere ≃ₜ ST1.Sphere)
      (H : ∀ (y : Y) (j : ℕ), Place (ξ.primary.finite j y)),
      IsRawChartExtraction ξ ∧ IsSharedInput (inputLaw ξ) ∧ ξ.primary.scale = P ∘ s ∧ Measurable q ∧ ξ.primary.law.map q = pairFanLaw Φ ∧
      ∀ᵐ y ∂ξ.primary.law, Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y) (E y) (H y) ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H y j p)) < ε

/-- WHOLE DISK, PATH AND DETACHED DISKS (deterministic for almost every pair of fans). Clauses `size` to `kid` of `P1491.Traced` for the root caller of one side.
Proof. (1) `Seen` identifies the darts of `y.main` with those of the root caller of `x j`, and the words; by uniqueness of the splittings (`P489.join_unique`, `P489.attach_unique`, `P489.run_unique`, `P1492Sample.targeted_runs`) every
state and child of `drawnMain` is a state or child of `callerTrace`; `ChartFor` and `Seen.close` turn `h` into `zPlace (x j)` up to `κ j`, and `Settles` into `m ∘ H j`. (2) `Beside` in `P660.Term` compares `H j` with
`E red ∘ F.place`. (3) `CallersNear` (root and depth one) gives `path`, `steps`, the rim (`BoundaryNear`, labels turned by the source) and the cells of the children; `size` and `time` from `P660.Traced` and `ratio`; `σ j n` = the step matched with the jump `j`
(`P1178`, `P487`, `P660.rankSet_ae`). (4) `disc`, `kid`: `P490.LevelLifts_of`, `P660.cell_near`, `P1491Thick` for `linked`, `S48.StepGeometry` for the limit side. -/
def Gap2 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ S : Scene Φ q, ∃ σ, S.EarlyAt σ

/-- SMALL PIECES, RING TRIANGLES, LABELS, END (deterministic for almost every pair of fans). The other clauses of `P1491.Traced`, for the `σ` of the first group.
Proof. Same identification of states and children as in `Gap2`. `others`: by `path` and `jump` every step outside of `σ j n`, `j ∈ S`, has a small child; its cell is small by the clause `rest` of `P1172.Family`
in `DartFine` (short runs without large jump) and by `ring`, the slot number 0 by the tip clause. `exposed`: clause `ring` (`P1172.NodeMod`). `late`: `EndFine` and
`P1491.LabelFine` at the end, the limit point is the target (`F04.ApproachesCorner`). `labels`: `LabelFine` along the subsequence; `(t, post, height)` lies in a compact set, the two side lengths and the height
converge by `S09.Proposes`, and the label map is continuous there (`P183.D5_B_of`). In all clauses pass from `F.place` to `H j` by `Beside` and to `h` by `Settles`, `Seen.close`, `ChartFor`. -/
def Gap3 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ (S : Scene Φ q) (σ : ℕ → ℕ → ℕ), S.EarlyAt σ → S.RestAt σ

/-- FROM THE ORDINARY PAIR TO THE ROOT CALLER OF THE MIXED PAIR (finite, probability). Events of positive probability for `pairedLaw` are seen with positive probability by the root caller of `pairLaw`; the set `B` is arbitrary.
Proof. (1) `H19.paired_apply`, and `ordinaryWeight ≤ palmWeight`; the normalisation of `ordinaryLaw` is bounded below by `P1490.weight_floor`, `P1490.weight_total`. (2) `palmWeight` depends on the flag only through the loop, so move
the flag along the loop: for a flag `t'` whose run of the ring word has at most `K` steps (the other flags have small mass, the ring word is uniform) the source slot of the root caller is the root of
`zDisk red` at `t'` with conditional probability at least `1/K` times that of `t'`, up to the factor `(k+l)/l`. (3) Given the source, the first admissible entry of the list is uniform on the other slots, and the directions of the
loops met are independent fair signs, as `target` and `coins` in `exploreMain`; the words agree: `S48.CallerExplores` (`P656`), `P1492Sample.targeted_runs`, `P489.run_unique`, stops as in `P655`. (4) `B` arbitrary: `S` = the samples which see an element of `B` with marks
closer than `κ`. For fixed map, flags, `y` this is open in the marks (`P266.uniformization_jointly_continuous`) and a Borel condition on the seeds (`I01.FiniteFanRealization`), so `S` is a countable union of Borel sets. -/
def Gap4 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → ∀ η : ℝ≥0, 0 < η → ∃ η' : ℝ≥0, 0 < η' ∧
    ∀ᶠ r : ℝ in atTop, ∀ κ > 0, ∀ B : Set (PalmSample × TargetedSample), (η : ℝ≥0∞) ≤ pairedLaw red e δ r (unitPerimeter r) B →
      ∃ S ⊆ {x | ∃ w ∈ B, Seen κ red x w}, MeasurableSet S ∧ (η' : ℝ≥0∞) ≤ pairLaw ((2:ℝ)^(S18.dyadicIndex (unitPerimeter r))) S

/-! ### The assembly -/

/-- Reverse Fatou: a good sample in infinitely many events. -/
theorem exists_often {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {A : ℕ → Set Y} (hA : ∀ n, MeasurableSet (A n)) {η : ℝ≥0∞}
    (hη : 0 < η) (h : ∀ᶠ n in atTop, η ≤ μ (A n)) {p : Y → Prop} (hp : ∀ᵐ y ∂μ, p y) : ∃ y, p y ∧ ∃ᶠ n in atTop, y ∈ A n := by
  let U : ℕ → Set Y := fun N => ⋃ n ≥ N, A n
  have h1 : Tendsto (fun N => μ (U N)) atTop (𝓝 (μ (⋂ N, U N))) := by
    refine tendsto_measure_iInter_atTop (fun N => (MeasurableSet.biUnion (to_countable _) fun n _ => hA n).nullMeasurableSet) (fun N N' hN => ?_) ⟨0, measure_ne_top _ _⟩
    exact biUnion_subset_biUnion_left fun n hn => le_trans hN hn
  have h2 : η ≤ μ (⋂ N, U N) := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [h] with N hN
    exact hN.trans (measure_mono (subset_iUnion₂_of_subset N (le_refl N) subset_rfl))
  have h3 : ∃ᵐ y ∂μ, y ∈ ⋂ N, U N := by
    rw [frequently_ae_mem_iff]; exact (hη.trans_le h2).ne'
  obtain ⟨y, hy, hpy⟩ := (h3.and_eventually hp).exists
  refine ⟨y, hpy, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hn, hy'⟩ := mem_iUnion₂.1 (mem_iInter.1 hy N)
  exact ⟨n, hn, hy'⟩

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem Run.sub {Φ : FanSpace T Z} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {E : Bool → ST1.Sphere ≃ₜ ST1.Sphere} {H : ∀ j, Place (x j)}
    (h : Run Φ P x q E H) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Run Φ (P ∘ φ) (fun j => x (φ j)) q E fun j => H (φ j) := by
  have ht := hφ.tendsto_atTop
  refine ⟨h.pos, h.weld, fun ε hε => ⟨ht.eventually (h.placed ε hε).1, fun side a => ht.eventually ((h.placed ε hε).2 side a)⟩, ?_⟩
  obtain ⟨h1, h2, v, h3, h4⟩ := h.frames
  exact ⟨h1, fun _ _ => .of_forall fun _ => trivial, v ∘ φ, fun side => (h3 side).comp ht, fun η hη => ht.eventually (h4 η hη)⟩

theorem fan_ae [StandardBorelSpace Z] {Φ : FanSpace T Z} (hΦ : IsFan Φ) {p : Z → Prop} (h : ∀ᵐ z ∂Φ.law, p z) : ∀ᵐ q ∂pairFanLaw Φ, ∀ side, p (q.2 side) := by
  have := hΦ.2.2.2.1
  unfold pairFanLaw
  exact Measure.quasiMeasurePreserving_snd.ae (p := fun zz : Bool → Z => ∀ side, p (zz side))
    (ae_all_iff.2 fun side => (measurePreserving_eval (fun _ : Bool => Φ.law) side).quasiMeasurePreserving.ae h)
end

/-- `P1491.GapLevel` from the four pieces and the realized pair (`H18.RealizedExists`), which gives the fan and its embedding. -/
theorem level_of_realized (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (hR : CriticalFK.H18.RealizedExists) (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension)
    (g1 : CriticalFK.P2011.Gap1) (g2 : CriticalFK.P2011.Gap2) (g3 : CriticalFK.P2011.Gap3) (g4 : CriticalFK.P2011.Gap4) : CriticalFK.P1491.GapLevel := by
  intro hL red d e δ he hδ ρ hρ η hη B₀ hB₀
  -- the samples whose base is that of the design
  let B : ℕ → Set (PalmSample × TargetedSample) := fun n => B₀ n ∩ {w | w.2.base = ⌊(δ.time : ℝ) * ρ n⌋₊}
  have hB : ∀ n, (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ n) (unitPerimeter (ρ n)) (B n) := fun n =>
    (hB₀ n).trans (measure_mono_ae ((paired_base red e δ (ρ n) (unitPerimeter (ρ n))).mono fun w hw h => ⟨h, hw⟩))
  obtain ⟨Ω, Z, _, _, _, _, T, Φ, K, -, hΦ, h0, hK, hX, hE⟩ := hR
  -- the scales
  let P : ℕ → ℝ := fun n => (2:ℝ)^(S18.dyadicIndex (unitPerimeter (ρ n)))
  have hP0 : ∀ n, 0 < P n := fun n => by positivity
  have hP : Tendsto P atTop atTop := P1490.tendsto_dyadic.comp hρ
  obtain ⟨a, ha, φ₀, hφ₀, ha'⟩ : ∃ a ∈ Icc (1:ℝ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((fun n => unitPerimeter (ρ n) / P n) ∘ φ) atTop (𝓝 a) := by
    refine isCompact_Icc.tendsto_subseq' (Eventually.frequently ?_)
    filter_upwards [(unit_tendsto hρ).eventually_ge_atTop 1] with n hn
    obtain ⟨h1, h2⟩ := P1490.dyadic_bounds hn
    exact ⟨(one_le_div (hP0 n)).2 h1, (div_le_iff₀ (hP0 n)).2 h2.le⟩
  -- the coupling
  obtain ⟨s, hs, Y, _, ξ, q, E, H, hξ, hsh, hsc, hqm, hql, hrun⟩ := g1 Ω Z T Φ hΦ h0 (hL Ω Z T Φ hΦ h0) K hK hX hE (P ∘ φ₀) (fun j => hP0 _) (hP.comp hφ₀.tendsto_atTop)
  obtain ⟨φ₁, hφ₁, hset⟩ := chart_settles t f h hg hc hξ hsh
  have hprob : IsProbabilityMeasure ξ.primary.law := (P703.surface_basic (κ := .free) hξ).1
  obtain ⟨-, hfin, -⟩ := hξ.1.1.1
  let ψ : ℕ → ℕ := φ₀ ∘ s ∘ φ₁
  have hψ : StrictMono ψ := hφ₀.comp (hs.comp hφ₁)
  -- the events
  obtain ⟨η', hη', hev⟩ := g4 red d e δ he hδ η hη
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ : ∀ n, 0 < κ n := fun n => by positivity
  have key : ∀ n, ∃ S : Set PalmSample, S ⊆ {x | ∃ w ∈ B (ψ n), Seen (κ n) red x w} ∧ MeasurableSet S ∧
      ((∀ κ > 0, ∀ B : Set (PalmSample × TargetedSample), (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ (ψ n)) (unitPerimeter (ρ (ψ n))) B →
        ∃ S ⊆ {x | ∃ w ∈ B, Seen κ red x w}, MeasurableSet S ∧ (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S) → (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S) := fun n => by
    by_cases hh : ∀ κ > 0, ∀ B : Set (PalmSample × TargetedSample), (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ (ψ n)) (unitPerimeter (ρ (ψ n))) B →
        ∃ S ⊆ {x | ∃ w ∈ B, Seen κ red x w}, MeasurableSet S ∧ (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S
    · obtain ⟨S, h1, h2, h3⟩ := hh (κ n) (hκ n) (B (ψ n)) (hB _)
      exact ⟨S, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, .empty, fun h => absurd h hh⟩
  choose S hS hSm hSl using key
  have hA : ∀ᶠ n in atTop, (η' : ℝ≥0∞) ≤ ξ.primary.law (ξ.primary.finite (φ₁ n) ⁻¹' S n) := by
    filter_upwards [(hρ.comp hψ.tendsto_atTop).eventually hev] with n hn
    rw [← Measure.map_apply (hfin (φ₁ n)).2.1 (hSm n), (hfin (φ₁ n)).2.2, hsc]
    exact hSl n hn
  -- one good sample
  have good : ∀ᵐ y ∂ξ.primary.law, ∀ side, StepGeometry (stepOf Φ (q y) side) := by
    refine ae_of_ae_map (p := fun q => ∀ side, StepGeometry (stepOf Φ q side)) hqm.aemeasurable ?_
    rw [hql]
    exact fan_ae hΦ (p := fun z => StepGeometry (T.step (Φ.node z []))) ((P660.fan_good hΦ).mono fun z hz => (hz []).1)
  have hq2 := ae_of_ae_map (p := fun q => ∀ S : Scene Φ q, ∃ σ, S.EarlyAt σ) hqm.aemeasurable (by rw [hql]; exact g2 Ω Z T Φ hΦ h0)
  have hq3 := ae_of_ae_map (p := fun q => ∀ (S : Scene Φ q) (σ : ℕ → ℕ → ℕ), S.EarlyAt σ → S.RestAt σ) hqm.aemeasurable (by rw [hql]; exact g3 Ω Z T Φ hΦ h0)
  have hq4 := ae_of_ae_map (p := fun q => ∀ t : ℚ, 0 < t → ∀ b, ¬ S07.IsJump (stepOf Φ q red).path (Real.toNNReal ((t : ℝ) / (q.1 / a)), b)) hqm.aemeasurable
    (by rw [hql]; exact pair_quiet hΦ red a)
  obtain ⟨y, ⟨⟨hr, g, hgH⟩, ⟨m, hm⟩, hgood, hy2, hy3, hy4⟩, hoft⟩ := exists_often (fun n => (hfin (φ₁ n)).2.1 (hSm n)) (by exact_mod_cast hη') hA
    (hrun.and (hset.and (good.and (hq2.and (hq3.and hq4)))))
  obtain ⟨φ₂, hφ₂, hmem⟩ := extraction_of_frequently_atTop hoft
  have hw : ∀ n, ∃ w ∈ B (ψ (φ₂ n)), Seen (κ (φ₂ n)) red (ξ.primary.finite (φ₁ (φ₂ n)) y) w := fun n => hS _ (hmem n)
  choose w hwB hws using hw
  refine ⟨ψ ∘ φ₂, hψ.comp hφ₂, w, hwB, fun J hh hJ hch => ?_⟩
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  -- the chart in the frames
  have hset' : Settles (fun n => ξ.primary.finite (φ₁ (φ₂ n)) y) (fun n => H y (φ₁ (φ₂ n))) (g.trans m) := by
    intro ε hε
    obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous m.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hφ₂.tendsto_atTop.eventually (hm (ε / 2) (half_pos hε)), hφ.tendsto_atTop.eventually (hgH δ' hδ')] with n h1 h2 p
    exact (dist_triangle _ (m (ξ.primary.placement y (φ₁ (φ₂ n)) p)) _).trans_lt ((add_lt_add (h1 p) (hu (h2 p))).trans_eq (add_halves ε))
  let Sc : Scene Φ (q y) :=
    { P := P ∘ ψ ∘ φ₂
      ρ := ρ ∘ ψ ∘ φ₂
      a := a
      pos := fun j => hP0 _
      a_pos := one_pos.trans_le ha.1
      scale := hP.comp (hψ.comp hφ₂).tendsto_atTop
      clock := hρ.comp (hψ.comp hφ₂).tendsto_atTop
      ratio := ha'.comp ((hs.comp hφ₁).comp hφ₂).tendsto_atTop
      x := fun n => ξ.primary.finite (φ₁ (φ₂ n)) y
      E := E y
      H := fun n => H y (φ₁ (φ₂ n))
      run := hr.sub hφ
      m := g.trans m
      settles := hset'
      κ := κ ∘ φ₂
      small := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₂.tendsto_atTop
      red := red
      w := w
      seen := hws
      J := J
      h := hh
      joined := hJ
      chart := hch }
  obtain ⟨σ, hσ⟩ := hy2 Sc
  exact ⟨_, _, _, σ, traced_of (hgood red) (div_pos hr.pos Sc.a_pos) hy4 hσ (hy3 Sc σ hσ)⟩

/-- **`P1491.GapLevel`** from the four pieces: the realized pair of fan and embedding is a theorem (`P1854.RealizedExists_of`, its hypotheses `r1` to `r25`). -/
theorem GapLevel_plan (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension)
    (r1 : CriticalFK.S44.P5_3) (r2 : CriticalFK.S44.TourUnique) (r3 : CriticalFK.S44.Q13_fresh) (r4 : CriticalFK.S44.Q17_return)
    (r5 : CriticalFK.S44.Q17_clock) (r6 : CriticalFK.S44.Q13_dense) (r7 : CriticalFK.S44.R_coupling) (r8 : CriticalFK.S44.R_marked)
    (r9 : CriticalFK.S44.P5_3_mixed) (r10 : CriticalFK.S44.Q13_grid) (r11 : CriticalFK.S09.LabelInput_critical) (r12 : CriticalFK.S44.Q16_source)
    (r13 : CriticalFK.S08.P5_9) (r14 : CriticalFK.S02.CLE4SphereLaw) (r15 : CriticalFK.S43.U6_1a_signs) (r16 : CriticalFK.S10.P6_1)
    (r17 : CriticalFK.S48.LengthAgreement) (r18 : CriticalFK.S10.U6_1h) (r19 : CriticalFK.S44.CritMap_exists) (r20 : CriticalFK.S44.R_jumpNodes)
    (r21 : CriticalFK.S44.Q13_fork) (r22 : CriticalFK.S44.R_lists) (r23 : CriticalFK.S44.Q13_target) (r24 : CriticalFK.S10.P5_7_line)
    (r25 : CriticalFK.S07.P5_7a)
    (g1 : CriticalFK.P2011.Gap1) (g2 : CriticalFK.P2011.Gap2) (g3 : CriticalFK.P2011.Gap3) (g4 : CriticalFK.P2011.Gap4) : CriticalFK.P1491.GapLevel :=
  level_of_realized t f (P1854.RealizedExists_of r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25) h hg hc g1 g2 g3 g4

end CriticalFK.P2011
#print axioms CriticalFK.P2011.GapLevel_plan
