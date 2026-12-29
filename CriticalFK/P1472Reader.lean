import CriticalFK.P1468

/-! P1472: the reader of P1468 for any finite reading. If a Borel reading of finite maps and marks converges along every sequence of maps
with a stable chart (`P1819.Track`) whose tree and marks lie in a Borel set G of full measure, then its limit is one Borel function of tree
and marks, the same for all extractions of one kind. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1472
open S08 I01 P1159 P1819 P1468 P599

variable {Y : Type} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

/-- Two sequences with the same tree and marks give the same limit, if the reading converges along the mixed sequence. -/
theorem same_limit {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} (F : ℝ → PalmSample × MosaicMarks → Y)
    (g : Track c P x t m) (g' : Track c P' x' t m)
    (hl : ∀ Q y, Track c Q y t m → ∃ w, Tendsto (fun j => F (Q j) (y j, m)) atTop (𝓝 w)) {w w' : Y}
    (h : Tendsto (fun j => F (P j) (x j, m)) atTop (𝓝 w)) (h' : Tendsto (fun j => F (P' j) (x' j, m)) atTop (𝓝 w')) : w = w' := by
  obtain ⟨v, hv⟩ := hl _ _ (g.mix g')
  have e0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have e1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have a0 : v = w := tendsto_nhds_unique (hv.comp e0) (h.congr fun n => by simp [P1819.mix])
  have a1 : v = w' := tendsto_nhds_unique (hv.comp e1) (h'.congr fun n => by
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [P1819.mix, h1, h2])
  exact a0.symm.trans a1

/-- **One Borel function for the limit of a reading.** -/
theorem shared_limit (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (κ : SurfaceKind) (c : FiniteChartCode)
    (F : ℝ → PalmSample × MosaicMarks → Y) (hF : ∀ P, Measurable (F P)) {G : Set (S12.PrimaryInput × MosaicMarks)} (hG : MeasurableSet G)
    (aG : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ G)
    (hl : ∀ P x t m, Track c P x t m → (t, m) ∈ G → ∃ w, Tendsto (fun j => F (P j) (x j, m)) atTop (𝓝 w)) :
    ∃ Φ : S12.PrimaryInput × MosaicMarks → Y, Measurable Φ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
      ∀ᵐ z ∂allChartMeasure p c, Tendsto (fun j => F (p.scale j) (p.finite j z.1, z.2)) atTop (𝓝 (Φ ((p.limit z.1).tree, z.2))) := by
  obtain ⟨ν, _, hν⟩ := tree_law h1 h3 κ
  obtain ⟨B, hB, hg, hBν⟩ := good_set ν
  have := P599.Cut.markLaw_sfinite
  let I := {P : ℕ → ℝ // Tendsto P atTop atTop}
  have : Nonempty I := ⟨⟨fun j => (j : ℝ), tendsto_natCast_atTop_atTop⟩⟩
  let S : I → Set Data := fun P => {q | Sound c B P.1 q ∧ q.2 ∈ G}
  have mS : ∀ P, MeasurableSet (S P) := fun P =>
    (measurableSet_setOfPred.2 (sound_measurable c hB P.1)).inter (measurable_snd hG)
  have mF : ∀ (P : I) j, Measurable fun q : Data => F (P.1 j) (q.1 j, q.2.2) := fun P j =>
    (hF _).comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd.snd)
  have key : ∀ P : I, ∃ Φ : S12.PrimaryInput × MosaicMarks → Y, Measurable Φ ∧
      ∀ q ∈ S P, Tendsto (fun j => F (P.1 j) (q.1 j, q.2.2)) atTop (𝓝 (Φ q.2)) := fun P => by
    refine limit_factor (mS P) (mF P) measurable_snd (fun q hq => hl _ _ _ _ (Sound.track hg P.2 hq.1) hq.2) ?_
    intro q hq q' hq' e v w hv hw
    have t1 := Sound.track hg P.2 hq.1
    have t2 := Sound.track hg P.2 hq'.1
    rw [← e] at t2 hw
    exact same_limit F t1 t2 (fun Q y T => hl _ _ _ _ T hq.2) hv hw
  choose f mf hf using key
  let R : I → Set (S12.PrimaryInput × MosaicMarks) := fun P => {v | ∃ x : ℕ → PalmSample, (x, v) ∈ S P}
  have nR : ∀ (μ : Measure (S12.PrimaryInput × MosaicMarks)) [IsFiniteMeasure μ] P, NullMeasurableSet (R P) μ := fun μ _ P =>
    MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (E := {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | (w.2, w.1) ∈ S P})
      ((measurable_snd.prodMk measurable_fst) (mS P))
  obtain ⟨A, hA, hAf⟩ := glue (ν.prod mosaicMarkLaw) R nR mf (by
    rintro P P' v ⟨x, hx⟩ ⟨x', hx'⟩
    exact same_limit F (Sound.track (q := (x, v)) hg P.2 hx.1) (Sound.track (q := (x', v)) hg P'.2 hx'.1)
      (fun Q y T => hl _ _ _ _ T hx.2) (hf P (x, v) hx) (hf P' (x', v) hx'))
  refine ⟨A, hA, fun Ω _ p hp => ?_⟩
  obtain ⟨X, k1, -⟩ := kind_ae h1 h3 hp
  have := X.prob
  have hl' := hν Ω p hp
  have bt : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := by
    refine ae_of_ae_map X.tree.aemeasurable ?_
    rw [hl']
    refine hBν ?_
    rw [← hl']
    exact fine_law X.tree k1
  have hA' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ R ⟨p.scale, X.scale⟩ →
      A ((p.limit z.1).tree, z.2) = f ⟨p.scale, X.scale⟩ ((p.limit z.1).tree, z.2) := by
    have q : MeasurePreserving (fun z : Ω × MosaicMarks => ((p.limit z.1).tree, z.2)) (p.law.prod mosaicMarkLaw) (ν.prod mosaicMarkLaw) :=
      MeasurePreserving.prod ⟨X.tree, hl'⟩ (MeasurePreserving.id _)
    exact q.quasiMeasurePreserving.ae (hAf ⟨p.scale, X.scale⟩)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [sound_ae h1 h3 hp c bt bound, hA', aG Ω p hp] with z a1 a2 a3 hz
  have s : dataAt p z ∈ S ⟨p.scale, X.scale⟩ := ⟨a1 hz, a3⟩
  rw [a2 ⟨_, s⟩]
  exact hf ⟨p.scale, X.scale⟩ (dataAt p z) s

end CriticalFK.P1472
#print axioms CriticalFK.P1472.shared_limit
