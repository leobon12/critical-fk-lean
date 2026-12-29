import CriticalFK.P1159Law
import CriticalFK.P1311Main

/-! P1457: almost every sample of a primary extraction is good. The mosaic limits are NOT assumed
(`P1159.raw_has`, `P1311.good_ae` ask for a marked extraction, which contains them). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1457
open S08 I01 P1153 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Every node of the limit tree is good, in particular no jump has the size of a rational cutoff. -/
theorem nodes_good (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ A, P1160.Good (val (p.limit ω) A) := by
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := P1159.free_exists (Q := fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
  obtain ⟨b1, b2⟩ := P1311.borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have hlab : PrimaryLabels p := hp.2.2.2.2.2.2.2.1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have es : ∀ j, y.scale j = p.scale (t j) := fun j => by rw [ys]; rfl
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = y.law.map (fun ω => (y.limit ω).tree) := by
    refine P1311.same_limit (f := fun j => p.finite (t j)) (g := y.finite)
      (F := fun j x => finitePrimary x (p.scale (t j)) (pairAreaUnit (p.scale (t j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (yf j).1)
      (fun j => (hp.2.1 _).2.2.trans (by rw [(yf j).2, es])) (fun j => hfin _)
      mp.aemeasurable ym.aemeasurable ?_ ?_
    · filter_upwards [hlab] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h1
      refine tendsto_pi_nhds.2 fun a => (h1.1 a).congr fun j => ?_
      rw [es]
  refine ae_all_iff.2 fun A => ?_
  let φ : S12.PrimaryInput → ℝ × Part := fun T => (P1311.start (T []), part (P661.nodePart (T A)))
  have mφ : Measurable φ := (P1311.start_measurable.comp (measurable_pi_apply [])).prodMk
    (part_continuous.measurable.comp
      (P661.nodePart_continuous.measurable.comp (measurable_pi_apply A)))
  have eφ : ∀ L : PrimaryLimit, val L A = φ L.tree := fun L => by unfold val; rw [perimeter_start]
  have e : p.law.map (fun ω => val (p.limit ω) A) = y.law.map (fun ω => val (y.limit ω) A) := by
    simp only [eφ]
    have h4 := congrArg (Measure.map φ) hlaw
    rw [Measure.map_map mφ mp, Measure.map_map mφ ym] at h4
    exact h4
  have h5 := P662.ae_map_of_null (val_measurable ym A)
    (good_null (y.law.map fun ω => val (y.limit ω) A)) (yg.mono fun ω h => (h.2 A).1)
  rw [← e] at h5
  exact ae_of_ae_map (val_measurable mp A).aemeasurable h5

theorem cutoffs (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, P1311.CutoffFree p ω := by
  filter_upwards [nodes_good h1 h3 hp] with ω h a v hv κ hκ τ
  have h2 := (h a).free κ hκ τ
  unfold val at h2
  rw [hv] at h2
  exact h2

/-- **Almost every sample is good.** -/
theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, P1311.Good p ω := by
  have hlab : PrimaryLabels p := hp.2.2.2.2.2.2.2.1
  have hmesh : ExplorationMesh p := hp.2.2.2.2.2.2.2.2.1
  have hreq : PrimaryRequests p := hp.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hlab, hmesh, hreq, hp.2.2.1.2.2.1, cutoffs h1 h3 hp] with ω h1 h2 h3 h4 h6
  have hn := fun a => (h1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := h4
  exact ⟨hp.1, hn, fun a => (h1 a).1, fun a => (h1 a).2.1, h2.2.2.2.1, h2.2.2.2.2,
    fun a v hv => (h2.2.1 a 1 one_pos v hv).1, hL, blue_limit hp.1 hr (hn []), requested hn h3, h6⟩

end CriticalFK.P1457
#print axioms CriticalFK.P1457.good_ae
