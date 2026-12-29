import CriticalFK.P1828Near
import CriticalFK.P1828Main
import CriticalFK.P1828Read
import CriticalFK.P539Read
import CriticalFK.P704Plan

/-! P1828: `P704.Gap3`. The uniformized finite maps are near the identity in the chart of the marks (`marksNear_of`), so their
areas and loops converge along subsequences; the size gives the height, the most even loop the colours (`main_converges`), and the
area gives the field (`P705.StateFromArea_of`). Limits along subsequences are readable (`read_limit`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 P704 S09 P539

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

/-- A sample with this bare map. -/
def dress (b : Bare) : PalmSample := ⟨b.1, ((b.2, fun _ => 0), Classical.arbitrary _)⟩

theorem dress_measurable : Measurable dress :=
  P191.measurable_sigma_out _ fun k => (P191.measurable_sigma_in k).comp
    ((measurable_id.prodMk measurable_const).prodMk
      (measurable_const : Measurable fun _ : ST1.Sample (ST4.size k) => (Classical.arbitrary (ST1.Flag (ST4.size k)))))

theorem pair {Ω E F : Type} {m : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F] {f : Ω → E} {g : Ω → F}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] fun ω => (f ω, g ω) := hf.prodMk hg

theorem after {Ω E F : Type} {m : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F] {f : Ω → E} {g : E → F}
    (hg : Measurable g) (hf : Measurable[m] f) : Measurable[m] fun ω => g (f ω) := hg.comp hf

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem surface_class (hx : IsSurface κ x) : x.primary.law.map x.sphere ≪ sphereMarkedLaw.restrict {z | z.2.2 = false} := by
  cases κ with
  | free =>
    have h := hx.1.2.2.2.1.map measurable_fst
    rw [Measure.map_map measurable_fst (hx.1.2.1.prodMk hx.1.2.2.1)] at h
    have e : pairContinuumClass.map Prod.fst = sphereMarkedLaw.restrict {z | z.2.2 = false} := by
      unfold pairContinuumClass; simp
    rwa [e] at h
  | unit n => exact hx.2.2.2.2.2.1

theorem surface_ae (hx : IsSurface κ x) {p : SphereMarked → Prop} (hp : ∀ᵐ S ∂sphereMarkedLaw, p S) :
    ∀ᵐ ω ∂x.primary.law, p (x.sphere ω) := by
  obtain ⟨-, h1, -, h2, -⟩ := P703.surface_basic hx
  exact ae_of_ae_map h1.aemeasurable (h2.ae_le hp)

theorem surface_bit (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false :=
  ae_of_ae_map (P703.surface_basic hx).2.1.aemeasurable ((surface_class hx).ae_le
    (ae_restrict_mem (s := {z : SphereMarked | z.2.2 = false}) (measurable_snd.snd (measurableSet_singleton false))))

/-- `mainLimit` is a limit. -/
theorem main_limit (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => mainBlue (bare x j ω)) atTop (𝓝 (mainLimit x ω)) := by
  have hD : ∀ᵐ S ∂sphereMarkedLaw, S.1.1.2.IsSimpleDisjoint := P192.marked_of_sample (P := fun y => y.1.2.IsSimpleDisjoint)
    (P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1))
  filter_upwards [(P703.surface_basic hx).2.2.2.2, surface_bit hx, surface_ae hx (P705.good_marked hC h9), surface_ae hx hD,
    surface_ae hx (P192.marked_of_sample (P705.DistinctAreas_of hC h9)), surface_ae hx P705.no_atoms] with ω h1 h2 h3 h4 h5 h6
  obtain ⟨-, -, w, hF, hm, hc, hM, -⟩ := h1
  obtain ⟨V, hV⟩ := main_converges (z := fun j => x.primary.finite j ω) (H := x.primary.placement ω) w hF (hm 0) hc
    (P705.blue_bit hM h3 h2) h3 h4 h5 h6
  have : mainLimit x ω = V := hV.limsup_eq
  rw [this]
  exact hV

/-- When the charts converge along a subsequence, the uniformized maps are normalized like the limit. -/
theorem normalizes {ω : Ω} (h : x.SpatialComparison ω) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h0 : Tendsto (fun j => stray x (s j) ω) atTop (𝓝 0)) : Normalizes (fun j => x.primary.finite (s j) ω) (x.sphere ω) := by
  obtain ⟨h1, h2, w, ⟨η, h3, h4⟩, h5, -⟩ := h
  refine ⟨fun j => x.primary.placement ω (s j), fun j => h1 _, fun ε hε => hs.eventually (h2 ε hε),
    ⟨fun j => w.1 _, w.2.1, fun f hf hb => (w.2.2 f hf hb).comp hs⟩,
    ⟨fun j => η (s j), fun j => h3 _, fun ε hε => hs.eventually (h4 ε hε)⟩, fun i => (h5 i).comp hs, ?_⟩
  have hu : TendstoUniformly (fun j w => primaryCoordinate x.primary ω (s j) w)
      (S16.prescribedNormalization (x.sphere ω).1.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with j hj v
    have h6 := (dist_le_stray x (s j) ω (primaryCoordinate x.primary ω (s j) v)).trans_lt hj
    have e : surfaceMap .marks x ω (s j) (primaryCoordinate x.primary ω (s j) v) =
        S16.prescribedNormalization (x.sphere ω).1.2 v := by simp [surfaceMap, stageMap, gaugeMap]
    rw [e] at h6
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h6
  simp only [P703.primary_spec] at hu
  exact hu

/-- The label in the chart of the marks is readable. -/
theorem label_read (t : S48.TreeExists) (f : S48.FanTheorem) (hP2 : S01.P2_9) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (hP : P8_5_surface) (hx : IsSurface κ x) (hsh : κ.Shared x) [IsProbabilityMeasure x.primary.law] :
    Measurable[readSpace x] (label .marks x) := by
  obtain ⟨-, hS, -, -, hc⟩ := P703.surface_basic hx
  have hT : Measurable fun ω => gaugeTarget .marks (x.sphere ω).1 := (P589.gaugeTarget_measurable .marks).comp hS.fst
  have hb := bare_measurable hx
  have norm (ns : ℕ → ℕ) (hns : StrictMono ns) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂x.primary.law, Normalizes (fun j => x.primary.finite (ns (φ j)) ω) (x.sphere ω) := by
    obtain ⟨φ, hφ, h⟩ := stray_tendsto t f hP hx hsh hns
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [h, hc] with ω h1 h2
    exact normalizes h2 (hns.comp hφ).tendsto_atTop h1
  have r1 : Measurable[readSpace x] fun ω => (gaugeTarget .marks (x.sphere ω).1).1.2 := by
    refine read_limit ((continuous_snd.measurable : Measurable fun s : ST2.State => s.2).comp hT.fst) hb (r := fun _ => areaRead ∘ dress) (fun _ => areaRead_measurable.comp dress_measurable) fun ns hns => ?_
    obtain ⟨φ, hφ, h⟩ := norm ns hns
    refine ⟨φ, hφ, h.mono fun ω hω => ?_⟩
    rw [P701.normalized_eq]
    exact area_limit hω
  have r2 : Measurable[readSpace x] fun ω => (gaugeTarget .marks (x.sphere ω).1).2 := by
    refine read_limit hT.snd hb (r := fun _ => loopsRead ∘ dress) (fun _ => loopsRead_measurable.comp dress_measurable) fun ns hns => ?_
    obtain ⟨φ, hφ, h⟩ := norm ns hns
    refine ⟨φ, hφ, h.mono fun ω hω => ?_⟩
    rw [P701.normalized_eq]
    exact loops_limit hω
  have r3 : Measurable[readSpace x] x.height := by
    refine read_limit (height_measurable hx) hb
      (r := fun j b => 1 / 2 * Real.log (pairAreaUnit (x.primary.scale j) * (2 * ((b.1 : ℝ) + 1))))
      (fun j => P191.measurable_sigma_out _ fun k => (measurable_const : Measurable fun _ : ST1.Sample (ST4.size k) =>
        1 / 2 * Real.log (pairAreaUnit (x.primary.scale j) * (2 * ((k : ℝ) + 1))))) fun ns hns => ⟨id, strictMono_id, ?_⟩
    filter_upwards [hc] with ω h
    have h7 := (((Real.continuousAt_log (Real.exp_pos (2 * x.height ω)).ne').tendsto).comp h.2.2.2.2.2.2.2).const_mul (1 / 2)
    rw [Real.log_exp, show (1 / 2 : ℝ) * (2 * x.height ω) = x.height ω by ring] at h7
    exact h7.comp hns.tendsto_atTop
  have r4 : Measurable[readSpace x] (mainLimit x) :=
    read_limit (mainLimit_measurable hx) hb (fun _ => mainBlue_measurable) fun ns hns =>
      ⟨id, strictMono_id, (main_limit hC h9 hx).mono fun ω h => h.comp hns.tendsto_atTop⟩
  obtain ⟨ρ, hρ, h⟩ := P705.StateFromArea_of hP2 hC
  have r : Measurable[readSpace x] fun ω => (((ρ (gaugeTarget .marks (x.sphere ω).1).1.2, (gaugeTarget .marks (x.sphere ω).1).2),
      x.height ω), mainLimit x ω) :=
    pair (pair (pair (after hρ r1) r2) r3) r4
  refine read_congr r ?_
  filter_upwards [surface_ae hx (P192.marked_of_sample h)] with ω h1
  change (((gaugeTarget .marks (x.sphere ω).1, x.height ω), mainLimit x ω) : Label) = _
  rw [h1]

/-- **P704.Gap3**, from named earlier statements. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S01.P2_9)
    (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9) : CriticalFK.P704.Gap3 := by
  intro hP κ Ω _ x hx hsh
  have := (P703.surface_basic hx).1
  exact ⟨marksNear_of h1 h2 hP hx hsh, fun C hC => (label_read h1 h2 h3 h4 h5 hP hx hsh hC).2⟩

end CriticalFK.P1828
#check @CriticalFK.P1828.Gap3_of
#print axioms CriticalFK.P1828.Gap3_of
