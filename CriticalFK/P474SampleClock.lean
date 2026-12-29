import CriticalFK.P474SampleRegions

/-! Joint measurability of the recovered clock for arbitrary marked parents. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P474.RawSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

theorem cut_chart {n : ℕ} {x : X} (hv : P.valid n x) :
    P112.Cht (bornRegion (P.disk x) (P.geo x) (rationalPoint n))
      (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) := by
  have hc := ((P.valid_iff n x).1 hv).1
  have cut := P112.birth_cut (P.marks x) (P.gen x).tame (P.gen x).full0
    hc.1 hc.2.2.1 hc.2.2.2
  refine P112.comp_chart (P103.pathTo _ (P.gen x).tame _) ?_
    (by rw [P103.range_pathTo]; exact cut.hU)
  show ‖parentTrace (P.disk x) (P.geo x) (0 * _)‖ = 1
  rw [zero_mul]; exact P112.trace_zero (P.marks x) (P.gen x).tame (P.gen x).full0

theorem cut_disky {n : ℕ} {x : X} (hv : P.valid n x) :
    MoT.S05M2.Disky (P.off (rationalPoint n) x) (rationalPoint n) := by
  have hc := ((P.valid_iff n x).1 hv).1
  have cut := P112.birth_cut (P.marks x) (P.gen x).tame (P.gen x).full0
    hc.1 hc.2.2.1 hc.2.2.2
  have he : points (MoT.S05M2.cpt (P.off (rationalPoint n) x) (rationalPoint n)) =
      bornRegion (P.disk x) (P.geo x) (rationalPoint n) := P.region_eq hc.1 x
  refine ⟨connectedComponentIn_subset _ _ (show _ ∈ points (P.region _ x) from hv.2.2.1), ?_, ?_⟩
  · rw [he]
    refine P112.simply (P103.pathTo _ (P.gen x).tame _) ?_
      (by rw [P103.range_pathTo]; exact cut.hU)
    show ‖parentTrace (P.disk x) (P.geo x) (0 * _)‖ = 1
    rw [zero_mul]; exact P112.trace_zero (P.marks x) (P.gen x).tame (P.gen x).full0
  · rw [he]
    intro h
    have hsub : bornRegion (P.disk x) (P.geo x) (rationalPoint n) ⊆ IGBlueprint.D :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    have := hsub (h ▸ mem_univ (1 : ℂ))
    simp [IGBlueprint.D] at this

theorem chart_eq {n : ℕ} {x : X} (hv : P.valid n x) :
    EqOn (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)))
      (MoT.S05M2.rmap (P.off (rationalPoint n) x) (rationalPoint n)) IGBlueprint.D := by
  have hc := (P.valid_iff n x).1 hv
  let U := bornRegion (P.disk x) (P.geo x) (rationalPoint n)
  have he : points (MoT.S05M2.cpt (P.off (rationalPoint n) x) (rationalPoint n)) = U :=
    P.region_eq hc.1.1 x
  have hC := P.cut_chart hv
  refine MoT.S05M2.rmap_unique (P.cut_disky hv) ⟨⟨hC.diff, ?_⟩, ?_⟩
  · rw [he]; exact hC.bij
  · have hx : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧
        (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
      by_contra hn
      have h0 : componentChart U = fun _ => 0 := dite_eq_right hn
      have hi := hC.bij.injOn
      change InjOn (componentChart U) IGBlueprint.D at hi
      rw [h0] at hi
      have := hi (Metric.mem_ball_self one_pos) (show (1 / 2 : ℂ) ∈ IGBlueprint.D by
        change (1 / 2 : ℂ) ∈ Metric.ball 0 1
        rw [mem_ball_zero_iff]; norm_num) rfl
      norm_num at this
    have hext : componentChart U = radialExtension hx.choose := dite_eq_left hx
    obtain ⟨-, h2, h3, h4⟩ := hx.choose_spec
    have hE := P112.radial_ball hx.choose
    change (componentChart U) 0 = _ ∧ _
    rw [hext]
    constructor
    · rw [hE (Metric.mem_ball_self one_pos), h2, ← hc.2]
    · have : radialExtension hx.choose =ᶠ[𝓝 0] hx.choose :=
        hE.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos)
      rw [this.deriv_eq]
      exact Complex.pos_iff.2 ⟨h4, h3.symm⟩

def stripChart (n : ℕ) (x : X) (u : ℂ) : ℂ :=
  if P.valid n x then Complex.log (S04.uncayley
    (MoT.S05M2.rmap (P.off (rationalPoint n) x) (rationalPoint n) (S04.compactify u))) else u

theorem stripChart_conf (n : ℕ) (x : X) : Conf (P.stripChart n x) quantumStrip quantumStrip := by
  by_cases hv : P.valid n x
  · have he : P.stripChart n x = (Complex.log ∘ S04.uncayley) ∘
        (MoT.S05M2.rmap (P.off (rationalPoint n) x) (rationalPoint n)) ∘ S04.compactify := by
      ext u; simp only [stripChart, hv, ite_true, Function.comp_def]
    rw [he]
    obtain ⟨⟨h1, h2⟩, -⟩ := MoT.S05M2.rmap_isNorm (P.cut_disky hv)
    have hs : points (MoT.S05M2.cpt (P.off (rationalPoint n) x) (rationalPoint n)) ⊆ points dWin := by
      refine (connectedComponentIn_subset _ _).trans ?_
      exact interior_mono sdiff_subset
    have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
    refine P107.conf_expand.comp (Conf.comp ⟨?_, ?_, ?_⟩ P107.conf_compactify)
    · rw [hb]; exact h1
    · rw [hb]; exact h2.injOn
    · rw [hb]; exact fun z hz => hb ▸ hs (h2.mapsTo hz)
  · have he : P.stripChart n x = id := by ext u; simp [stripChart, hv]
    rw [he]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem stripChart_meas (n : ℕ) (u : ℂ) : Measurable fun x => P.stripChart n x u := by
  refine Measurable.ite (P.valid_meas n) ?_ measurable_const
  have h : Measurable fun x => (P.off (rationalPoint n) x, rationalPoint n, S04.compactify u) :=
    (P.off_meas _).prodMk measurable_const
  exact Complex.measurable_log.comp (P106.uncayley_meas.comp
    (MoT.S05M2.measurable_rmap.comp h))

theorem cutField_meas (γ : ℝ) (n : ℕ) : Measurable fun p : S04.StripField × X =>
    chg γ quantumStrip (P.stripChart n p.2) p.1 :=
  MoT.S05M6.measurable_chg_family γ (U := quantumStrip) (V := quantumStrip)
    (F := P.stripChart n) (P.stripChart_conf n) (fun z _ => P.stripChart_meas n z)

def cutDisk (γ : ℝ) (n : ℕ) (x : X) : S04.DiskState :=
  S04.diskState γ (chg γ quantumStrip (P.stripChart n x) (P.disk x).1.1.1)

theorem cutDisk_pair_meas (γ : ℝ) (n : ℕ) :
    Measurable fun p : S04.StripField × X =>
      S04.diskState γ (chg γ quantumStrip (P.stripChart n p.2) p.1) :=
  (P101.measurable_diskState γ).comp (P.cutField_meas γ n)

theorem parentField_meas : Measurable fun x => (P.disk x).1.1.1 :=
  P.disk_meas.fst.fst.fst

theorem cutDisk_meas (γ : ℝ) (n : ℕ) : Measurable (P.cutDisk γ n) := by
  have he : P.cutDisk γ n = (fun p : S04.StripField × X =>
      S04.diskState γ (chg γ quantumStrip (P.stripChart n p.2) p.1)) ∘
      (fun x => ((P.disk x).1.1.1, x)) := rfl
  rw [he]
  exact (P.cutDisk_pair_meas γ n).comp (P.parentField_meas.prodMk measurable_id)

theorem cutDisk_eq (γ : ℝ) {n : ℕ} {x : X} (hv : P.valid n x) :
    pulledDisk γ (P.disk x).1.1
      (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) = P.cutDisk γ n x := by
  have hC := P.cut_chart hv
  have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
  have c1 : Conf (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact hC.diff
    · rw [hb]; exact hC.bij.injOn
    · rw [hb]; exact fun z hz =>
        ((connectedComponentIn_subset _ _).trans sdiff_subset) (hC.bij.mapsTo hz)
  have c2 := c1.comp P107.conf_compactify
  unfold pulledDisk cutDisk
  congr 1
  have he : unitField γ (P.disk x).1.1 =
      chg γ dWin (Complex.log ∘ S04.uncayley) (P.disk x).1.1.1 := rfl
  rw [he, chg_comp γ P107.conf_expand c2]
  refine S03S2.chg_congr' γ (fun u hu => ?_) _
  have hu' : S04.compactify u ∈ Metric.ball (0 : ℂ) 1 := hb ▸ P107.conf_compactify.maps hu
  unfold stripChart
  rw [ite_eq_left hv, ← P.chart_eq hv hu']
  rfl

def size (γ : ℝ) (n : ℕ) (x : X) : ℝ := ((P.cutDisk γ n x).2.2 univ).toReal
theorem size_meas (γ : ℝ) (n : ℕ) : Measurable (P.size γ n) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp (P.cutDisk_meas γ n).snd.snd)).ennreal_toReal

end CriticalFK.P474.RawSamples
