import CriticalFK.P724Limit
import CriticalFK.P724Chart
import CriticalFK.P38MeshBound
import CriticalFK.P38CellReadout
import CriticalFK.P38LayerFibre
import CriticalFK.P38GraphTransfer
import CriticalFK.P38PointCells
import CriticalFK.P38HeightReadout
import CriticalFK.P38ConformalCharts
import CriticalFK.P38NestedContainment

/-! P724, part 10: given the first layer, the loops in the cell of 0 are a conformal image of the nested law, and
the field read in this chart is a Dirichlet field plus a continuous function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 S10 MoT.S06P3

/-- The field from which the loops are read, the reader, the first layer, the conditional law. -/
def mu : Measure (Fld uW) := gffLaw uW fun _ => 0
def GG : Fld uW → LoopCollection := P38.nestingCollectionReader uW 0
def layer : Fld uW → Layer := P38.rootLayer uW 0

theorem gff_mu : GFF mu id fun _ => 0 :=
  Lib.N25_2.gff_gffLaw (P202.admissible_of_dirichlet (Or.inl disk_uW)) (S03S2.zero_loc _)

theorem mu_eq : mu = dirU := by rw [← dir_law gff_mu, Measure.map_id]
instance : IsProbabilityMeasure mu := by rw [mu_eq]; infer_instance

theorem gff_dirU : GFF dirU id fun _ => 0 := mu_eq ▸ gff_mu

def PP : Measure (Fld uW × Layer) := mu.map fun h => (h, layer h)

variable (hU : S43.U6_1a)
include hU

theorem meas_GG : Measurable GG := P38.measurable_nestingCollectionReader_at hU.1 disk_uW.2 0
theorem meas_layer : Measurable layer := P38.measurable_rootLayer hU.1 uW 0
theorem meas_graph : Measurable fun h => (h, layer h) := measurable_id.prodMk (meas_layer hU)
theorem prob_PP : IsProbabilityMeasure PP := (Measure.isProbabilityMeasure_map_iff (meas_graph hU).aemeasurable).2 inferInstance
theorem coup_PP : TwoValuedCoupling uW 0 (2 * heightGap) (2 * heightGap) PP := (P38.rootLayer_map hU.1 disk_uW 0).2

theorem nest_eq : nest = mu.map GG := by
  have h := P38.s43DiskLaw_eq hU disk_uW (nest_spec (P38.NestedDisk_of hU))
  exact (congrArg (fun m : ProbabilityMeasure LoopCollection => (m : Measure LoopCollection)) h).symm

omit hU in
theorem disint [IsFiniteMeasure PP] (hm : Measurable layer) {g : Fld uW → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k, g k ∂mu = ∫⁻ h, ∫⁻ k, g k ∂P202.fibre uW PP (layer h) ∂mu := by
  have hgr : Measurable fun h => (h, layer h) := measurable_id.prodMk hm
  have e1 : ∫⁻ k, g k ∂mu = ∫⁻ y, g y.2 ∂(PP.map Prod.swap) := by
    have a1 := lintegral_map (μ := PP) (f := fun y : Layer × Fld uW => g y.2) (hg.comp measurable_snd) measurable_swap
    have a2 := lintegral_map (μ := mu) (f := fun x : Fld uW × Layer => g x.1) (hg.comp measurable_fst) hgr
    exact (a1.trans a2).symm
  have e2 : PP.map Prod.snd = mu.map layer := by rw [PP, Measure.map_map measurable_snd hgr]; rfl
  have e3 := Measure.lintegral_compProd (μ := PP.map Prod.snd) (κ := P202.fibre uW PP)
    (f := fun y : Layer × Fld uW => g y.2) (hg.comp measurable_snd)
  have e4 := lintegral_map (μ := mu) (f := fun x : Layer => ∫⁻ k, g k ∂P202.fibre uW PP x) hg.lintegral_kernel hm
  rw [e1, ← P202.fibre_joint, e3, e2, e4]

omit hU in
theorem ae_fib [IsFiniteMeasure PP] (hm : Measurable layer) {p : Fld uW → Prop} (h : ∀ᵐ k ∂mu, p k) :
    ∀ᵐ h ∂mu, ∀ᵐ k ∂P202.fibre uW PP (layer h), p k := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := disint hm (measurable_one.indicator mN)
  rw [lintegral_indicator_one mN, h0] at h1
  have h2 := (lintegral_eq_zero_iff ((Kernel.measurable_coe _ mN).comp hm)).1 (by
    simpa only [Function.comp_def, lintegral_indicator_one mN] using h1.symm)
  filter_upwards [h2] with h hh
  exact measure_mono_null hN hh

/-- The radii used in the comparison. -/
def rr (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

omit hU in
theorem rr_mem (n : ℕ) : 0 < rr n ∧ rr n < 1 := by
  have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one h).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  exact ⟨sub_pos.2 h1, sub_lt_self _ (by positivity)⟩

def BadU (δ : ℝ) : Set (Fld uW × Fld uW) := {x | (restrictField pWin x.1, GG x.2) ∈ Bad pWin (S43.disk (min δ 1))}

omit hU in
theorem hold_local {A : Set Sph} {f : Sph ≃ₜ Sph} (Γ : LoopCollection) :
    Into f (mapCollection f.symm (P38.localCollection A Γ)) Γ := into_local A (into_symm f _)

/-- The laws in one cell. -/
theorem in_cell {V : Window} (hb : S43.BoundedDisk V) {d : ℝ} {κ : Measure (Fld uW)} [IsProbabilityMeasure κ]
    (hF : κ.map (restrictField V) = gffLaw V fun _ => d) (hV : V ≤ uW)
    (hR : ∀ᵐ k ∂κ, S43.IsNestedReadout V d (restrictField V k) (P38.localCollection (onSphere V) (GG k)))
    {f : Sph ≃ₜ Sph} (hf : IsUniformization f (onSphere uW) (onSphere V)) :
    κ.map (fun k => mapCollection f.symm (P38.localCollection (onSphere V) (GG k))) = nest := by
  have hN := P38.NestedDisk_of hU
  have mr : Measurable (restrictField V : Fld uW → Fld V) := Lib.N2_3R.measurable_restrictField hV
  have mG := P38.measurable_nestingCollectionReader_at hU.1 hb.2 d
  have h1 : ∀ᵐ k ∂κ, S43.IsNestedReadout V d (restrictField V k) (P38.nestingCollectionReader V d (restrictField V k)) := by
    refine ae_of_ae_map mr.aemeasurable (p := fun k => S43.IsNestedReadout V d k (P38.nestingCollectionReader V d k)) ?_
    rw [hF]
    exact (P38.s43_ae_nestingCollectionReader hU hb d).mono fun _ h => h.1
  have h2 : κ.map (fun k => mapCollection f.symm (P38.localCollection (onSphere V) (GG k))) =
      (κ.map fun k => P38.nestingCollectionReader V d (restrictField V k)).map (mapCollection f.symm) := by
    refine Eq.trans (Measure.map_congr ?_)
      (Measure.map_map (μ := κ) (mapCollection_continuous f.symm).measurable (mG.comp mr)).symm
    filter_upwards [h1, hR] with k a b
    exact congrArg (mapCollection f.symm) (P38.s43_readout_unique b a)
  have h3 : (κ.map fun k => P38.nestingCollectionReader V d (restrictField V k)) = (P38.s43DiskLaw hU V hb : Measure LoopCollection) := by
    refine (Measure.map_map (μ := κ) mG mr).symm.trans ?_
    rw [hF, P38.s43_nestingReader_law_independent_height hU hb d]; rfl
  rw [h2, h3]
  have h4 := hN.2 V uW hb disk_uW f.symm (P38.uniformization_symm f hf) _ (P38.s43DiskLaw_spec hU hb)
  exact congrArg (fun m : ProbabilityMeasure LoopCollection => (m : Measure LoopCollection))
    (P38.s43_disk_law_unique h4 (nest_spec hN))

/-- **The comparison in the cell of 0.** -/
theorem cell_bound {V : Window} (hb : S43.BoundedDisk V) {d : ℝ} {κ : Measure (Fld uW)} [IsProbabilityMeasure κ]
    (hF : κ.map (restrictField V) = gffLaw V fun _ => d) (hV : V ≤ uW)
    (hR : ∀ᵐ k ∂κ, S43.IsNestedReadout V d (restrictField V k) (P38.localCollection (onSphere V) (GG k)))
    (hJ : P38.JordanTrace (P38.windowBoundary V)) (h0 : (0 : ℂ) ∈ points V)
    (hc : closure (onSphere V) ⊆ onSphere uW) : ∃ n, ∀ δ > 0, badM (δ / rr n) ≤ dirU.prod κ (BadU δ) := by
  obtain ⟨φ, f, R, R0, R1, hf, fp, φ0, cφ, hfz, hφR⟩ := cell_chart hb hJ h0 hc
  obtain ⟨n, hn⟩ : ∃ n, R ≤ rr n := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 R1)
    refine ⟨n, ?_⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    unfold rr; linarith
  refine ⟨n, fun δ hδ => (badM_mono (div_le_div_of_nonneg_left hδ.le R0 hn)).trans ?_⟩
  obtain ⟨Z', g, hZ', cg, eg⟩ := S03S2.conf_core (show Bornology.IsBounded (points uW) from Metric.isBounded_ball) cφ gff_dirU
  have mL : Measurable fun k => mapCollection f.symm (P38.localCollection (onSphere V) (GG k)) :=
    (mapCollection_continuous _).measurable.comp
      ((P38.measurable_localCollection (P202.isOpen_onSphere V)).comp (meas_GG hU))
  have mZ : Measurable fun Z => restrictField pWin (Z' Z) := (meas_restP p_le_u).comp hZ'.2.1
  have e1 : dirP = dirU.map fun Z => restrictField pWin (Z' Z) := by
    rw [dirP]; conv_lhs => rw [← dir_law hZ']
    exact Measure.map_map (meas_restP p_le_u) hZ'.2.1
  set r := min (δ / R) 1 with hr
  have r0 : 0 < r := lt_min (div_pos hδ R0) one_pos
  have cφp : Conf φ pWin pWin := by
    refine ⟨cφ.diff.mono fun z hz => p_le_u hz, cφ.inj.mono fun z hz => p_le_u hz, fun z hz => P603.mem_p.2 ⟨?_, ?_⟩⟩
    · refine norm_pos_iff.2 fun h => (norm_pos_iff.1 (P603.mem_p.1 hz).1) ?_
      exact cφ.inj (p_le_u hz) (mem_uW.2 (by simp)) (h.trans φ0.symm)
    · exact mem_uW.1 (cφ.maps (p_le_u hz))
  unfold badM
  rw [e1, ← in_cell hU hb hF hV hR hf, Measure.map_prod_map _ _ mZ mL, outer_map (mZ.prodMap mL).aemeasurable]
  refine measure_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae eg] with x hx H
  have H1 : (restrictField pWin (Z' x.1), mapCollection f.symm (P38.localCollection (onSphere V) (GG x.2))) ∈
    Bad pWin (S43.disk r) := H
  have cgp : ContinuousOn (g x.1) (points pWin) := (cg x.1).mono fun z hz => p_le_u hz
  have e2 : chg 2 pWin φ (restrictField pWin x.1) =
      restrictField pWin (Z' x.1) + regular pWin (g x.1) + regular pWin (corr 2 φ) := by
    have hx' : S03F1.comp uW φ x.1 = Z' x.1 + regular uW (g x.1) := hx
    rw [S03S2.chg_eq 2 cφp, S03S2.comp_rest cφp p_le_u, ← S03S2.rest_reg p_le_u (S03S2.loc_cont (cg x.1)),
      ← S03S2.rest_add p_le_u, ← hx']
    congr 1
    exact (Lib.N21_2.restrictField_pullAdd p_le_u cφ.diff cφ.inj cφ.maps continuousOn_const x.1).symm
  have hs := bad_stable (disk_p (min_le_right (δ / R) 1))
  refine bad_push cφp f fp (by rw [hfz, φ0]) (fun z _ => hfz z) (disk_p (min_le_right (δ / R) 1)) ?_
    (hold_local (A := onSphere V) (GG x.2)) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ < r := mem_ball_zero_iff.1 hz
    refine ⟨φ z, mem_ball_zero_iff.2 ?_, (hfz z).symm⟩
    refine (hφR z (mem_uW.2 (hz1.trans_le (min_le_right _ _)))).trans_lt (lt_min ?_ ?_)
    · calc R * ‖z‖ < R * (δ / R) := mul_lt_mul_of_pos_left (hz1.trans_le (min_le_left _ _)) R0
        _ = δ := mul_div_cancel₀ δ R0.ne'
    · calc R * ‖z‖ < R * 1 := mul_lt_mul_of_pos_left (hz1.trans_le (min_le_right _ _)) R0
        _ < 1 := by linarith
  · rw [e2]
    exact (hs _ _ _ (cφp.corr_cont 2)).2 ((hs _ _ _ cgp).2 H1)

/-- The comparison for the conditional law of almost every first layer. -/
theorem fib_bound [IsFiniteMeasure PP] :
    ∀ᵐ h ∂mu, ∃ n, ∀ δ > 0, badM (δ / rr n) ≤ dirU.prod (P202.fibre uW PP (layer h)) (BadU δ) := by
  haveI := prob_PP hU
  have mg := meas_graph hU
  have ml := meas_layer hU
  have hcp := coup_PP hU
  have c1 := ae_of_ae_map mg.aemeasurable (P202.fibre_cell (P202.admissible_of_dirichlet (Or.inl disk_uW)) hcp)
  have c2 := ae_of_ae_map mg.aemeasurable hcp.2.2.1
  have c3 : ∀ᵐ h ∂mu, ∀ᵐ k ∂P202.fibre uW PP (layer h), layer k = layer h := P38.fibre_graph ml rfl
  have c4 := ae_fib ml (P38.s43_ae_restrict_cell_readout hU disk_uW 0)
  filter_upwards [c1, c2, c3, c4, P38.ae_hasPointChild hU.1 0 uW disk_uW 0, P38.ae_childClosureInside hU.1 disk_uW 0,
    P38.s43_layer_jordanChildren hU uW disk_uW 0] with h a1 a2 a3 a4 a5 a6 a7
  obtain ⟨i, hi⟩ := a5 (mem_uW.2 (by simp))
  have hi' : (0 : ℂ) ∈ points (cell uW (layer h) i) := hi
  have hI : CellIndex uW (layer h) i := by
    by_contra hn
    have : points (cell uW (layer h) i) = ∅ := by
      unfold cell; rw [if_neg hn]; exact interior_empty
    rw [this] at hi'; exact hi'
  have hst (k : Fld uW) : P38.nodeState uW 0 k [i] = (cell uW (layer k) i, (layer k).label i) := by
    simp only [P38.nodeState, P202.restrict_self]; rfl
  have hac (k : Fld uW) (hk : CellIndex uW (layer k) i) : P38.ActiveNode uW 0 k [i] := by
    have hn : P38.nodeLayer uW 0 k [] = layer k := by simp only [P38.nodeLayer, P38.nodeState, P202.restrict_self]; rfl
    refine ⟨trivial, ?_⟩
    show CellIndex uW (P38.nodeLayer uW 0 k []) i
    rw [hn]; exact hk
  refine cell_bound hU (P38.boundedDisk_cell disk_uW a2.1 a2.2.2.1 hI) (a1 i hI) (P202.cell_le' uW (layer h) i) ?_ (a7 i hI) hi' ?_
  · filter_upwards [a3, a4] with k b1 b2
    have := b2 [i] (hac k (by rw [b1]; exact hI))
    rw [hst, b1] at this
    exact this
  · have := a6 [] i (hac h hI)
    rw [hst] at this
    exact this

end CriticalFK.P724
