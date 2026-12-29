import CriticalFK.P616Area
import CriticalFK.P616Path
import CriticalFK.P605Radial
import MoT.S05M6

/-! P934, 1: measure theory for `P616.Gap1`. The sample space `Smp` of the disk with the lateral field written by the field of the plane; the map `cen` to
the sphere in the chart of the maximum preserves the measure; sets of samples with height in `[-m, m]`; tightness. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P934
open MoT MoT.S03F1 CriticalFK.S49 P616

/-! ## Tightness -/

theorem tight_set {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {A : ℕ → Set α} (hA : ∀ n, NullMeasurableSet (A n) μ)
    (anti : Antitone A) (h : ∀ᵐ x ∂μ, ∃ n, x ∉ A n) {η : ℝ≥0∞} (hη : 0 < η) : ∃ N, ∀ n ≥ N, μ (A n) ≤ η := by
  have h1 := tendsto_measure_iInter_atTop hA anti ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    exact fun ⟨n, hn⟩ => hn (mem_iInter.1 hx n)
  rw [h0] at h1
  exact eventually_atTop.1 (h1.eventually (Iic_mem_nhds hη))

theorem tight {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) {η : ℝ≥0∞} (hη : 0 < η) (c : ℝ) :
    ∃ J ≥ c, μ {x | J ≤ f x} ≤ η := by
  obtain ⟨N, hN⟩ := tight_set (A := fun n : ℕ => {x | (n : ℝ) ≤ f x}) (fun n => nullMeasurableSet_le aemeasurable_const hf)
    (fun n k hnk x (hx : (k : ℝ) ≤ f x) => (Nat.cast_le.2 hnk).trans hx)
    (Eventually.of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt (f x)
      exact ⟨n, not_le.2 hn⟩) hη
  refine ⟨max N c, le_max_right _ _, (measure_mono fun x hx => ?_).trans (hN N le_rfl)⟩
  exact (le_max_left (N : ℝ) c).trans (show max (N : ℝ) c ≤ f x from hx)

/-! ## Products -/

section
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

theorem map_left {μ : Measure A} {ν : Measure C} [SFinite μ] [SFinite ν] {f : A → B} (hf : AEMeasurable f μ) :
    AEMeasurable (Prod.map f (id : C → C)) (μ.prod ν) ∧ (μ.prod ν).map (Prod.map f id) = (μ.map f).prod ν := by
  have h : Prod.map f (id : C → C) =ᵐ[μ.prod ν] Prod.map (hf.mk f) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk] with p hp
    exact Prod.ext hp rfl
  refine ⟨⟨_, hf.measurable_mk.prodMap measurable_id, h⟩, ?_⟩
  rw [Measure.map_congr h, Measure.map_congr hf.ae_eq_mk, ← Measure.map_prod_map _ _ hf.measurable_mk measurable_id, Measure.map_id]

theorem map_right {μ : Measure A} {ν : Measure C} [SFinite μ] [SFinite ν] {f : A → B} (hf : AEMeasurable f μ) :
    AEMeasurable (Prod.map (id : C → C) f) (ν.prod μ) ∧ (ν.prod μ).map (Prod.map id f) = ν.prod (μ.map f) := by
  have h : Prod.map (id : C → C) f =ᵐ[ν.prod μ] Prod.map id (hf.mk f) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf.ae_eq_mk] with p hp
    exact Prod.ext rfl hp
  refine ⟨⟨_, measurable_id.prodMap hf.measurable_mk, h⟩, ?_⟩
  rw [Measure.map_congr h, Measure.map_congr hf.ae_eq_mk, ← Measure.map_prod_map _ _ measurable_id hf.measurable_mk, Measure.map_id]

theorem assoc_mp (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : A × B × C => ((x.1, x.2.1), x.2.2)) (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc

theorem move1 (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D) [SFinite μ] [SFinite ν] [IsProbabilityMeasure ρ] [SFinite σ] :
    MeasurePreserving (fun x : A × (B × C) × D => ((x.1, x.2.2), x.2.1.1)) (μ.prod ((ν.prod ρ).prod σ)) ((μ.prod σ).prod ν) := by
  have a1 : MeasurePreserving (fun q : (B × C) × D => (q.2, q.1.1)) ((ν.prod ρ).prod σ) (σ.prod ν) :=
    Measure.measurePreserving_swap.comp ((measurePreserving_fst (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  exact (assoc_mp μ σ ν).comp ((MeasurePreserving.id μ).prod a1)

theorem move2 (μ : Measure A) (ν : Measure B) (σ : Measure D) [SFinite μ] [SFinite ν] [SFinite σ] :
    MeasurePreserving (fun p : (A × D) × B => ((p.1.1, p.2), p.1.2)) ((μ.prod σ).prod ν) ((μ.prod ν).prod σ) :=
  (assoc_mp μ ν σ).comp (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc μ σ ν))

theorem move (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D) [SFinite μ] [SFinite ν] [IsProbabilityMeasure ρ] [SFinite σ]
    {T : A × D → B → B} (hT : Measurable (Function.uncurry T)) (h : ∀ a, ν.map (T a) = ν) :
    MeasurePreserving (fun x : A × (B × C) × D => ((x.1, T (x.1, x.2.2) x.2.1.1), x.2.2)) (μ.prod ((ν.prod ρ).prod σ)) ((μ.prod ν).prod σ) :=
  (move2 μ ν σ).comp (((MeasurePreserving.id (μ.prod σ)).skew_product hT (Eventually.of_forall h)).comp (move1 μ ν ρ σ))
end

/-! ## The sample space -/

abbrev Smp := Paths × LatSample × ℝ
def half : Measure ℝ := volume.restrict (Ioi 0)
instance : SFinite half := by unfold half; infer_instance
def smp : Measure Smp := pathLaw.prod (latLaw.prod half)
instance : SFinite smp := by unfold smp; infer_instance
def gauss : Measure PlaneField := gaussField ⊤ latC
instance : IsProbabilityMeasure gauss := S01.instIsProbabilityMeasurePlaneFieldLateralLaw

/-- The sample of the disk. -/
def toPolar (x : Smp) : PolarSample := (x.1, latSum x.2.1, x.2.2)

theorem toPolar_mp : AEMeasurable toPolar smp ∧ smp.map toPolar = polarLaw := by
  obtain ⟨h1, h2⟩ := map_left (ν := half) latSum_meas
  obtain ⟨h3, h4⟩ := map_right (ν := pathLaw) h1
  refine ⟨h3, h4.trans ?_⟩
  rw [h2, halfLat_eq]
  rfl

/-! ## The sphere of a disk -/

theorem dilY_joint : Measurable fun p : PlaneField × ℝ => dilY p.2 p.1 := by
  have h := MoT.S05M6.measurable_chg_family (Ω := ℝ) 0 (U := ⊤) (V := ⊤) (F := dil) conf_top fun z _ => by unfold dil; fun_prop
  have e : (fun p : PlaneField × ℝ => dilY p.2 p.1) = fun q => chg 0 ⊤ (dil q.2) q.1 := by
    funext q
    have h0 : corr 0 (dil q.2) = fun _ => 0 := by funext z; simp [corr, Q, QuantumZipper.Qc]
    unfold chg dilY S03F1.comp
    rw [h0]
  rw [e]; exact h

section
attribute [local irreducible] dilY lastTime

theorem dilY_paths : Measurable fun p : (Paths × ℝ) × PlaneField => dilY (lastTime p.1.1 p.1.2) p.2 := by
  have h1 : Measurable fun p : (Paths × ℝ) × PlaneField => lastTime p.1.1 p.1.2 :=
    Measurable.comp (g := fun q : Paths × ℝ => lastTime q.1 q.2) P605.measurable_lastTime measurable_fst
  have h2 : Measurable fun p : (Paths × ℝ) × PlaneField => ((p.2, lastTime p.1.1 p.1.2) : PlaneField × ℝ) := measurable_snd.prodMk h1
  exact Measurable.comp (g := fun q : PlaneField × ℝ => dilY q.2 q.1) dilY_joint h2
end

/-- Paths, lateral field in the chart of the maximum, height above the circle. -/
def cen (x : Smp) : (Paths × PlaneField) × ℝ := ((x.1, dilY (lastTime x.1 x.2.2) x.2.1.1), x.2.2)

theorem cen_mp : MeasurePreserving cen smp ((pathLaw.prod gauss).prod half) := by
  have h : ∀ a : Paths × ℝ, gauss.map (dilY (lastTime a.1 a.2)) = gauss := fun a => (dilY_law _).map_eq
  exact move pathLaw gauss (iidGauss Mode) half (T := fun a Y => dilY (lastTime a.1 a.2) Y) dilY_paths h

/-- An event of the sphere, with `M` in a fixed interval. -/
theorem cen_le (A : Set (Paths × PlaneField)) (a b : ℝ) :
    smp {x | (cen x).1 ∈ A ∧ x.2.2 ∈ Icc a b} ≤ (pathLaw.prod gauss) A * ENNReal.ofReal (b - a) := by
  have h : smp (cen ⁻¹' (toMeasurable (pathLaw.prod gauss) A ×ˢ Icc a b)) = _ :=
    cen_mp.measure_preimage ((measurableSet_toMeasurable _ _).prod measurableSet_Icc).nullMeasurableSet
  rw [Measure.prod_prod, measure_toMeasurable] at h
  refine (measure_mono fun x hx => ?_).trans (h.le.trans ?_)
  · exact ⟨subset_toMeasurable _ _ hx.1, hx.2⟩
  · gcongr
    exact (Measure.restrict_apply_le _ _).trans Real.volume_Icc.le

/-- An event of the paths and the lateral field, with height in `[-m, m]`. -/
theorem slab_le (A : Set (Paths × LatSample)) {e : LatSample → ℝ} (he : AEMeasurable e latLaw) (m : ℝ) :
    smp {x | (x.1, x.2.1) ∈ A ∧ |e x.2.1 + x.2.2| ≤ m} ≤ (pathLaw.prod latLaw) A * ENNReal.ofReal (2 * m) := by
  obtain ⟨f, mf, hf⟩ := he
  set B := toMeasurable (pathLaw.prod latLaw) A
  have mB : MeasurableSet B := measurableSet_toMeasurable _ _
  let D : Set ((Paths × LatSample) × ℝ) := {p | p.1 ∈ B ∧ |f p.1.2 + p.2| ≤ m}
  have mD : MeasurableSet D :=
    (measurable_fst mB).inter (measurableSet_le ((mf.comp measurable_fst.snd).add measurable_snd).abs measurable_const)
  have h1 : MeasurePreserving (fun x : Smp => ((x.1, x.2.1), x.2.2)) smp ((pathLaw.prod latLaw).prod half) :=
    assoc_mp _ _ _
  have hq : ∀ᵐ x ∂smp, e x.2.1 = f x.2.1 := by
    have : Measure.QuasiMeasurePreserving (fun x : Smp => x.2.1) smp latLaw :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
    exact this.ae hf
  calc _ ≤ smp ((fun x : Smp => ((x.1, x.2.1), x.2.2)) ⁻¹' D) := by
        refine measure_mono_ae (hq.mono fun x hx h => ?_)
        exact ⟨subset_toMeasurable _ _ h.1, by show |f x.2.1 + x.2.2| ≤ m; rw [← hx]; exact h.2⟩
    _ = ((pathLaw.prod latLaw).prod half) D := h1.measure_preimage mD.nullMeasurableSet
    _ = ∫⁻ p, half (Prod.mk p ⁻¹' D) ∂(pathLaw.prod latLaw) := Measure.prod_apply mD
    _ ≤ ∫⁻ p, B.indicator (fun _ => ENNReal.ofReal (2 * m)) p ∂(pathLaw.prod latLaw) := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ B
        · rw [indicator_of_mem hp]
          refine (Measure.restrict_apply_le _ _).trans ((measure_mono fun t ht => ?_).trans
            (Real.volume_Icc (a := -m - f p.2) (b := m - f p.2)).le |>.trans (ENNReal.ofReal_le_ofReal (by linarith)))
          have := abs_le.1 ht.2
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · have : Prod.mk p ⁻¹' D = ∅ := eq_empty_of_forall_notMem fun t ht => hp ht.1
          rw [this, measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator_const mB, measure_toMeasurable, mul_comm]

/-- Forget the paths and `M`. -/
theorem ae_lat {P : LatSample → Prop} (h : ∀ᵐ x ∂smp, P x.2.1) : ∀ᵐ q ∂latLaw, P q := by
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have : NeBot (ae half) := ae_neBot.2 (by
    unfold half; rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  exact (Measure.ae_ae_of_ae_prod hw).mono fun q hq => hq.exists.choose_spec

theorem lat_ae {P : LatSample → Prop} (h : ∀ᵐ q ∂latLaw, P q) : ∀ᵐ x ∂smp, P x.2.1 :=
  (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd (μ := pathLaw) (ν := latLaw.prod half))).ae h
theorem path_ae {P : Paths → Prop} (h : ∀ᵐ w ∂pathLaw, P w) : ∀ᵐ x ∂smp, P x.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := pathLaw) (ν := latLaw.prod half)).ae h

end CriticalFK.P934
