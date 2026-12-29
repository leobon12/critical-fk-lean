import CriticalFK.P548Unit
import CriticalFK.P548Index
import CriticalFK.P542Volume

/-! P548: one factor for all charts away from the marks, from a rigid ordinary extraction along a subsequence. The
profiles of the common extraction converge along the whole sequence, so no subsequence of it is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- The chart events of the mosaics settle on every surface. -/
def SurfacesSettle : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → P542.Settled x.primary

variable {Ω : Type} [MeasurableSpace Ω]

theorem profiles_restrict {y : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits y T) {r : ℕ → ℕ}
    (hr : StrictMono r) (g : ReadChart) :
    ∀ᵐ ω ∂y.primary.law, surfaceProfiles g (y.restrict r) (T.restrict r) ω = surfaceProfiles g y T ω := by
  filter_upwards [(hl g).2.2.2] with ω hω using P1600.surfaceProfiles_restrict hω hr

/-- The auxiliary field is drawn after the sample: almost sure statements about the sample are the same. -/
theorem ae_surfaceLaw (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) {κ : SurfaceKind} {y : RawSurfaceData Ω}
    (hy : IsSurface κ y) {p : Ω → Prop} : (∀ᵐ ω ∂y.primary.law, p ω) → ∀ᵐ s ∂surfaceLaw .marks y, p s.1 := by
  have hi := P545.fieldInputs hS hU
  intro h
  rw [← (hi κ Ω y hy .marks (by decide)).2.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem ae_of_surfaceLaw (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) {κ : SurfaceKind} {y : RawSurfaceData Ω}
    (hy : IsSurface κ y) {p : Ω → Prop} (h : ∀ᵐ s ∂surfaceLaw .marks y, p s.1) : ∀ᵐ ω ∂y.primary.law, p ω := by
  have hC := P513.FieldCompanionExtension_of hS hU
  have : IsMarkovKernel fieldCompanionKernel := hC.1
  have := (P589.surface_core κ y hy).1
  have hS' := P705.surfaceLaw_painted .marks y (P589.surface_core κ y hy).2.2.1
  rw [hS'] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with ω hω
  obtain ⟨_, h⟩ := hω.exists
  exact h

theorem readLaw_restrict (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) {κ : SurfaceKind} {y : RawSurfaceData Ω}
    (hy : IsSurface κ y) {T : CostUnits} (hl : HasSurfaceLimits y T) {r : ℕ → ℕ} (hr : StrictMono r) {Z : Type}
    [MeasurableSpace Z] (φ : PlaneField → Z) (K : Set ℂ) :
    readLaw φ K (y.restrict r) (T.restrict r) = readLaw φ K y T := by
  refine Measure.map_congr ?_
  change ∀ᵐ s ∂surfaceLaw .marks y, _
  filter_upwards [ae_surfaceLaw hS hU hy (profiles_restrict hl hr .marks)] with s hs
  refine Prod.ext rfl ?_
  change surfaceProf K (y.restrict r) (T.restrict r) s.1 = surfaceProf K y T s.1
  unfold surfaceProf
  rw [hs]

theorem unit_field {n : ℕ → ℕ} {y : RawSurfaceData Ω} (hy : IsUnitChartExtraction n y) :
    ∀ᵐ ω ∂y.primary.law, ∀ s : S10.WallSample, (inputFields .marks (fieldInput y (ω,s))).1 =
      ST2.localField 2 (gaugeTarget .marks (y.sphere ω).1).1.1 := by
  filter_upwards [hy.2.2.2.2.1] with ω hω s
  change shift (ST2.localField 2 (gaugeTarget .marks (y.sphere ω).1).1.1) (y.height ω) = _
  rw [hω, shift_zero']

theorem ordinary_prof (x : OrdinaryData Ω) (ξ : ℝ) (ω : Ω) :
    (fun n => ((ordinaryProfiles x ξ 0 ω).1 n,(ordinaryProfiles x ξ 0 ω).2 n)) =
      prof (ordinaryStages x ω) (fun j => x.unit j * S18.weight ξ 0) := rfl

/-- One factor for all charts away from the marks. -/
theorem rigid_of_ordinary (hset : SurfacesSettle) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hE : P705.BothColours) (h9 : S01.P2_9) (hcomp : OrdinarySurfaceCompanion) (hfam : SurfaceFamilyExists)
    (h26 : L7_26_actual) (h27 : L7_27_actual) (h87 : P8_7_actual) (h85 : P8_5_surface) (hP : P8_5)
    (hmeas : SpatialProfilesMeasurable) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hord : ∀ j : ℕ → ℕ, StrictMono j →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : OrdinaryExtractions Ω) (r : ℕ → ℕ) (a : ℝ≥0),
        StrictMono r ∧ z.val.index = j ∘ r ∧ z.val.unit = A ∘ j ∘ r ∧ lo ≤ a ∧ a ≤ hi ∧
          (z.val.comparison ξ D).Rigid a)
    {x : SpatialData Ω} (hx : IsCommonExtraction x) :
    ∃ c : ℝ≥0, lo ≤ c ∧ c ≤ hi * expo ξ (Real.log 2) ∧ LocallyRigid x ξ D c := by
  have hm := hmeas Ω x b (commonExtraction_early hx)
  obtain ⟨Ω', _, y, hy, hyl, -, hlaw⟩ := P534.repaired_null (hm.2.1.prodMk hm.2.2) hx.2.2.2.2.1.2
  have hyS : IsSurface (.unit x.index) y := hy
  obtain ⟨r₁, ρ, hr₁, hρ1, hρ2, hj, hlim⟩ := exists_sizes (n := x.index) hx.1.1.tendsto_atTop
  set j : ℕ → ℕ := fun k => S18.dyadicIndex (S03.B (x.index (r₁ k) + 1)) with hjdef
  obtain ⟨Ω₁, _, z, r₂, a, hr₂, hzi, hzu, ha1, ha2, hrig⟩ := hord j hj
  obtain ⟨Ω₂, _, y₁, r₃, w₁, hr₃, hy₁, hw₁, hid⟩ := hcomp (fun _ => Ω₁) (fun _ => z.val) ξ.val (fun _ => 0)
    fun _ => z.property.1
  obtain ⟨h1S, h1T, h1l, -⟩ := hy₁ 0
  obtain ⟨hsc, hs1, hid⟩ := hid 0
  set s₃ : ℕ → ℕ := r₁ ∘ r₂ ∘ r₃ with hs₃
  have hs₃m : StrictMono s₃ := hr₁.comp (hr₂.comp hr₃)
  set T := sizeUnits b x.index with hTdef
  have hTp : T.Positive := fun _ k => ⟨b_pos _, one_pos⟩
  have hTr : ∀ r : ℕ → ℕ, (T.restrict r).Positive := fun r _ k => ⟨b_pos _, one_pos⟩
  have hunits : ordinaryUnits z.val ξ.val 0 r₃ = T.restrict s₃ := by
    unfold ordinaryUnits CostUnits.restrict
    congr 1
    funext _ k
    change z.val.unit (r₃ k) * S18.weight ξ.val 0 = b (x.index (s₃ k))
    rw [hzu, S18.weight_zero, mul_one]
    rfl
  -- a surface of random size on the scales of x
  obtain ⟨Ω₃, _, -, x', r₄, hr₄, hx', hx's⟩ := hfam (fun _ => unitScale ∘ x.index ∘ s₃) (fun _ => T.restrict s₃) fun _ =>
    ⟨fun k => unitScale_pos _, (tendsto_atTop_mono (fun n => le_max_right _ _)
      (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))).comp (hx.1.1.tendsto_atTop.comp hs₃m.tendsto_atTop), hTr _⟩
  obtain ⟨h3S, h3T, h3l, -⟩ := hx' 0
  have h3s := (hx's 0).1
  have h1S' : IsSurface .free ((y₁ 0).restrict r₄) := P542.surface_restrict h1S (hset _ _ _ h1S) hr₄
  have h1l' : HasSurfaceLimits ((y₁ 0).restrict r₄) ((T.restrict s₃).restrict r₄) :=
    P542.surfaceLimits_restrict (hunits ▸ h1l) hr₄
  have hs₄ : StrictMono (s₃ ∘ r₄) := hs₃m.comp hr₄
  have hyS' : IsSurface (.unit (x.index ∘ (s₃ ∘ r₄))) (y.restrict (s₃ ∘ r₄)) :=
    P542.surface_restrict hyS (hset _ _ _ hyS) hs₄
  have hyl' : HasSurfaceLimits (y.restrict (s₃ ∘ r₄)) (T.restrict (s₃ ∘ r₄)) := P542.surfaceLimits_restrict hyl hs₄
  have hratio : Tendsto (fun k => (x' 0).primary.scale k / ((y₁ 0).restrict r₄).primary.scale k) atTop (𝓝 ρ) := by
    refine (hlim.comp ((hr₂.comp (hr₃.comp hr₄)).tendsto_atTop)).congr fun k => ?_
    have e1 : (x' 0).primary.scale k = unitScale (x.index (s₃ (r₄ k))) := congrFun h3s k
    have e2 : ((y₁ 0).restrict r₄).primary.scale k = (2 : ℝ) ^ j (r₂ (r₃ (r₄ k))) := by
      change (y₁ 0).primary.scale (r₄ k) = _
      rw [hsc]
      change (2 : ℝ) ^ ((z.val.index (r₃ (r₄ k)) : ℤ) - 0).toNat = _
      rw [sub_zero, Int.toNat_natCast, hzi]; rfl
    rw [e1, e2]; rfl
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hlog : 0 ≤ Real.log ρ := Real.log_nonneg hρ1
  have he1 : 1 ≤ expo ξ (Real.log ρ) := Real.one_le_exp (mul_nonneg (le_of_lt ξ.2) hlog)
  have he2 : expo ξ (Real.log ρ) ≤ expo ξ (Real.log 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_log hρ hρ2) (le_of_lt ξ.2))
  refine ⟨a * expo ξ (Real.log ρ), ha1.trans (le_mul_of_one_le_right bot_le he1), mul_le_mul' ha2 he2, fun q hq => ?_⟩
  -- one chart
  set K : Set ℂ := closure (q.1 : Set ℂ) with hKdef
  have hK : IsCompact K := hq.1
  have hOK : (q.1 : Set ℂ) ⊆ K := subset_closure
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let U : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hKU : K ⊆ (U : Set ℂ) := hR
  have hOU : q.1 ≤ U := hOK.trans hKU
  have hroom : LeavesRoom U := by
    refine ⟨(Metric.closedBall (0 : ℂ) R)ᶜ, Metric.isClosed_closedBall.isOpen_compl, ⟨((|R| + 1 : ℝ) : ℂ), ?_⟩, ?_⟩
    · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, not_le]
      have h1 := le_abs_self R
      have h2 := le_abs_self (|R| + 1)
      linarith
    · exact disjoint_left.2 fun v h1 h2 => h1 (Metric.ball_subset_closedBall h2)
  have hres : Measurable (restrictField q.1 : PlaneField → Fld q.1) := Lib.N2_3R.measurable_restrictField le_top
  have hx1 := z.property.1
  have : IsProbabilityMeasure z.val.law := hx1.2.1
  -- the readings of the ordinary maps lie in a Borel set
  have hzm : Measurable fun ω => (restrictField q.1 (z.val.field ω),P545.readK K (ordinaryProfiles z.val ξ.val 0 ω)) :=
    (hres.comp (P519.field_measurable z.val hx1.2.2.2.1 hx1.2.2.2.2.1)).prodMk
      ((P545.readK_measurable K).comp (P519.OrdinaryProfilesMeasurable_of Ω₁ z.val hx1 ξ.val 0))
  have hz1 : ∀ᵐ ω ∂z.val.law, (restrictField q.1 (z.val.field ω),P545.readK K (ordinaryProfiles z.val ξ.val 0 ω)) ∈
      rigidSet ξ D q.1 a := by
    filter_upwards [ordinary_reads h9 hD hx1 (hlo.trans_le ha1) hrig hq] with ω hω
    exact (reads_readK hOK _).2 hω
  have hn := rigidSet_null hD q.1 a (z.val.law.map fun ω =>
    (restrictField q.1 (z.val.field ω),P545.readK K (ordinaryProfiles z.val ξ.val 0 ω)))
  obtain ⟨B, hB, -, hBae⟩ := exists_borel hn ((ae_map_null hzm.aemeasurable hn).2 hz1)
  -- the chain of laws
  have c1 := free_ac hS hU hE h87 hx1 h1S hs1 h1T h1l hw₁ hid hK hres
  rw [hunits] at c1
  rw [← readLaw_restrict hS hU h1S (hunits ▸ h1l) hr₄] at c1
  have c2 := scale_ac hS hU hE h26 h1S' h3S h3T h1l' h3l hρ hratio hK hres
  let ψ : Fld U → Fld q.1 := fun u => shift (restrictField q.1 u) (Real.log ρ)
  have hψ : Measurable ψ := (Lib.N25_2.measurable_add_fld _).comp (Lib.N2_3R.measurable_restrictField hOU)
  have eψ : (fun h : PlaneField => ψ (restrictField U h)) = fun h => restrictField q.1 (shift h (Real.log ρ)) := by
    funext h
    simp only [ψ]
    rw [P02.restrictField_restrict hOU le_top, P02.restrictField_shift_general le_top]
  have c3 := unit_ac hS hU h27 h3S hyS' h3T h3l hyl' (h3s.trans hyS'.1.2.1.symm) hK hKU hroom hψ
  rw [eψ] at c3
  have c4 := (c3.trans (c2.trans c1)).ae_le hBae
  have e4 := readLaw_restrict hS hU hyS hyl hs₄ (fun h => restrictField q.1 (shift h (Real.log ρ))) K
  rw [show (T.restrict s₃).restrict r₄ = T.restrict (s₃ ∘ r₄) from rfl, e4] at c4
  -- back to samples
  have hi := P545.fieldInputs hS hU
  have hφ : Measurable fun h : PlaneField => restrictField q.1 (shift h (Real.log ρ)) :=
    hres.comp (Lib.N25_2.measurable_add_fld _)
  have c5 := ae_of_ae_map ((hφ.comp_aemeasurable (measurable_fst.comp_aemeasurable
    (inputFields_meas.comp_aemeasurable (fieldInput_aem hi hyS).2))).prodMk
      ((surfaceProf_measurable K hyl).comp measurable_fst).aemeasurable) c4
  have c6 : ∀ᵐ ω ∂y.primary.law, Reads q.1 (a * expo ξ (Real.log ρ)) (S02.localMetric ξ D q.1 (restrictField q.1
      (ST2.localField 2 (gaugeTarget .marks (y.sphere ω).1).1.1))) (surfaceProf K y T ω) := by
    refine ae_of_surfaceLaw hS hU hyS ?_
    filter_upwards [c5, ae_surfaceLaw hS hU hyS (unit_field hy)] with s h1 h2
    refine reads_shift hD ?_
    have h3 := hB h1
    change Reads q.1 a (S02.localMetric ξ D q.1 (restrictField q.1 (shift (inputFields .marks (fieldInput y s)).1
      (Real.log ρ)))) _ at h3
    rwa [show (inputFields .marks (fieldInput y s)).1 = _ from h2 s.2, P02.restrictField_shift_general le_top] at h3
  exact spatial_rigid h9 hP hD hx hq
    (spatial_of_unit h85 hD hx hy hyl hlaw (hm.2.1.prodMk hm.2.2) hOK c6)

end CriticalFK.P548
