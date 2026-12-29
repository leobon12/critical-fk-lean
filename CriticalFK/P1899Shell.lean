import CriticalFK.P1899Defs
import CriticalFK.P1602Moved
import CriticalFK.P1622Balls

/-! P1899: `P1602.shell_moved` with standard Borel sample spaces (`P1622.StandardBlocks`). The proof is the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1899
open I01 P557 P701
open CriticalFK.P1602 hiding shell_moved ShellClause

theorem shell_moved (hc : P1622.StandardBlocks) (he : P1622.TwinEntries) (hm : P1622.TwinKernels) (hi : FieldInputMeasurable)
    {Φ : UnitReading} (hΦ : IsProfileReading Φ) (hΦ₁ : P1625.IsMovedReading Φ) {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {x₀ : RawSurfaceData Ω₀} {x y : RawSurfaceData Ω} {T : CostUnits} (hx : IsSurface .free x) (hy : IsSurface .free y)
    (hT : T.Positive) (lx : HasSurfaceLimits x T) (ly : HasSurfaceLimits y T) (s1 : SameInput x₀ x)
    (s2 : SameInput x₀ y) {i : ℕ} (hs : ∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i)
    [IsFiniteMeasure (surfaceLaw .marks x)] [IsFiniteMeasure (surfaceLaw .marks y)] {k k₀ : Kernel FieldInput Seeds}
    {c : S15.GridCode} (hcl : StandardClause x₀ k k₀ c i) (hlab : (ringAt c).label = i) :
    ∃ Θ : Measure ((FieldInput × FieldInput) × Seeds),
      (fieldInputLaw .marks x₀ ⊗ₘ k) ≪ Θ.map (fun r => (r.1.1,r.2)) ∧
      Θ.map (fun r => (r.1.2,r.2)) ≪ fieldInputLaw .marks x₀ ⊗ₘ k₀ ∧
      Θ.map (fun r => r.1.1) ≪ fieldInputLaw .marks x ∧ Θ.map (fun r => r.1.2) ≪ fieldInputLaw .marks y ∧
      ∀ᵐ r ∂Θ, (onRed r.1.1 → onRed r.1.2) ∧ protoPair (inputFields .marks r.1.2) = shellPair c (inputFields .marks r.1.1) ∧
        condDistrib (fun s : Ω × S10.WallSample => restrictProfiles protoBand (surfaceProfiles .marks y T s.1))
            (fieldInput y) (surfaceLaw .marks y) r.1.2 =
          condDistrib (fun s : Ω × S10.WallSample => movedProfiles (shellShift c) ((ringAt c).radius : ℂ) protoBand
            (surfaceProfiles .marks x T s.1)) (fieldInput x) (surfaceLaw .marks x) r.1.1 := by
  set z := shellShift c
  set a : ℂ := ((ringAt c).radius : ℂ) with ha'
  have hr := radius_pos c
  have ha : a ≠ 0 := by rw [ha']; exact_mod_cast hr.ne'
  obtain ⟨r, Ω₁, Ω₂, _, _, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
    hc .free .free Ω Ω x y T Φ hx hy hT lx ly hΦ
  have fx := input_congr hi hx bx.1 lx bx.2.2.1 ex
  have fy := input_congr hi hy by'.1 ly by'.2.2.1 ey
  have ix := (P589.surface_core _ x' bx.1).1
  have iy := (P589.surface_core _ y' by'.1).1
  have jx := (hi _ _ x' bx.1 .marks (by decide)).1
  have jy := (hi _ _ y' by'.1 .marks (by decide)).1
  have kx := cond_congr hi hx bx.1 lx bx.2.2.1 ex (movedProfiles_measurable z a protoBand)
  have ky := cond_congr hi hy by'.1 ly by'.2.2.1 ey (P704.restrictProfiles_measurable protoBand)
  have fst_eq {Ω₃ : Type} [MeasurableSpace Ω₃] {u : RawSurfaceData Ω} {u' : RawSurfaceData Ω₃} {U U' : CostUnits}
      (hu : IsSurface .free u) (hu' : IsSurface .free u') (hl : HasSurfaceLimits u U) (hl' : HasSurfaceLimits u' U')
      (e : u'.primary.law.map (inputProfiles u' U') = u.primary.law.map (inputProfiles u U)) : SameInput u u' := by
    have h := congrArg (Measure.map Prod.fst) e
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (inputProfiles_aem hu' hl'),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (inputProfiles_aem hu hl)] at h
  have t1 : SameInput x₀ x' := (fst_eq hx bx.1 lx bx.2.2.1 ex).trans s1
  have t2 : SameInput x₀ y' := (fst_eq hy by'.1 ly by'.2.2.1 ey).trans s2
  have hs' : ∀ j, y'.primary.scale j = x'.primary.scale j / 2 ^ i := fun j => by rw [sx, sy]; exact hs _
  have hscale : Tendsto x'.primary.scale atTop atTop := bx.1.1.1.1.1
  have ht : (0:ℝ) < (2 ^ i)⁻¹ := by positivity
  have hr' : Tendsto (fun j => y'.primary.scale j / x'.primary.scale j) atTop (𝓝 ((2:ℝ) ^ i)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually_gt_atTop 0] with j hj
    rw [hs' j]; field_simp
  obtain ⟨Λ, hΛ, l1, l2, cov, ac, hae⟩ := hcl Ω₁ Ω₂ x' y' _ _ _ _ L N bx by' t1 t2 hs'
  have hX := (hi _ _ x' bx.1 .marks (by decide)).2.2.1
  have hY := (hi _ _ y' by'.1 .marks (by decide)).2.2.1
  have q1 : Measure.QuasiMeasurePreserving (fun q : (Pt Ω₁ × Pt Ω₂) × Seeds => q.1.1.1) Λ (surfaceLaw .marks x') := by
    refine ⟨measurable_fst.fst.fst, ?_⟩
    have := (l1.map (measurable_fst (α := Ω₁ × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x')
    rwa [Measure.map_map measurable_fst measurable_fst.fst] at this
  have q2 : Measure.QuasiMeasurePreserving (fun q : (Pt Ω₁ × Pt Ω₂) × Seeds => q.1.2.1) Λ (surfaceLaw .marks y') := by
    refine ⟨measurable_fst.snd.fst, ?_⟩
    have := (l2.map (measurable_fst (α := Ω₂ × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y')
    rwa [Measure.map_map measurable_fst measurable_fst.snd] at this
  have a1 : AEMeasurable (fun q : (Pt Ω₁ × Pt Ω₂) × Seeds => ptInput x' q.1.1) Λ := hX.comp_quasiMeasurePreserving q1
  have a2 : AEMeasurable (fun q : (Pt Ω₁ × Pt Ω₂) × Seeds => ptInput y' q.1.2) Λ := hY.comp_quasiMeasurePreserving q2
  have am : AEMeasurable (fun q : (Pt Ω₁ × Pt Ω₂) × Seeds => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2)) Λ :=
    (a1.prodMk a2).prodMk measurable_snd.aemeasurable
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have e1 : (Λ.map fun q => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2)).map (fun r => (r.1.1,r.2)) =
      Λ.map (fun r => (ptInput x' r.1.1,r.2)) := AEMeasurable.map_map_of_aemeasurable (by fun_prop) am
  have e2 : (Λ.map fun q => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2)).map (fun r => (r.1.2,r.2)) =
      Λ.map (fun r => (ptInput y' r.1.2,r.2)) := AEMeasurable.map_map_of_aemeasurable (by fun_prop) am
  have e3 : (Λ.map fun q => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2)).map (fun r => r.1.1) =
      Λ.map (fun r => ptInput x' r.1.1) := AEMeasurable.map_map_of_aemeasurable (by fun_prop) am
  have e4 : (Λ.map fun q => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2)).map (fun r => r.1.2) =
      Λ.map (fun r => ptInput y' r.1.2) := AEMeasurable.map_map_of_aemeasurable (by fun_prop) am
  refine ⟨Λ.map fun q => ((ptInput x' q.1.1,ptInput y' q.1.2),q.2), by rw [e1]; exact cov, by rw [e2]; exact ac,
    ?_, ?_, ?_⟩
  · rw [e3, ← fx]
    have := map_ac q1.absolutelyContinuous hX
    rwa [AEMeasurable.map_map_of_aemeasurable (hX.mono_ac q1.absolutelyContinuous) q1.measurable.aemeasurable] at this
  · rw [e4, ← fy]
    have := map_ac q2.absolutelyContinuous hY
    rwa [AEMeasurable.map_map_of_aemeasurable (hY.mono_ac q2.absolutelyContinuous) q2.measurable.aemeasurable] at this
  have iS : StandardBorelSpace (S15.LocalPair ringWindow) := P589.localPair_standardBorel ringWindow
  have hker_meas : MeasurableSet {r : (FieldInput × FieldInput) × Seeds |
      condDistrib (fun s : Ω × S10.WallSample => restrictProfiles protoBand (surfaceProfiles .marks y T s.1))
            (fieldInput y) (surfaceLaw .marks y) r.1.2 =
          condDistrib (fun s : Ω × S10.WallSample => movedProfiles z a protoBand
            (surfaceProfiles .marks x T s.1)) (fieldInput x) (surfaceLaw .marks x) r.1.1} :=
    (measurable_swap.comp measurable_fst) (kernel_eq_measurable
      (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles protoBand (surfaceProfiles .marks y T s.1))
            (fieldInput y) (surfaceLaw .marks y))
      (condDistrib (fun s : Ω × S10.WallSample => movedProfiles z a protoBand
            (surfaceProfiles .marks x T s.1)) (fieldInput x) (surfaceLaw .marks x)))
  have hred : MeasurableSet {r : (FieldInput × FieldInput) × Seeds | onRed r.1.1 → onRed r.1.2} := by
    have h1 : MeasurableSet {r : (FieldInput × FieldInput) × Seeds | onRed r.1.1} := measurable_fst.fst onRed_measurable
    have h2 : MeasurableSet {r : (FieldInput × FieldInput) × Seeds | onRed r.1.2} := measurable_fst.snd onRed_measurable
    exact h1.imp h2
  refine (ae_map_iff am (hred.inter ((measurableSet_eq_fun ((protoPair_measurable.comp hF).comp measurable_fst.snd)
    (((shellPair_measurable c hr).comp hF).comp measurable_fst.fst)).inter hker_meas))).2 ?_
  let ch : (Pt Ω₁ × Pt Ω₂) × Seeds → (Ω₁ × MosaicMarks) × (Ω₂ × MosaicMarks) := fun q => (ptChart q.1.1,ptChart q.1.2)
  have hch : Measurable ch := (ptChart_measurable.comp measurable_fst.fst).prodMk (ptChart_measurable.comp measurable_fst.snd)
  have c1 : Λ.map (fun q => (ch q).1) ≪ x'.primary.law.prod mosaicMarkLaw := by
    rw [← ptLaw_chart hi bx.1]
    have := l1.map (ptChart_measurable (Ω := Ω₁))
    rwa [Measure.map_map ptChart_measurable measurable_fst.fst] at this
  have c2 : Λ.map (fun q => (ch q).2) ≪ y'.primary.law.prod mosaicMarkLaw := by
    rw [← ptLaw_chart hi by'.1]
    have := l2.map (ptChart_measurable (Ω := Ω₂))
    rwa [Measure.map_map ptChart_measurable measurable_fst.snd] at this
  have hlog : -Real.log ((2:ℝ) ^ i)⁻¹ = i * Real.log 2 := by rw [Real.log_inv, neg_neg, Real.log_pow]
  have hloc : ∀ᵐ q ∂Λ, restrictField protoWindow (realMarks y' (ch q).2.1) = restrictField protoWindow
      (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) (realMarks x' (ch q).1.1))
        (2 * Real.log ‖a‖ + -Real.log ((2:ℝ) ^ i)⁻¹)) := by
    rw [hlog]
    exact hae.mono fun q h => congrArg Prod.fst h.1
  have hent := he _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N _ bx by' ht hr' z a protoBand protoWindow ha protoBand_compact
    protoBand_sub ((Pt Ω₁ × Pt Ω₂) × Seeds) Λ ch hΛ hch c1 c2 hloc
  have hker := ae_of_ae_map hch.aemeasurable (hm _ _ Ω₁ Ω₂ x' y' Φ (T.restrict r) L N _ hΦ hΦ₁ bx by' ht hr' z a protoBand
    protoWindow ha protoBand_compact protoBand_sub (Λ.map ch)
    ((Measure.isProbabilityMeasure_map_iff hch.aemeasurable).2 hΛ)
    (by rw [Measure.map_map measurable_fst hch]; exact c1) (by rw [Measure.map_map measurable_snd hch]; exact c2))
  have ux := q1.ae (P704.given_fieldInput hi bx.1 (g := .marks) (by decide)
    ((movedProfiles_measurable z a protoBand).comp (bx.2.2.1 .marks).2.1))
  have uy := q2.ae (P704.given_fieldInput hi by'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable protoBand).comp (by'.2.2.1 .marks).2.1))
  filter_upwards [hae, hent, hker, ux, uy] with q h0 h1 h2 h3 h4
  obtain ⟨h5, h6, c', b, hN, hp, hn⟩ := h0
  have hp' := P1622.TwinPieces.of_same hN hp
  refine ⟨h6, shell_of_local c hlab h5, ?_⟩
  have kx' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput x' q.1.1)) kx
  have ky' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput y' q.1.2)) ky
  exact ky'.trans (h4.trans ((h2 ⟨⟨c',b⟩, ⟨c',b⟩, hp', h1 ⟨c',b⟩ ⟨c',b⟩ hp' hn⟩).trans (h3.symm.trans kx'.symm)))

end CriticalFK.P1899
