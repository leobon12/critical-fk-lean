import CriticalFK.P2083Colour
import CriticalFK.P1889Blue
import CriticalFK.P1992
import CriticalFK.P1853Seen

/-! P2083, part 4: the joint law of (what the chart `marks` shows, J, J') (`stand_seen`), and the null sets of what the chart shows (`seen_below`, `seen_above`).
`Fit J J' n`: number n is a wall of J' of the first kind, and its blue side is the same in J and in J' (`fit_ae`: true for the central wall). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10 I01 P705 P1622 K13
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

/-- Wall number n of J'. -/
def wallAt (J' : AuxiliaryField) (n : ℕ) : S10.Wall := selectedWall (S11.comparisonWalls J') n
def IsFirst (J' : AuxiliaryField) (n : ℕ) : Prop := (S11.comparisonWalls J' n).isSome ∧ WallParity false (wallAt J' n)
def Fit (J J' : AuxiliaryField) (n : ℕ) : Prop := IsFirst J' n ∧ (blue (wallAt J' n).loop pole J ↔ blue (wallAt J' n).loop pole J')

theorem wallAt_measurable (h6 : S10.P6_1) (n : ℕ) : Measurable fun J' => wallAt J' n := (P203.measurable_selectedWall n).comp (P223.measurable_comparisonWalls h6.2.1)

theorem isFirst_measurable (h6 : S10.P6_1) (n : ℕ) : MeasurableSet {J' | IsFirst J' n} := by
  have h1 : MeasurableSet {J' : AuxiliaryField | (S11.comparisonWalls J' n).isSome} := (P223.measurable_comparisonWalls h6.2.1) (P203.measurableSet_wallSlot n)
  have h2 : MeasurableSet {W : S10.Wall | WallParity false W} := P209.measurable_level (MeasurableSet.of_discrete (s := {k : ℤ | k % 2 = if false = true then 0 else 1}))
  exact h1.inter ((wallAt_measurable h6 n) h2)

theorem fit_measurable (h6 : S10.P6_1) (n : ℕ) : MeasurableSet {t : AuxiliaryField × AuxiliaryField | Fit t.1 t.2 n} := by
  have hl : Measurable fun t : AuxiliaryField × AuxiliaryField => (wallAt t.2 n).loop := P209.measurable_loop.comp ((wallAt_measurable h6 n).comp measurable_snd)
  have h1 := (blue_measurable h6).preimage (f := fun t : AuxiliaryField × AuxiliaryField => (((wallAt t.2 n).loop,(pole : ST1.Sphere)),t.1)) ((hl.prodMk measurable_const).prodMk measurable_fst)
  have h2 := (blue_measurable h6).preimage (f := fun t : AuxiliaryField × AuxiliaryField => (((wallAt t.2 n).loop,(pole : ST1.Sphere)),t.2)) ((hl.prodMk measurable_const).prodMk measurable_snd)
  exact ((isFirst_measurable h6 n).preimage measurable_snd).inter (h1.iff h2)

theorem first_iff {J' : AuxiliaryField} {n : ℕ} {W : S10.Wall} (h : S11.comparisonWalls J' n = some W) : wallAt J' n = W := by unfold wallAt selectedWall; rw [h]; rfl

/-- The wall is a wall of the first system. -/
theorem first_occurs {J' : AuxiliaryField} (hJ : P209.Nice J') {n : ℕ} (h : IsFirst J' n) : Occurs (walls false J') (wallAt J' n) ∧ n % 2 = 1 ∧ walls false J' (n / 2) = some (wallAt J' n) := by
  obtain ⟨W,hW⟩ := Option.isSome_iff_exists.1 h.1
  have e := first_iff hW
  have h2 := h.2
  rw [e] at h2 ⊢
  obtain ⟨a,b⟩ := P223.comparison_parity hJ.valid hW h2
  exact ⟨⟨_,a⟩,b,a⟩

/-- One number for one loop. -/
theorem first_unique {J' : AuxiliaryField} (hJ : P209.Nice J') {n m : ℕ} (h : IsFirst J' n) (h' : IsFirst J' m) (e : (wallAt J' n).loop = (wallAt J' m).loop) : n = m := by
  obtain ⟨-,a,b⟩ := first_occurs hJ h
  obtain ⟨-,c,d⟩ := first_occurs hJ h'
  have := (hJ.valid false).2.1 _ _ _ _ b d e
  omega

/-- Every wall of the first system has a number. -/
theorem first_of {J' : AuxiliaryField} (hJ : P209.Nice J') {W : S10.Wall} (h : Occurs (walls false J') W) : ∃ n, IsFirst J' n ∧ wallAt J' n = W := by
  obtain ⟨k,hk⟩ := h
  have h1 : S11.comparisonWalls J' (2 * k + 1) = some W := by
    unfold S11.comparisonWalls
    rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, hk]
  have e := first_iff h1
  exact ⟨2 * k + 1,⟨by rw [h1]; rfl,by rw [e]; exact ((hJ.valid false).1 W ⟨k,hk⟩).2.1⟩,e⟩

/-- The walls are the loops. -/
theorem wall_occurrence {J : AuxiliaryField} (hJ : P209.Nice J) {W : S10.Wall} (hW : Occurs (walls false J) W) : ∃ i : Occurrence (loopsOf J), occurrenceLoop i = W.loop := by
  obtain ⟨n,hn⟩ := hW
  have hv := (hJ.valid false).1 W ⟨n,hn⟩
  have hd : 0 < W.loop.diameter := Metric.diam_pos (P209.simple_trace_nontrivial hv.1.1) (P170.trace_isClosed _).isCompact.isBounded
  have h6 : 0 < (loopsOf J).multiplicity ⟨W.loop,hd⟩ := by
    have h7 := P203.valid_enumerates_unmarked (hJ.valid false) ⟨W.loop,hd⟩
    have h8 : 0 < ({n | ∃ W', walls false J n = some W' ∧ W'.loop = W.loop} : Set ℕ).encard := encard_pos.2 ⟨n,W,hn,rfl⟩
    rw [← h7] at h8
    exact_mod_cast h8
  exact ⟨⟨(⟨W.loop,hd⟩,0),h6⟩,rfl⟩

theorem occurrence_wall {J : AuxiliaryField} (hJ : P209.Nice J) (i : Occurrence (loopsOf J)) : ∃ W, Occurs (walls false J) W ∧ W.loop = occurrenceLoop i :=
  P706.occurrence_wall (P203.valid_enumerates_unmarked (hJ.valid false)) i

theorem wall_transfer {J J' : AuxiliaryField} (hJ : P209.Nice J) (hJ' : P209.Nice J') (e : loopsOf J = loopsOf J') {W : S10.Wall} (h : Occurs (walls false J') W) : ∃ W', Occurs (walls false J) W' ∧ W'.loop = W.loop := by
  obtain ⟨i,hi⟩ := wall_occurrence hJ' h
  have key : ∀ (Γ : LoopCollection), loopsOf J = Γ → ∀ i : Occurrence Γ, ∃ W', Occurs (walls false J) W' ∧ W'.loop = occurrenceLoop i := by
    rintro Γ rfl i; exact occurrence_wall hJ i
  rw [← hi]; exact key _ e i

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- Real field, read from what the chart shows. -/
def realOf (T : P701.Target) (r : ℝ) : PlaneField := shift (ST2.localField 2 T.1.1) r
theorem realOf_measurable : Measurable fun p : P701.Target × ℝ => realOf p.1 p.2 :=
  Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst.fst)).prodMk measurable_snd)

/-- What the chart shows, with both signed fields. -/
def shown (r : Explored) : MarkedTarget × (AuxiliaryField × AuxiliaryField) := (K13.seen r.1.1,(r.1.2.1,r.2.1.1.1))
theorem shown_measurable : Measurable shown := (K13.seen_measurable.comp measurable_fst.fst).prodMk (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst)

theorem seenKernel_markov (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : IsMarkovKernel P1853.seenKernel := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  exact Kernel.IsMarkovKernel.map _ measurable_fst

/-- **Both signed fields are independent draws**, given what the chart shows. -/
theorem stand_seen (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    (K13.jointInput x q).map shown = (inputLaw x).map K13.seen ⊗ₘ (P1853.seenKernel ×ₖ P1853.seenKernel) := by
  have im := hq.markov
  have i1 := seenKernel_markov hC h6
  have i2 : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  have i3 := K13.surface_finite hx
  ext A hA
  let Φ : MarkedTarget × AuxiliaryField → ℝ≥0∞ := fun p => P1853.seenKernel p.1 {J | (p.1,(J,p.2)) ∈ A}
  have mΦ : Measurable Φ := by
    have m1 : MeasurableSet {t : (MarkedTarget × AuxiliaryField) × AuxiliaryField | (t.1.1,(t.2,t.1.2)) ∈ A} := hA.preimage (by fun_prop)
    exact Kernel.measurable_kernel_prodMk_left (κ := P1853.seenKernel.comap (Prod.fst : MarkedTarget × AuxiliaryField → _) measurable_fst) m1
  have mr : Measurable fun s : Input × Data => (K13.seen s.1,s.2.1.1.1) := (K13.seen_measurable.comp measurable_fst).prodMk measurable_snd.fst.fst.fst
  rw [Measure.map_apply shown_measurable hA, ← lintegral_indicator_one (shown_measurable hA), P1990.joint_swap hC h6 hx (measurable_one.indicator (shown_measurable hA))]
  have e1 : ∫⁻ s, ∫⁻ w, (shown ⁻¹' A).indicator 1 (((s.1,w),s.2) : Explored) ∂paintedKernel .marks s.1.2.1.1 ∂(inputLaw x ⊗ₘ q) = ∫⁻ s, Φ (K13.seen s.1,s.2.1.1.1) ∂(inputLaw x ⊗ₘ q) := by
    have hd : ∀ᵐ s ∂(inputLaw x ⊗ₘ q), ST2.DistinctMarks s.1.2.1.1.1.2 := by
      have := P1853.sphere_distinct (K13.surface_onSphere hx)
      rw [← Measure.fst_compProd (inputLaw x) q] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    refine lintegral_congr_ae (hd.mono fun s hs => ?_)
    have e2 : P1853.seenKernel (K13.seen s.1) = (paintedKernel .marks s.1.2.1.1).map Prod.fst := by
      rw [P1853.seenKernel, Kernel.map_apply _ measurable_fst, P1853.seen_target, targetKernel_eq hs]
    have m2 : MeasurableSet {J | (K13.seen s.1,(J,s.2.1.1.1)) ∈ A} := hA.preimage (by fun_prop)
    dsimp only [Φ]
    rw [e2, Measure.map_apply measurable_fst m2, ← lintegral_indicator_one (measurable_fst m2)]
    rfl
  rw [e1, ← lintegral_map mΦ mr, P1853.field_seen (K13.surface_onSphere hx) hq]
  have i4 : IsFiniteMeasure ((inputLaw x).map K13.seen) := Measure.isFiniteMeasure_map _ _
  rw [Measure.lintegral_compProd mΦ, Measure.compProd_apply hA]
  refine lintegral_congr fun u => ?_
  rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hA)]
  rfl

/-- State, loops and height, below. -/
theorem seen_below (hC : S02.CLE4SphereLaw) (hx : IsSurface κ x) : ((inputLaw x).map K13.seen).map (fun u => (u.1,u.2.2)) ≪ P701.sphereLoops.prod (P701.heightLaw κ) := by
  have hm : Measurable fun u : MarkedTarget => (u.1,u.2.2) := by fun_prop
  have e : ((inputLaw x).map K13.seen).map (fun u => (u.1,u.2.2)) = x.primary.law.map (P701.targetHeight x) := by
    rw [Measure.map_map hm K13.seen_measurable, inputLaw, AEMeasurable.map_map_of_aemeasurable (hm.comp K13.seen_measurable).aemeasurable (K13.surface_input hx).2]
    refine congrArg (fun f => x.primary.law.map f) (funext fun ω => ?_)
    change (((K13.seen (surfaceInput x ω)).1,(K13.seen (surfaceInput x ω)).2.2) : P701.Target × ℝ) = _
    rw [P1853.seen_target]; rfl
  rw [e]
  exact (P701.target_law hC hx).2.1

theorem heights (hx : IsSurface κ x) {A : Set (S09.SphereMarked × ℝ)} (h : ∀ᵐ p ∂(inputLaw x).map K13.sphered, p ∈ A) :
    ∀ᵐ s ∂S09.sphereMarkedLaw, s.2.2 = false → ∀ᵐ r ∂P701.heightLaw κ, (s,r) ∈ A := by
  have hF : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  have h1 := (K13.surface_class hx).2.ae_le h
  cases κ with
  | free => exact (ae_restrict_iff' hF).1 (Measure.ae_ae_of_ae_prod h1)
  | unit n =>
    have h2 := ae_of_ae_map (measurable_prodMk_right (y := (0:ℝ))).aemeasurable h1
    refine ((ae_restrict_iff' hF).1 h2).mono fun s hs hb => ?_
    change ∀ᵐ r ∂Measure.dirac (0:ℝ), _
    rw [ae_dirac_eq]; exact hs hb

/-- From one loop with bit false to all loops. -/
theorem loops_of_false {p : S09.SphereMarked → Prop} (h : ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → p z) :
    ∀ᵐ s ∂S09.sphereSamplingLaw, ∀ i : Occurrence s.1.2, p (s,occurrenceLoop i,false) := by
  rw [P192.sphereMarkedLaw_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_bind P192.measurable_limMark.aemeasurable h] with s hs i
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_prodMk_left.aemeasurable hs)
  have h3 := (P189.ae_counting (p := fun η => ∀ᵐ b ∂S08.fairSide, b = false → p (s,η,b))).1 h2 i
  by_contra hp
  have h4 : S08.fairSide {false} = 0 := by
    refine measure_mono_null (fun b hb => ?_) (ae_iff.1 h3)
    rw [mem_singleton_iff.1 hb]
    exact fun h => hp (h rfl)
  simp [S08.fairSide] at h4

/-- **What the chart shows, above**: every loop with both colours occurs. -/
theorem seen_above (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) {A : Set MarkedTarget} (hA : MeasurableSet A) (h : ∀ᵐ u ∂(inputLaw x).map K13.seen, u ∈ A) :
    ∀ᵐ T ∂P701.sphereLoops, ∀ (i : Occurrence T.2) (b : Bool), ∀ᵐ r ∂P701.heightLaw κ, (T,(occurrenceLoop i,b),r) ∈ A := by
  let Q : Set (P701.Target × (Loop × Bool)) := {z | P701.heightLaw κ {r | (z.1,z.2,r) ∈ Aᶜ} = 0}
  have mQ : MeasurableSet Q := by
    have m1 : MeasurableSet {t : (P701.Target × (Loop × Bool)) × ℝ | (t.1.1,t.1.2,t.2) ∈ Aᶜ} := hA.compl.preimage (by fun_prop)
    exact (measurable_measure_prodMk_left (ν := P701.heightLaw κ) m1) (measurableSet_singleton 0)
  have h1 : ∀ᵐ p ∂(inputLaw x).map K13.sphered, p ∈ {p : S09.SphereMarked × ℝ | markedTarget p.1 p.2 ∈ A} := by
    refine (ae_map_iff K13.sphered_measurable.aemeasurable (hA.preimage markedTarget_measurable)).2 ?_
    exact (ae_of_ae_map K13.seen_measurable.aemeasurable h).mono fun v hv => by rw [P1853.seen_target] at hv; exact hv
  have h2 := both_colours hC h9 mQ ((loops_of_false (heights hx h1)).mono fun y hy i => ae_iff.1 (hy i))
  exact h2.mono fun T hT i b => (measure_eq_zero_iff_ae_notMem.1 (hT i b)).mono fun r hr => not_not.1 hr

/-- A painted sample shows the loops and the colour. -/
theorem painted_field {s : S09.SphereMarked} {w : WallSample} (hP : P1827.Painted .marks s w) :
    P209.Nice w.1 ∧ loopsOf w.1 = (gaugeTarget .marks s.1).2 ∧ (blue (gaugeLoop .marks s) (gaugeMap .marks s.1 (s.1.2 0)) w.1 ↔ I01.markBlue s) := by
  have hv := hP.good.nice.valid false
  exact ⟨hP.good.nice,(unmarked_same hP.good.valid hv hP.good.same).symm.trans hP.loops.symm,(wallBlue_same hP.good.valid hv hP.good.same _ _).symm.trans hP.blue⟩

/-- **The central wall fits**, and it is the only wall with the central loop. -/
theorem fit_ae (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂K13.jointInput x q, Fit r.1.2.1 r.2.1.1.1 r.2.1.1.2.2.1 ∧ ∀ n, IsFirst r.2.1.1.1 n → (wallAt r.2.1.1.1 n).loop = (K13.seen r.1.1).2.1.1 → n = r.2.1.1.2.2.1 := by
  have hC := H.cle
  have h6 := H.six
  have im := hq.markov
  have i3 := K13.surface_finite hx
  have hK := P513.FieldCompanionExtension_of hC h6.1
  have iK : IsMarkovKernel fieldCompanionKernel := hK.1
  have ij := P1990.joint_prob (q := q) hC h6 hx
  have a1 := P1889.exploration_walls H h9 inferInstance (K13.surface_onSphere hx) hq
  have b1 := P1992.lower (P589.FieldInputMeasurable_of hK) hx hq (p := fun r => (∃ w : WallSample, w.1 = r.2.1.1.1 ∧ P1827.Painted .marks r.1.2.1.1 w) ∧ Realizes r.1 r.2 ∧ GoodMarked r.1.2.1.1)
    (by
      have hg : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), GoodMarked r.1.2.1.1 := by
        have h1 : ∀ᵐ v ∂inputLaw x, GoodMarked v.2.1.1 := ae_of_ae_map (f := fun v : Input => v.2.1.1) (by fun_prop) ((K13.surface_onSphere hx).ae_le (good_marked hC h9))
        rw [← Measure.fst_compProd (inputLaw x) q] at h1
        exact ae_of_ae_map measurable_fst.aemeasurable h1
      filter_upwards [a1,hq.shown,hg] with r a b c using ⟨a,b,c⟩)
  have b2 : ∀ᵐ r ∂K13.jointInput x q, P1827.Painted .marks r.1.1.2.1.1 r.1.2 := by
    have h1 : ∀ᵐ v ∂inputLaw x, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, P1889.Core (P1889.painted_core H h9).choose v.2.1.1 w :=
      ae_of_ae_map (f := fun v : Input => v.2.1.1) (p := fun s => ∀ᵐ w ∂paintedKernel .marks s, P1889.Core (P1889.painted_core H h9).choose s w) (by fun_prop)
        ((K13.surface_onSphere hx).ae_le (P1889.painted_core H h9).choose_spec.2.2)
    have hG := (P1889.painted_core H h9).choose_spec
    have hu : Measurable fun w : WallSample => unmarked w.2 := (h6.1 false).1.2.2.2.1
    have m1 : MeasurableSet {p : Input × WallSample | P1889.Core (P1889.painted_core H h9).choose p.1.2.1.1 p.2} :=
      (P1889.core_measurable hG.1 hu).preimage (f := fun p : Input × WallSample => (p.1.2.1.1,p.2)) (by fun_prop)
    have h2 : ∀ᵐ p ∂fieldInputLaw .marks x, P1889.Core (P1889.painted_core H h9).choose p.1.2.1.1 p.2 := by
      rw [P1990.painted_every hC h6 hx, P1761.painted]
      exact (Measure.ae_compProd_iff m1).2 h1
    have i5 : SFinite (fieldInputLaw .marks x) := by rw [P1990.painted_every hC h6 hx, P1761.painted]; infer_instance
    have e : (K13.jointInput x q).map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
    rw [← e] at h2
    exact (ae_of_ae_map measurable_fst.aemeasurable h2).mono fun r hr => ⟨hG.2.1 _ hr.1.1,hr.1.2,hr.2⟩
  filter_upwards [b1,b2] with r ⟨⟨w,ew,hw⟩,hR,hG⟩ hr
  obtain ⟨n1,l1,c1⟩ := painted_field hr
  obtain ⟨n2,l2,c2⟩ := painted_field hw
  rw [ew] at n2 l2 c2
  obtain ⟨W,h1,h2,h3⟩ := hR.central
  have e := first_iff h1
  have hf : IsFirst r.2.1.1.1 r.2.1.1.2.2.1 := ⟨by rw [h1]; rfl,by rw [e]; exact h2⟩
  obtain ⟨o1,-,-⟩ := first_occurs n2 hf
  have ef : gaugeMap .marks r.1.1.2.1.1.1 = frame r.1.1.2.1.1.1 := gaugeMap_marks _
  obtain ⟨⟨hd,hg⟩,⟨i,hi⟩,-⟩ := hG
  have hsi : r.1.1.2.1.1.2.1.IsSimple := hi ▸ (hg i).1
  have hL : W.loop = gaugeLoop .marks r.1.1.2.1.1 := by
    refine P192.simple_eq_of_trace ((n2.valid false).1 W (e ▸ o1)).1.1 (P38.loop_map_simple _ hsi) (h3.trans ?_)
    rw [← ef]; exact (P38.loop_map_trace _ _).symm
  have h0 : gaugeMap .marks r.1.1.2.1.1.1 (r.1.1.2.1.1.1.2 0) ∉ W.loop.trace := by
    rw [hL]
    change _ ∉ (r.1.1.2.1.1.2.1.map _).trace
    rw [P38.loop_map_trace, (gaugeMap .marks r.1.1.2.1.1.1).injective.mem_set_image, ← hi]
    exact (hg i).2.2.1
  have hs : (K13.seen r.1.1).2.1.1 = W.loop := by rw [P1853.seen_target, hL]; rfl
  refine ⟨⟨hf,?_⟩,fun n hn hl => first_unique n2 hn hf (by rw [hl, hs, e])⟩
  obtain ⟨W',o2,e2⟩ := wall_transfer n1 n2 (l1.trans l2.symm) o1
  have hc : blue (wallAt r.2.1.1.1 r.2.1.1.2.2.1).loop (gaugeMap .marks r.1.1.2.1.1.1 (r.1.1.2.1.1.1.2 0)) r.1.2.1 ↔ blue (wallAt r.2.1.1.1 r.2.1.1.2.2.1).loop (gaugeMap .marks r.1.1.2.1.1.1 (r.1.1.2.1.1.1.2 0)) r.2.1.1.1 := by
    rw [e, hL]; exact c1.trans c2.symm
  rw [← e2] at hc ⊢
  exact blue_turn n1 n2 o2 o1 e2 (by rw [e2, e]; exact h0) (n1.noPole false W' o2) hc

end Surface
end CriticalFK.P2083
#print axioms CriticalFK.P2083.stand_seen
#print axioms CriticalFK.P2083.seen_above
#print axioms CriticalFK.P2083.fit_ae
