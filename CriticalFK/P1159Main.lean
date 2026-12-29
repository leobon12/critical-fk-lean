import CriticalFK.P1159Quiet
import CriticalFK.P594Gaps
import CriticalFK.P599Cut
import CriticalFK.P594Key

/-! P1159: `P594.Gap3` from the statements of `P1159Defs`. The sets A and B are unions of open sets of limits near
which all finite samples are holes (`sure`); no reading of the finite map is shown to be measurable for this. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1159
open I01 S08 P1153

variable {Ω : Type} [MeasurableSpace Ω]

/-! What holds for a surface of both kinds. -/

theorem labels_ring {κ : SurfaceKind} {x : RawSurfaceData Ω} (h : IsSurface κ x) :
    Tendsto x.primary.scale atTop atTop ∧ PrimaryLabels x.primary ∧ ExplorationMesh x.primary := by
  cases κ with
  | free => exact ⟨h.1.1.1.1, h.1.1.1.2.2.2.2.2.2.2.1, h.1.1.1.2.2.2.2.2.2.2.2.1⟩
  | unit n =>
    refine ⟨?_, h.1.2.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.2.1⟩
    rw [h.1.2.1]
    exact (tendsto_atTop_mono (fun k => le_max_right (2 : ℝ) (S03.B (k + 1)))
      (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))).comp h.1.1

theorem good_ae (h1 : FreeTree) (h2 : UnitTree) {κ : SurfaceKind} {x : RawSurfaceData Ω} (h : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, TreeGood (x.primary.limit ω).tree := by
  cases κ with
  | free => exact h1 Ω x h
  | unit n => exact h2 n Ω x h

/-! Classes of samples. -/

/-- Samples of the chart c, of stage j, with rings balanced up to 1/(k+1) at the first k addresses. -/
def samples (P : ℕ → ℝ) (c : FiniteChartCode) (k j : ℕ) : Set (PalmSample × MosaicMarks) :=
  {w | Nonempty (Placement w.1) ∧ c.Realized w.1 (P j) w.2 ∧
    ∀ a : S12.Address, Encodable.encode a ≤ k → Balanced w.1 (P j) a (1 / ((k : ℝ) + 1))}

theorem balanced_mono {x : PalmSample} {P : ℝ} (hP : 0 ≤ P) {a ε ε'} (h : ε ≤ ε') (hb : Balanced x P a ε) :
    Balanced x P a ε' := fun e he side runs hr => (hb e he side runs hr).trans_le (by gcongr)

/-- A sequence through the classes, with convergent trees. -/
theorem seq_of {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {c : FiniteChartCode} {t : S12.PrimaryInput} {J : ℕ → ℕ}
    {w : ℕ → PalmSample × MosaicMarks} (hJ : Tendsto J atTop atTop) (hw : ∀ n, w n ∈ samples P c n (J n))
    (ht : Tendsto (fun n => finitePrimary (w n).1 (P (J n)) (pairAreaUnit (P (J n)))) atTop (𝓝 t)) :
    Seq (fun n => P (J n)) (fun n => (w n).1) t := by
  refine ⟨hP.comp hJ, fun a => tendsto_pi_nhds.1 ht a, fun a ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (max k (Encodable.encode a)),
    (hP.comp hJ).eventually_ge_atTop 0] with n hn h0
  refine balanced_mono h0 (le_trans ?_ hk.le) ((hw n).2.2 a ((le_max_right _ _).trans hn))
  have : (k : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  gcongr

/-- The actual samples are in every class from some size on. -/
theorem in_samples (p : PrimaryData Ω) {c : FiniteChartCode} {ω : Ω} (hr : RingBalance p ω)
    {m : MosaicMarks} (hm : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (k : ℕ) :
    ∀ᶠ j in atTop, (p.finite j ω, m) ∈ samples p.scale c k j := by
  have hf : {a : S12.Address | Encodable.encode a ≤ k}.Finite :=
    (finite_Iic k).preimage Encodable.encode_injective.injOn
  have h : ∀ᶠ j in atTop, ∀ a ∈ {a : S12.Address | Encodable.encode a ≤ k},
      Balanced (p.finite j ω) (p.scale j) a (1 / ((k : ℝ) + 1)) :=
    (eventually_all_finite hf).2 fun a _ => hr a _ (by positivity)
  filter_upwards [hm, h] with j h1 h2 using ⟨⟨p.placement ω j⟩, h1, h2⟩

section Decide
variable {c : FiniteChartCode} (hc : c.Separable) (hn : P594.NoOverlap c) (l : S12.Address)
  {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
include hc hn hP

/-- The status of the disk along a sequence with convergent marks. -/
theorem settles_marks (h3 : SeqBase) (h4 : HoleSweeps) (h5 : MarksOwn) {t : S12.PrimaryInput} {u : Seeds} {s : List ℕ}
    (ht : TreeGood t) (hu : Quiet t u) {J : ℕ → ℕ} {w : ℕ → PalmSample × MosaicMarks} (hJ : Tendsto J atTop atTop)
    (hw : ∀ n, w n ∈ samples P c n (J n) ∩ {w | w.2.2 = s})
    (hl : Tendsto (fun n => (finitePrimary (w n).1 (P (J n)) (pairAreaUnit (P (J n))), (w n).2.1)) atTop (𝓝 (t, u))) :
    Settles fun n => P594.IsHole c (P (J n)) l (w n) := by
  have hs := seq_of hP hJ (fun n => (hw n).1) ((continuous_fst.tendsto _).comp hl)
  have H : ∀ n, Placement (w n).1 := fun n => (hw n).1.1.some
  obtain ⟨g, hF⟩ := h3 _ _ t H ht hs
  exact h4 c hc hn l _ _ t H (fun n => (w n).2) ht hs g hF (fun n => (hw n).1.2.1)
    (h5 c hc l _ _ t H (fun n => (w n).2) ht hs g hF (fun n => (hw n).1.2.1) u s (fun n => (hw n).2)
      ((continuous_snd.tendsto _).comp hl) hu)

/-- The status of the disk along a sequence with convergent axes. -/
theorem settles_axes (h3 : SeqBase) (h4 : HoleSweeps) (h6 : AxesOwn) {t : S12.PrimaryInput} {v : ChartScales}
    (ht : TreeGood t) {J : ℕ → ℕ} {w : ℕ → PalmSample × MosaicMarks} (hJ : Tendsto J atTop atTop)
    (hw : ∀ n, w n ∈ samples P c n (J n))
    (hl : Tendsto (fun n => (finitePrimary (w n).1 (P (J n)) (pairAreaUnit (P (J n))),
      finiteScales c (w n).1 (P (J n)) (w n).2)) atTop (𝓝 (t, v))) :
    Settles fun n => P594.IsHole c (P (J n)) l (w n) := by
  have hs := seq_of hP hJ hw ((continuous_fst.tendsto _).comp hl)
  have H : ∀ n, Placement (w n).1 := fun n => (hw n).1.some
  obtain ⟨g, hF⟩ := h3 _ _ t H ht hs
  exact h4 c hc hn l _ _ t H (fun n => (w n).2) ht hs g hF (fun n => (hw n).2.1)
    (h6 c hc l _ _ t H (fun n => (w n).2) ht hs g hF (fun n => (hw n).2.1) v ((continuous_snd.tendsto _).comp hl))

end Decide

/-! Perimeters. -/

theorem perimeter_tendsto {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop) (l : S12.Address)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) l) atTop
      (𝓝 ((p.limit ω).tree l))) :
    Tendsto (fun j => (P594.diskPerimeter l (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter l)) := by
  rcases h : (p.limit ω).tree l with u | v
  · have h0 : (p.limit ω).perimeter l = 0 := by rw [P594.perimeter_eq, h]; rfl
    rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(P872.present_ae hn).1 h] with j hj
    simp [P594.diskPerimeter, hj]
  · exact P874.length_limit hP h hn (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])

/-! The assembly. -/

instance joint_metrizable (c : FiniteChartCode) : TopologicalSpace.MetrizableSpace (BlockJoint c) := by
  have a1 : TopologicalSpace.MetrizableSpace (Fin c.blocks → BlockParameter × BlockPayload) := inferInstance
  have a2 : TopologicalSpace.MetrizableSpace (Option (Fin c.blocks) → ℕ → EntryMode) := inferInstance
  have a3 : TopologicalSpace.MetrizableSpace (Option (Fin c.blocks) → ℕ → S12.PrimaryInput) := inferInstance
  have a4 : TopologicalSpace.MetrizableSpace ((Option (Fin c.blocks) → ℕ → EntryMode) ×
    (Option (Fin c.blocks) → ℕ → S12.PrimaryInput)) := inferInstance
  have a5 : TopologicalSpace.MetrizableSpace (ChartCut c) := by
    unfold I01.chartCutTopology
    exact @TopologicalSpace.metrizableSpace_prod _ _ _ _ inferInstance a4
  have a6 : TopologicalSpace.MetrizableSpace ((Fin c.blocks → BlockParameter × BlockPayload) × ChartCut c) := inferInstance
  unfold I01.blockJointTopology
  exact @TopologicalSpace.metrizableSpace_prod _ _ _ _ inferInstance a6


theorem mass_tendsto {μ : Measure (Ω × MosaicMarks)} {E : ℕ → Set (Ω × MosaicMarks)} {S : Set (Ω × MosaicMarks)}
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {G : ℕ → Ω × MosaicMarks → X} {F : Ω × MosaicMarks → X}
    (hG : ∀ j, Measurable (G j)) (hF : Measurable F) (hE : ∀ j, IsFiniteMeasure (μ.restrict (E j)))
    (hS : IsFiniteMeasure (μ.restrict S)) (h : S03.WeakLimit (fun j => (μ.restrict (E j)).map (G j)) ((μ.restrict S).map F)) :
    Tendsto (fun j => μ (E j)) atTop (𝓝 (μ S)) := by
  have h1 := h.2.2 (BoundedContinuousFunction.const X 1)
  have e : ∀ {D : Set (Ω × MosaicMarks)} {f : Ω × MosaicMarks → X}, Measurable f → IsFiniteMeasure (μ.restrict D) →
      ∫ x, BoundedContinuousFunction.const X (1 : ℝ) x ∂(μ.restrict D).map f = (μ D).toReal := by
    intro D f hf _
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one, Measure.real]
    rw [Measure.map_apply hf .univ, preimage_univ, Measure.restrict_apply_univ]
  simp only [e hF hS] at h1
  simp only [e (hG _) (hE _)] at h1
  have fin : ∀ {D : Set (Ω × MosaicMarks)}, IsFiniteMeasure (μ.restrict D) → μ D ≠ ∞ := fun h => isFiniteMeasure_restrict.1 h
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
  rw [ENNReal.ofReal_toReal (fin hS)] at h2
  exact h2.congr fun j => ENNReal.ofReal_toReal (fin (hE j))

/-- **`P594.Gap3` from the statements of `P1159Defs`.** -/
theorem Gap3_from (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : FreeTree) (h2 : UnitTree) (h3 : SeqBase)
    (h4 : HoleSweeps) (h5 : MarksOwn) (h6 : AxesOwn) : P594.HoleLimits := by
  intro κ Ω _ x T F L hx c hc hn l
  have fx := P594.facts_of hx
  have := fx.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨hP, hlab, hmesh⟩ := labels_ring hx.1
  set p := x.primary
  let H : ℕ → PalmSample × MosaicMarks → Prop := fun j w => P594.IsHole c (p.scale j) l w
  let N : ℕ → PalmSample × MosaicMarks → Prop := fun j w => ¬ H j w
  -- limits (tree, marks)
  let rA : ℕ → PalmSample × MosaicMarks → S12.PrimaryInput × Seeds := fun j w =>
    (finitePrimary w.1 (p.scale j) (pairAreaUnit (p.scale j)), w.2.1)
  let KA : List ℕ → ℕ → ℕ → Set (PalmSample × MosaicMarks) := fun s k j => samples p.scale c k j ∩ {w | w.2.2 = s}
  -- limits (tree, axes)
  let rB : ℕ → PalmSample × MosaicMarks → ChartInput := fun j w =>
    (finitePrimary w.1 (p.scale j) (pairAreaUnit (p.scale j)), finiteScales c w.1 (p.scale j) w.2)
  let KB := samples p.scale c
  let A : Set PrimaryReading := {v | ∃ n, (v.1.1, v.2.1) ∈ sure (KA v.2.2) rA H n}
  let B : Set ChartInput := ⋃ n, sure KB rB H n
  have hA : MeasurableSet A := by
    have e : A = ⋃ s : List ℕ, ⋃ n, {v | v.2.2 = s} ∩ (fun v : PrimaryReading => (v.1.1, v.2.1)) ⁻¹' sure (KA s) rA H n := by
      ext v
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨n, h⟩ => ⟨_, n, rfl, h⟩, fun ⟨s, n, h, h'⟩ => ⟨n, h ▸ h'⟩⟩
    rw [e]
    refine .iUnion fun s => .iUnion fun n => ?_
    have m1 : Measurable fun v : PrimaryReading => v.2.2 := measurable_snd.snd
    have m2 : Measurable fun v : PrimaryReading => (v.1.1, v.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
    exact (m1 (measurableSet_singleton s)).inter (m2 (sure_open _ _ _ _).measurableSet)
  have hBm : MeasurableSet B := .iUnion fun n => (sure_open _ _ _ _).measurableSet
  refine ⟨A, B, hA, hBm, ?_⟩
  -- the status of the disk at almost every sample
  have hstat : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (∃ bound, z ∈ stableChartEvent p c bound) →
      (∀ᶠ j in atTop, (p.finite j z.1, z.2) ∈ KB 0 j) ∧ (∀ k, ∀ᶠ j in atTop, (p.finite j z.1, z.2) ∈ KB k j) ∧
      TreeGood (p.limit z.1).tree ∧ ∀ᶠ j in atTop, (H j (p.finite j z.1, z.2) ↔ primaryReading p z ∈ A) := by
    have ht : AEMeasurable (fun ω => (p.limit ω).tree) p.law :=
      ((P589.SurfaceInputMeasurable_of κ Ω x hx.1).2).fst
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlab, Measure.quasiMeasurePreserving_fst.ae hmesh,
      Measure.quasiMeasurePreserving_fst.ae (good_ae h1 h2 hx.1), quiet_ae ht] with z z1 z2 z3 z4 ⟨bound, hz⟩
    have hk := in_samples p (c := c) z2.2.2.2.1 (hz.mono fun j hj => hj.2)
    refine ⟨hk 0, hk, z3, ?_⟩
    have hk' : ∀ k, ∀ᶠ j in atTop, (p.finite j z.1, z.2) ∈ KA z.2.2 k j := fun k => (hk k).mono fun j hj => ⟨hj, rfl⟩
    have hr : Tendsto (fun j => rA j (p.finite j z.1, z.2)) atTop (𝓝 ((p.limit z.1).tree, z.2.1)) :=
      (tendsto_pi_nhds.2 fun a => (z1 a).2.2.2).prodMk_nhds tendsto_const_nhds
    have near : ∀ {H' : ℕ → PalmSample × MosaicMarks → Prop} {n},
        ((p.limit z.1).tree, z.2.1) ∈ sure (KA z.2.2) rA H' n → ∀ᶠ j in atTop, H' j (p.finite j z.1, z.2) := by
      intro H' n h
      filter_upwards [hr.eventually ((sure_open _ _ _ _).mem_nhds h), hk' n, eventually_ge_atTop n] with j a1 a2 a3
      exact sure_spec a3 a2 a1
    rcases decided (K := KA z.2.2) (r := rA) (H := H) fun J w hJ hw hl =>
        settles_marks hc hn l hP h3 h4 h5 z3 z4 hJ hw hl with ⟨n, h⟩ | ⟨n, h⟩
    · exact (near h).mono fun j hj => iff_of_true hj ⟨n, h⟩
    · refine (near h).mono fun j hj => iff_of_false hj ?_
      rintro ⟨n', h'⟩
      obtain ⟨j, j1, j2⟩ := ((near h).and (near h')).exists
      exact j1 j2
  -- the stable limit of (tree, axes)
  have hcoord : Continuous fun q : BlockJoint c => ((q.1, q.2.2.1) : ChartInput) :=
    continuous_fst.prodMk continuous_snd.snd.fst
  have mG := P599.Cut.finiteJoint_measurable hB hR κ x hx.1 F fx.borel c
  have mF := P599.Cut.limitJoint_measurable κ x hx.1 L fx.blocks.1 fx.blocks.2.1 c
  have hreading : ∀ D : Set PrimaryReading, MeasurableSet D → NullMeasurableSet (primaryReading p ⁻¹' D) (p.law.prod mosaicMarkLaw) :=
    fun D hD => fx.reading.nullMeasurableSet_preimage hD
  have avoid : ∀ (bound n : ℕ) (H' : ℕ → PalmSample × MosaicMarks → Prop) (D : Set PrimaryReading), MeasurableSet D →
      (∀ᵐ z ∂limitChartMeasure p c bound, primaryReading p z ∈ D → ∀ᶠ j in atTop, ¬ H' j (p.finite j z.1, z.2)) →
      ∀ᵐ z ∂limitChartMeasure p c bound, primaryReading p z ∈ D → ((p.limit z.1).tree, (L.cut c z).1) ∉ sure KB rB H' n := by
    intro bound n H' D hD hav
    have hb := fx.blocks.2.2 c bound
    refine stable_avoids (μ := p.law.prod mosaicMarkLaw) (E := finiteChartEvent p c bound) (S := stableChartEvent p c bound)
      (G := finiteJointAt p F c) (F := limitJointAt p L c) (A := primaryReading p ⁻¹' D)
      (V := (fun q : BlockJoint c => ((q.1, q.2.2.1) : ChartInput)) ⁻¹' sure KB rB H' n)
      (fun z hz => hz) hb.1 (isFiniteMeasure_restrict.1 hb.2.1) (fun j => isFiniteMeasure_restrict.1 (hb.2.2.1 j))
      (mass_tendsto mG mF hb.2.2.1 hb.2.1 hb.2.2.2.1) mG mF (hreading D hD) ((sure_open _ _ _ _).preimage hcoord)
      (hb.2.2.2.2 D hD).2.2 ?_
    have h7 := ae_restrict_of_ae (s := stableChartEvent p c bound) hstat
    filter_upwards [hav, h7, ae_restrict_mem₀ hb.1] with z z1 z2 z3 hzD
    filter_upwards [z1 hzD, (z2 ⟨bound, z3⟩).2.1 n, eventually_ge_atTop n] with j j1 j2 j3 hj
    exact j1 (sure_spec j3 j2 hj)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hb := fx.blocks.2.2 c bound
  have h7 := ae_restrict_of_ae (s := stableChartEvent p c bound) hstat
  have a1 : ∀ᵐ z ∂limitChartMeasure p c bound, ∀ n, primaryReading p z ∈ A →
      ((p.limit z.1).tree, (L.cut c z).1) ∉ sure KB rB N n := ae_all_iff.2 fun n => avoid bound n N A hA (by
    filter_upwards [h7, ae_restrict_mem₀ hb.1] with z z2 z3 hzA
    exact (z2 ⟨bound, z3⟩).2.2.2.mono fun j hj => not_not.2 (hj.2 hzA))
  have a0 : ∀ᵐ z ∂limitChartMeasure p c bound, ∀ n, primaryReading p z ∈ Aᶜ →
      ((p.limit z.1).tree, (L.cut c z).1) ∉ sure KB rB H n := ae_all_iff.2 fun n => avoid bound n H Aᶜ hA.compl (by
    filter_upwards [h7, ae_restrict_mem₀ hb.1] with z z2 z3 hzA
    exact (z2 ⟨bound, z3⟩).2.2.2.mono fun j hj h => hzA (hj.1 h))
  have lift : ∀ᵐ z ∂limitChartMeasure p c bound, ∀ a, _ := ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hlab)
  filter_upwards [a1, a0, h7, ae_restrict_mem₀ hb.1, lift] with z z1 z0 z2 z3 z4
  obtain ⟨-, -, hg, hj⟩ := z2 ⟨bound, z3⟩
  refine ⟨perimeter_tendsto hP l (z4 l).2.2.2, fun _ => ⟨hj, ?_⟩⟩
  constructor
  · intro hzA
    rcases decided (K := KB) (r := rB) (H := H) fun J w hJ hw hl =>
        settles_axes hc hn l hP h3 h4 h6 hg hJ hw hl with ⟨n, h⟩ | ⟨n, h⟩
    · exact mem_iUnion.2 ⟨n, h⟩
    · exact absurd h (z1 n hzA)
  · intro h
    obtain ⟨n, h⟩ := mem_iUnion.1 h
    by_contra hzA
    exact z0 n hzA h

end CriticalFK.P1159
#print axioms CriticalFK.P1159.Gap3_from
