import CriticalFK.P1896Copies
import CriticalFK.P1868Plan
import CriticalFK.K13OneLaw
import CriticalFK.P1853Seen
import CriticalFK.P598Glue
import CriticalFK.P1628

/-! P1896: **`P1868.Gap4`**, finitely many patterns of callers in copies of the exploration. The parts: `P1896Leaves` (`S11.P6_11` for central rings which only
leave small balls), `P1896Lists` (finite lists for one field), `P1896Slots` (one slot for one caller; few large callers), `P1896Pair` (partners in two copies),
`P1896Field` and `P1896Copies` (classes of copies). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S11 P1759 I01

section Law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel SurfaceInput K13.Data}

/-- Almost every frame, from an almost sure property of the auxiliary field. -/
theorem frames_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hF : I01.FieldInputMeasurable) (hx : IsSurface .free x)
    (hq : K13.IsExploration q (I01.inputLaw x)) (ht : P1868.IsTidy q (I01.inputLaw x)) {R : S10.AuxiliaryField → Prop} (hR : ∀ᵐ J ∂S10.auxiliaryLaw, R J) :
    IsProbabilityMeasure ((K13.jointInput x q).map K13.frameOf) ∧ ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Typ u ∧ R u.2.1 := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i1 : IsProbabilityMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have i2 := K13.surface_finite hx
  refine ⟨(Measure.isProbabilityMeasure_map_iff K13.frameOf_measurable.aemeasurable).2 i1, P192.ae_map_push K13.frameOf_measurable ?_⟩
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), (∀ n, K13.Met r.2.1 n → P223.GoodDisk (K13.quantum r.2.1 n).disk) ∧ (Good r.2.1.1.1 ∧ P231.Fair r.2.1.1.1 ∧ R r.2.1.1.1) :=
    (P1860.disks_ae hq).and (P1853.field_ae h0 h1 ((good_ae h0 h1 hm).and ((P231.ae_fair P201.U6_1a_new h1.1 h1.2.1).and hR)) (K13.surface_onSphere hx) hq)
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  have h' := ae_of_ae_map (f := fun s : P1868.Full => (s.1.1,s.2)) (by fun_prop) h
  filter_upwards [h', P1868.joint_ae hF hx hq ht] with w ⟨a1, a2, a3, a4⟩ ⟨b1, b2⟩
  have hc : ∃ R, comparisonWalls (K13.frameOf w).2.1 (K13.frameOf w).2.2.2.1 = some R ∧ S10.WallParity false R ∧ R.loop.trace = (K13.frameOf w).1.2.trace := by
    obtain ⟨R, c1, c2, c3⟩ := b1.central
    exact ⟨R, c1, c2, c3.trans (P38.loop_map_trace (K13.frame w.1.1.2.1.1.1) w.1.1.2.1.1.2.1).symm⟩
  exact ⟨⟨b2, b1.real, hc, b1.charts, a1, a2, a3⟩, a4⟩

end Law

/-- What holds for almost every frame holds for all copies, and the copies have the same fields in U. -/
theorem copies_ae {μ : Measure Frame} [IsProbabilityMeasure μ] {U : Window} {P : Type} [MeasurableSpace P] (κ : Kernel Frame P) [IsMarkovKernel κ]
    {T : Frame → Prop} (hT : ∀ᵐ u ∂μ, T u) : OnCopies μ U κ fun ω => (∀ s, T (ω s)) ∧ ∀ s t, frameData U (ω s) = frameData U (ω t) := by
  intro _
  have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  have ma : Measurable fun r : Frame × P => (frameData U r.1,r.2) := ((frameData_measurable U).comp measurable_fst).prodMk measurable_snd
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hT)
  have k1 := P598.copies_typical (μ ⊗ₘ κ) ma (p := fun _ v => v ∉ N) (P599.ae_fst_compProd _ κ (measure_eq_zero_iff_ae_notMem.1 h0)) (measurable_snd hm).compl
  have k2 := P598.copies_typical (μ ⊗ₘ κ) ma (p := fun l v => frameData U v = l.1) (ae_of_all _ fun q => rfl)
    (measurableSet_eq_fun ((frameData_measurable U).comp measurable_snd) measurable_fst.fst)
  filter_upwards [k1, k2] with l l1 l2
  filter_upwards [l1, l2] with ω m1 m2
  exact ⟨fun s => by_contra fun h => m1 s (hN h), fun s t => (m2 s).trans (m2 t).symm⟩

/-- **`P1868.Gap4`.** -/
theorem Gap4_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) (hF : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P1868.Gap4 := by
  have hf : S10.U6_1f_measurability := P1628.U6_1f_measurability_of h1.1
  intro Ω _ x hx q hq ht
  constructor
  · filter_upwards [(frames_ae h0 h1 hm hF hx hq ht (R := fun _ => True) (ae_of_all _ fun _ => trivial)).2] with u ⟨h, _⟩
    exact ⟨fun V hV => h.large hV, fun n m hn hm hD hk _ => h.unique hn hm hD hk⟩
  · intro U hU P _ _ κ _ hκ
    have Z : ∀ n, Geo U (inner U n) := fun n => (exists_geo hU (inner_inside hU n)).some
    have D : ∀ n, Data (Z n) P598.depth := fun n => (exists_data h0 h1 hm hf (Z n) P598.depth_spec).some
    obtain ⟨i0, h2⟩ := frames_ae h0 h1 hm hF hx hq ht (ae_all_iff.2 fun n => (fit_ae h0 h1 hm (Z n) P598.depth).and (D n).ae)
    have h3 := copies_ae (U := U) κ h2
    intro _
    filter_upwards [hκ, h3] with l l1 l2
    filter_upwards [l1, l2] with ω ⟨m1, m2⟩ ⟨m3, m4⟩ V hV
    obtain ⟨n, hn⟩ := inner_exhausts hU hV
    obtain ⟨M, c, hc⟩ := classes_at (Z n) (D n) (fun s => (m3 s).1) (fun s => ((m3 s).2 n).1) (fun s => ((m3 s).2 n).2)
      (fun s t => congrArg Prod.fst (m4 s t)) (m1 _ (Z n).inside) m2
    exact ⟨M, c, fun s t e => agree_mono (fun z hz => hn n le_rfl (subset_closure hz)) (hc s t e)⟩

end CriticalFK.P1896
#print axioms CriticalFK.P1896.Gap4_of
