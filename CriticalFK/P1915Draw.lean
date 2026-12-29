import CriticalFK.P1915Loops

/-! P1915: the painted field of a target is drawn from `K2` of its loops; for two targets which differ by a change of the
chart the two laws are moved to each other (`target_moved`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P208 P1018 P705
open P1872 (loopsOf half measurable_loopsOf measurable_half loops_law)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : Nonempty WallSystem := ⟨fun _ => none⟩

/-- What is known of a state with loops: the walls are good and the field is drawn from the loops alone. -/
structure Ok (x : ST2.State × ST3.LoopCollection) : Prop where
  law : (fieldCompanionKernel x).map Prod.fst = K2 x.2
  good : ∀ᵐ w ∂fieldCompanionKernel x, P1827.Good w

theorem base_ok (H : P1761.WallInputs) : ∀ᵐ x ∂baseLaw, Ok x := by
  have hK := P513.FieldCompanionExtension_of H.cle H.six.1
  have hb := (H.six.1 false).1
  have := hK.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have h1 := P705.companion_ae hK H.six.1 (P1827.coupled_good H hb)
  have mf : Measurable (Prod.fst : WallSample → AuxiliaryField) := measurable_fst
  have h2 : baseLaw ⊗ₘ fieldCompanionKernel.map Prod.fst = baseLaw ⊗ₘ K2.comap Prod.snd measurable_snd := by
    have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
    have hm : Measurable fun z : ST2.State × WallSample => ((z.1,unmarked z.2.2),z.2) :=
      (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
    ext A hA
    have hA' : MeasurableSet (Prod.map id Prod.fst ⁻¹' A : Set ((ST2.State × ST3.LoopCollection) × WallSample)) :=
      (measurable_id.prodMap mf) hA
    rw [Measure.compProd_map mf, Measure.map_apply (measurable_id.prodMap mf) hA, hK.2, sphereFieldLaw, Measure.map_apply hm hA', Measure.compProd_apply hA,
      Measure.prod_apply (hm hA'), lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
    refine lintegral_congr fun s => ?_
    have hs : MeasurableSet {q : ST3.LoopCollection × AuxiliaryField | ((s,q.1),q.2) ∈ A} :=
      (by fun_prop : Measurable fun q : ST3.LoopCollection × AuxiliaryField => ((s,q.1),q.2)) hA
    have e1 : ∫⁻ Γ, K2 Γ (Prod.mk (s,Γ) ⁻¹' A) ∂cle =
        (cle ⊗ₘ K2) {q | ((s,q.1),q.2) ∈ A} := (Measure.compProd_apply hs).symm
    have hj : Measurable fun J => (loopsOf J,J) := (measurable_loopsOf H).prodMk measurable_id
    refine Eq.trans ?_ e1.symm
    rw [← loops_joint H, Measure.map_apply hj hs, ← hb.2.1, Measure.map_apply mf (hj hs)]
    refine measure_congr ?_
    filter_upwards [P1827.coupled_good H hb] with w hw
    refine propext ?_
    change ((s,unmarked w.2),w.1) ∈ A ↔ ((s,loopsOf w.1),w.1) ∈ A
    rw [P1872.good_loops hw]
  have h3 : IsMarkovKernel (fieldCompanionKernel.map (Prod.fst : WallSample → AuxiliaryField)) := Kernel.IsMarkovKernel.map _ mf
  filter_upwards [h1, Kernel.ae_eq_of_compProd_eq h2] with x a b
  rw [Kernel.map_apply _ mf, Kernel.comap_apply] at b
  exact ⟨b, a.mono fun w hw => hw.2⟩

/-- The painted auxiliary field of a target. -/
def draw (τ : MarkedTarget) : Measure AuxiliaryField := (targetKernel τ).map Prod.fst

theorem paint_measurable (H : P1761.WallInputs) (L : ST3.Loop) (b : Bool) : Measurable (paint L b) := by
  have h1 : MeasurableSet {J | Col L (pt 0) J} := P589.Colours.wallBlue_measurable (L := fun _ : AuxiliaryField => L) (p := fun _ => pt 0)
    (w := fun J => (J,walls false J)) measurable_const measurable_const (measurable_id.prodMk (H.six.2.1 false).1.1)
  exact Measurable.ite (h1.iff (MeasurableSet.const _)) measurable_id measurable_half

theorem draw_eq (H : P1761.WallInputs) {τ : MarkedTarget} (h : Ok τ.1) : draw τ = (K2 τ.1.2).map (paint τ.2.1.1 τ.2.1.2) := by
  have := (P513.FieldCompanionExtension_of H.cle H.six.1).1
  have mp : Measurable (paintTarget τ) := paintTarget_measurable.comp measurable_prodMk_left
  rw [draw, targetKernel_apply, Measure.map_map measurable_fst mp, ← h.law, Measure.map_map (paint_measurable H _ _) measurable_fst]
  refine Measure.map_congr ?_
  filter_upwards [h.good] with w hw
  have hb : wallBlue τ.2.1.1 (pt 0) w ↔ Col τ.2.1.1 (pt 0) w.1 := blue_same (J := w.1) (J' := w.1) hw.same
  simp only [Function.comp, paintTarget, paint, ← hb]
  split_ifs <;> rfl

/-- **Two targets which differ by a change of the chart.** -/
theorem target_moved (H : P1761.WallInputs) {τ τ' : MarkedTarget} {m : ℂ × ℂ} (h : m.1 ≠ m.2) (h1 : Ok τ.1) (h2 : Ok τ'.1)
    (hΓ : τ'.1.2 = mvT m τ.1.2) (hL : τ'.2.1.1 = mvL m τ.2.1.1) (e1 : (K2 τ.1.2).map (pullm m) = K2 (mvT m τ.1.2))
    (e2 : ∀ᵐ J ∂K2 τ.1.2, Comm m J) (e3 : ∀ᵐ J ∂K2 τ.1.2, loopsOf J = τ.1.2 ∧ P209.Nice J)
    (hi : ∃ i : ST3.Occurrence τ.1.2, ST3.occurrenceLoop i = τ.2.1.1) (h0 : pt 0 ∉ τ.2.1.1.trace) (hz : pt m.1 ∉ τ.2.1.1.trace)
    (hb : τ.2.1.2 = τ'.2.1.2 ↔ pt m.1 ∈ connectedComponentIn τ.2.1.1.traceᶜ (pt 0)) : (draw τ).map (pullm m) = draw τ' := by
  have hP := pullm_meas m
  have k1 := Measure.map_map (μ := K2 τ.1.2) hP (paint_measurable H τ.2.1.1 τ.2.1.2)
  have k2 := Measure.map_map (μ := K2 τ.1.2) (paint_measurable H (mvL m τ.2.1.1) τ'.2.1.2) hP
  rw [draw_eq H h1, draw_eq H h2, hΓ, hL, ← e1, k1, k2]
  refine Measure.map_congr ?_
  filter_upwards [e2, e3] with J j2 ⟨j3, j4⟩
  obtain ⟨i, hi⟩ := hi
  have he : Enumerates (walls false J) τ.1.2 := j3 ▸ P203.valid_enumerates_unmarked (j4.valid false)
  obtain ⟨V, hV, hVL⟩ := P706.occurrence_wall he i
  rw [hi] at hVL
  rw [← hVL] at h0 hz hb ⊢
  exact paint_pull h j2 (j4.valid false) hV h0 hz hb

/-- The good pairs of new marks and loops. -/
def Pairs : Set ((ℂ × ℂ) × ST3.LoopCollection) := {q | (K2 q.2).map (pullm q.1) = K2 (mvT q.1 q.2) ∧ ∀ᵐ J ∂K2 q.2, Comm q.1 J}

end CriticalFK.P1915
#print axioms CriticalFK.P1915.target_moved
#print axioms CriticalFK.P1915.base_ok
