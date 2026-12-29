import CriticalFK.P705Match
import CriticalFK.P705State
import CriticalFK.P495CutArea

/-! P705: the colour of the first mark passes to the limit (`BlueLimit`), and `I01.OrdinarySurfaceCompanion` with this colour.
The area of the blue side is squeezed between the blue filling and one minus the red filling; since no loop of the limit
halves the area, the blue side converges to the side `false`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3 S09 P539

/-- The first mark lies on the blue side of the marked loop. -/
def FirstBlue (z : PalmSample) : Prop :=
  z.2.1.1.2.val 0 ∈ S03.blueSide (ST1.representative (markedLoop z).map) (markedLoop z).loop

theorem firstBlue_measurableSet : MeasurableSet {z : PalmSample | FirstBlue z} := by
  apply measurableSet_setOfPred.mpr
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let g : ST1.Sample (ST4.size k) → Prop := fun y => FirstBlue ⟨k, (y, fun _ => 0), t⟩
  have hg : Measurable g := by
    apply P191.measurable_sigma_out
    intro c
    let B := S03.blueSide (ST1.representative c)
      ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t)
    have hB : MeasurableSet B := (P84.area_clause _ _).1
    exact measurableSet_setOfPred.mp (hB.preimage ((measurable_pi_apply (0 : Fin 3)).comp measurable_subtype_coe))
  exact hg.comp measurable_fst

/-- The area of the blue side between the two fillings. -/
theorem blue_between (z : PalmSample) : markedFillingArea (markOf z) false ≤ blueMass z ∧
    blueMass z ≤ 1 - markedFillingArea (markOf z) true := by
  obtain ⟨w, D, E, h, e1, e2⟩ := P495.markedFillingArea_spec (markOf z)
  have hb := P84.cut_area P70.U3_tutte_of _ w D E (P495.markedLoopRoot_bit _) h
  have hv := (P84.cut_counts P70.U3_tutte_of ((P84.ringCut_iff P70.U3_tutte_of _ w D E).1 h).2.2).1
  have h0 : (0 : ℝ) < 2 * ((markOf z).1.1 : ℕ) := by have := (markOf z).1.1.pos; positivity
  change 0 ≤ blueMass z - _ ∧ blueMass z - _ ≤ _ at hb
  rw [e1, e2]
  refine ⟨by linarith [hb.1], ?_⟩
  have hv' : (S03.diskVolume D : ℝ) + S03.diskVolume E + ((S03.bluePerimeter (ST1.representative (markOf z).1.2.1) (markOf z).2.1 +
      S03.redPerimeter (ST1.representative (markOf z).1.2.1) (markOf z).2.1 : ℕ) : ℝ) = 2 * ((markOf z).1.1 : ℕ) := by
    exact_mod_cast hv
  have h1 : (S03.diskVolume D : ℝ) / (2 * ((markOf z).1.1 : ℕ)) + S03.diskVolume E / (2 * ((markOf z).1.1 : ℕ)) +
      ((S03.bluePerimeter (ST1.representative (markOf z).1.2.1) (markOf z).2.1 +
        S03.redPerimeter (ST1.representative (markOf z).1.2.1) (markOf z).2.1 : ℕ) : ℝ) / (2 * ((markOf z).1.1 : ℕ)) = 1 := by
    rw [← add_div, ← add_div, hv', div_self h0.ne']
  linarith [hb.2]

/-- A mark off the limit loop stays on its side. -/
theorem mark_side {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) {η : ℕ → ParametrizedLoop}
    (hη : ∀ j, Function.Injective (η j)) (hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 L)) {p : ℕ → ST3.Sphere}
    {q : ST3.Sphere} (hp : Tendsto p atTop (𝓝 q)) {b : Bool} (hb : q ∈ S08.sideDomain L b) :
    ∀ᶠ j in atTop, p j ∈ S08.sideDomain (loopOf (η j)) b := by
  let g : ℕ → P192.JordanLoop := fun j => if h3 : (OnePoint.infty : ST3.Sphere) ∉ (loopOf (η j)).trace then
    ⟨loopOf (η j), ⟨η j, rfl, hη j⟩, h3⟩ else ⟨L, hs, hi⟩
  have hg : ∀ᶠ j in atTop, loopOf (η j) = (g j).1 := by
    filter_upwards [hl.eventually (P191.trace_open_plane.mem_nhds hi)] with j h3
    simp only [g, dite_eq_left h3]
  have h4 : Tendsto g atTop (𝓝 ⟨L, hs, hi⟩) := tendsto_subtype_rng.2 (hl.congr' hg)
  filter_upwards [(h4.prodMk_nhds hp).eventually ((P192.isOpen_jordan_side b).mem_nhds hb), hg] with j h6 h7
  rw [h7]; exact h6

/-- The colour of the first mark converges along marked comparisons. -/
theorem blue_bit {z : ℕ → PalmSample} {S : SphereMarked} (hM : MarkedComparison (fun j => markOf (z j)) S) (hG : GoodMarked S)
    (hS : S.2.2 = false) : ∀ᶠ j in atTop, (FirstBlue (z j) ↔ markBlue S) := by
  obtain ⟨H, η, -, -, w, -, r, l, ha, hm, hF, -⟩ := hM
  obtain ⟨hs, ⟨i, hi⟩, hf⟩ := hG
  have h1 := hs.2 i
  have h2 := hf i
  rw [hi] at h1 h2
  set ν : Measure ST3.Sphere := (S.1.1.1.2 : Measure ST3.Sphere)
  let a : Bool → ℝ := fun b => (ν (S08.sideDomain S.2.1 b)).toReal
  have hne : a false ≠ a true := fun h =>
    h2.2.2 ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
  have hsum : a true = 1 - a false := by
    have := congrArg ENNReal.toReal (sides_sum h1.1 h1.2.1 h2.1 true)
    rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
  have f0 : Tendsto (fun j => markedFillingArea (markOf (z j)) false) atTop (𝓝 (a false)) := by
    have := hF false
    simp only [hS] at this
    exact this
  have f1 : Tendsto (fun j => markedFillingArea (markOf (z j)) true) atTop (𝓝 (a true)) := by
    have := hF true
    simp only [hS] at this
    exact this
  have hb : Tendsto (fun j => blueMass (z j)) atTop (𝓝 (a false)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le f0 (by simpa [hsum] using f1.const_sub 1)
      (fun j => (blue_between (z j)).1) fun j => (blue_between (z j)).2
  have hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) := tendsto_iff_dist_tendsto_zero.2 l
  have hinf := hl.eventually (P191.trace_open_plane.mem_nhds h1.2.1)
  obtain ⟨b0, hb0⟩ := side_exists h1.1 h1.2.1 h1.2.2.1
  have hside := mark_side h1.1 h1.2.1 (fun j => (r j).1) hl (hm 0) hb0
  have hneq : ∀ᶠ j in atTop, blueMass (z j) ≠ (placedArea (markOf (z j)).1 (H j) (S08.sideDomain (loopOf (η j)) true)).toReal :=
    (hb.sub (ha true)).eventually_ne (sub_ne_zero.2 hne) |>.mono fun j h => sub_ne_zero.1 h
  filter_upwards [hinf, hside, hneq] with j h3 h4 h5
  obtain ⟨c, hc⟩ := blue_side (r j) h3
  have hc0 : c = false := by
    by_contra hcc
    rw [Bool.not_eq_false] at hcc
    refine h5 ?_
    rw [← hcc, ← hc, blue_image]
  have e : FirstBlue (z j) ↔ H j ((z j).2.1.1.2.val 0) ∈ S08.sideDomain (loopOf (η j)) false := by
    rw [← hc0, ← hc]; exact ((H j).injective.mem_set_image).symm
  rw [e]
  unfold markBlue
  rw [hS, side_unique h1.1 h1.2.1 hb0]
  exact side_unique ⟨η j, rfl, (r j).1⟩ h3 h4

/-- (B) The colour of the first mark passes to the limit. -/
theorem BlueLimit_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : BlueLimit := by
  refine ⟨{z | FirstBlue z}, firstBlue_measurableSet, fun Ω _ x hx i => ?_, fun Ω _ y hy => ?_⟩
  · have hbit : ∀ᵐ ω ∂x.law, (x.limit ω).2.2 = false := by
      obtain ⟨-, -, -, h1, h2, h3, -⟩ := hx
      have h4 : ∀ᵐ v ∂ordinaryContinuumClass, v.1.2.2 = false := by
        have h5 : ∀ᵐ S ∂sphereMarkedLaw.restrict {z | OrdinaryEnds z}, S.2.2 = false :=
          ae_mono (Measure.restrict_mono (fun z hz => hz.1) le_rfl)
            (ae_restrict_mem (s := {z : SphereMarked | z.2.2 = false}) (measurable_snd.snd (measurableSet_singleton false)))
        exact Measure.quasiMeasurePreserving_fst.ae h5
      exact ae_of_ae_map (h1.prodMk h2).aemeasurable (h3.ae_le h4)
    filter_upwards [hx.2.2.2.2.2.2.2.2.1, ordinary_ae hx (good_marked hC h9), hbit] with ω h1 h2 h3
    exact blue_bit (z := fun j => x.finite i j ω) (h1 i).1 h2 h3
  · filter_upwards [hy.1.2.2.2.2.2, free_ae hy (p := fun S => GoodMarked S ∧ S.2.2 = false)
      ((good_marked hC h9).mono fun S h1 h2 => ⟨h1, h2⟩)] with ω h1 h2
    exact blue_bit (z := fun j => y.primary.finite j ω) h1.2.2.2.2.2.2.1 h2.1 h2.2

/-- **Every ordinary extraction has a free surface with the same limits**, from named statements only. -/
theorem OrdinarySurfaceCompanion_of (hf : CriticalFK.I01.SurfaceFamilyExists) (h8 : CriticalFK.I01.P8_5_surface)
    (hP : CriticalFK.S01.P2_9) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) :
    CriticalFK.I01.OrdinarySurfaceCompanion :=
  OrdinarySurfaceCompanion_of_pieces (ReadingLimits_of hC h9) (DistinctAreas_of hC h9) (EndsSplit_of hC h9)
    (SidesLimit_of hC h9) (BlueLimit_of hC h9) (StateFromArea_of hP hC) hf h8

end CriticalFK.P705
#print axioms CriticalFK.P705.OrdinarySurfaceCompanion_of
