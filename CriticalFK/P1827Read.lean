import CriticalFK.P1827Colour
import CriticalFK.P1437

/-! P1827: Borel readers. The real field gives the state and the height; field and walls give the area of the blue side of
the most even loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open I01 S10 P705

/-- The critical area of a plane field off the marks. -/
def fieldArea (h : PlaneField) : Measure ℂ := S01.criticalChaos (restrictField S01.sampledPlaneWindow h)

theorem fieldArea_measurable : Measurable fieldArea :=
  (P53.measurable_criticalChaos _).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem fieldArea_shift (h : PlaneField) (c : ℝ) : fieldArea (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) • fieldArea h := by
  unfold fieldArea
  rw [P02.restrictField_shift_general le_top, P53.criticalChaos_shift]

/-- **State and height from the real field.** -/
theorem exists_real_reader : ∃ r : PlaneField → ST2.State × ℝ, Measurable r ∧
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ c : ℝ, r (shift (ST2.localField 2 s.1) c) = (s, c) := by
  have hP := P1437.sphere_area_input
  obtain ⟨ρ, hρ, h1⟩ := state_reader hP
  have hpt : Measurable (pt : ℂ → ST2.Sphere) := pt_embedding.measurable
  let T : PlaneField → ℝ≥0∞ := fun h => fieldArea h univ
  have hT : Measurable T := (Measure.measurable_coe MeasurableSet.univ).comp fieldArea_measurable
  have hm : Measurable fun h => ((T h)⁻¹ • fieldArea h).map pt := by
    refine (Measure.measurable_map _ hpt).comp (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hT.inv.mul ((Measure.measurable_coe hA).comp fieldArea_measurable)
  refine ⟨fun h => (ρ (ST2.probabilityVersion (((T h)⁻¹ • fieldArea h).map pt)), Real.log (T h).toReal / 2),
    (hρ.comp (P11.measurable_probabilityVersion.comp hm)).prodMk ((Real.measurable_log.comp hT.ennreal_toReal).div_const 2), ?_⟩
  filter_upwards [h1, hP.2.2.2.2.1, hP.2.1.equals_nu, hP.2.1.no_atoms] with s a b c d e
  have hfin : ST2.marks.Finite := Set.finite_range _
  have hmarks : ST2.criticalArea s.1 ST2.marks = 0 := by
    rw [← biUnion_of_singleton ST2.marks]
    exact (measure_biUnion_null_iff hfin.countable).2 fun x _ => d x
  have h2 : (fieldArea (ST2.localField 2 s.1)).map pt = (s.2 : Measure ST2.Sphere) := by
    refine Eq.trans b ?_
    rw [← c]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact measure_eq_zero_iff_ae_notMem.1 hmarks
  have h3 : fieldArea (ST2.localField 2 s.1) univ = 1 := by
    have := congrArg (fun m : Measure ST2.Sphere => m univ) h2
    simp only [Measure.map_apply hpt MeasurableSet.univ, preimage_univ] at this
    rw [this]; exact measure_univ
  have h4 : T (shift (ST2.localField 2 s.1) e) = ENNReal.ofReal (Real.exp (2 * e)) := by
    simp only [T, fieldArea_shift, Measure.smul_apply, h3, smul_eq_mul, mul_one]
  have hpos : 0 < Real.exp (2 * e) := Real.exp_pos _
  refine Prod.ext ?_ ?_
  · change ρ _ = s
    rw [h4, fieldArea_shift, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top, one_smul, h2]
    have : ST2.probabilityVersion (s.2 : Measure ST2.Sphere) = s.2 := by
      have hp : IsProbabilityMeasure (s.2 : Measure ST2.Sphere) := inferInstance
      exact dite_eq_left hp
    rw [this]; exact a
  · change Real.log (T _).toReal / 2 = e
    rw [h4, ENNReal.toReal_ofReal hpos.le, Real.log_exp]; ring

/-! The number. -/

def wallEven (ν : Measure ST3.Sphere) (W : S10.Wall) : ℝ≥0∞ := min (ν (W.side .left)) (ν (W.side .right))

/-- Area of the side with datum 0 modulo 4. -/
def wallBlueArea (ν : Measure ST3.Sphere) (W : S10.Wall) : ℝ≥0∞ :=
  if Zero4 (W.datum .left) then ν (W.side .left) else ν (W.side .right)

def Best (ν : Measure ST3.Sphere) (S : WallSystem) (n : ℕ) : Prop :=
  (S n).isSome = true ∧ ∀ k, (S k).isSome = true → wallEven ν (selectedWall S k) ≤ wallEven ν (selectedWall S n)

/-- The blue area of the most even wall. -/
def blueReader (ν : Measure ST3.Sphere) (S : WallSystem) : ℝ≥0∞ :=
  ⨆ n, if Best ν S n then wallBlueArea ν (selectedWall S n) else 0

theorem blueReader_eq {ν : Measure ST3.Sphere} {S : WallSystem} (hS : ValidSystem false S) {W : S10.Wall} (hW : Occurs S W)
    (h : ∀ V, Occurs S V → V.loop ≠ W.loop → wallEven ν V < wallEven ν W) : blueReader ν S = wallBlueArea ν W := by
  have sel {n V} (hn : S n = some V) : selectedWall S n = V := by simp [selectedWall, hn]
  have key : ∀ n, Best ν S n → selectedWall S n = W := by
    rintro n ⟨h1, h2⟩
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨m, hm⟩ := hW
    have h3 := h2 m (by simp [hm])
    rw [sel hV, sel hm] at h3
    rw [sel hV]
    by_contra hc
    refine absurd h3 (not_le.2 (h V ⟨n, hV⟩ fun e => hc ?_))
    exact P357.occ_eq hS ⟨n, hV⟩ ⟨m, hm⟩ e
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · split_ifs with hn
    · rw [key n hn]
    · exact bot_le
  · obtain ⟨m, hm⟩ := id hW
    have hb : Best ν S m := by
      refine ⟨by simp [hm], fun k hk => ?_⟩
      obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hk
      rw [sel hV, sel hm]
      by_cases e : V.loop = W.loop
      · rw [P357.occ_eq hS ⟨k, hV⟩ hW e]
      · exact (h V ⟨k, hV⟩ e).le
    refine le_iSup_of_le m ?_
    rw [ite_eq_left hb, sel hm]

theorem wallMass_measurable {X : Type*} [MeasurableSpace X] {ν : X → Measure ST3.Sphere} (hν : Measurable ν)
    (hf : ∀ x, IsProbabilityMeasure (ν x)) {S : X → WallSystem} (hS : Measurable S) (n : ℕ) (s : Side) :
    Measurable fun x => ν x ((selectedWall (S x) n).side s) := by
  let := P12.loop_secondCountable
  let K : Kernel X ST3.Sphere := ⟨ν, hν⟩
  have hK : IsMarkovKernel K := ⟨hf⟩
  have hc := P206.measurable_wallCode.comp ((P203.measurable_selectedWall n).comp
    (hS.comp (measurable_fst : Measurable (Prod.fst : X × ST3.Sphere → X))))
  have h1 : MeasurableSet {p : X × ST3.Sphere | p.2 ∈ connectedComponentIn (selectedWall (S p.1) n).loop.traceᶜ
      (selectedWall (S p.1) n).leftPoint} := P704.component_measurable hc.fst hc.snd.fst measurable_snd
  have h2 : MeasurableSet {p : X × ST3.Sphere | p.2 ∈ (selectedWall (S p.1) n).loop.trace} :=
    (hc.fst.prodMk measurable_snd) P170.measurableSet_trace
  cases s
  · exact Kernel.measurable_kernel_prodMk_left (κ := K) h1
  · exact Kernel.measurable_kernel_prodMk_left (κ := K) (h2.compl.diff h1)

theorem blueReader_measurable {X : Type*} [MeasurableSpace X] {ν : X → Measure ST3.Sphere} (hν : Measurable ν)
    (hf : ∀ x, IsProbabilityMeasure (ν x)) {S : X → WallSystem} (hS : Measurable S) :
    Measurable fun x => blueReader (ν x) (S x) := by
  have hm := wallMass_measurable hν hf hS
  have he (n) : Measurable fun x => wallEven (ν x) (selectedWall (S x) n) := (hm n .left).min (hm n .right)
  have hs (n) : MeasurableSet {x | (S x n).isSome = true} := hS (P203.measurableSet_wallSlot n)
  have hb (n) : MeasurableSet {x | Best (ν x) (S x) n} := by
    have : {x | Best (ν x) (S x) n} = {x | (S x n).isSome = true} ∩ ⋂ k, ({x | (S x k).isSome = true}ᶜ ∪
        {x | wallEven (ν x) (selectedWall (S x) k) ≤ wallEven (ν x) (selectedWall (S x) n)}) := by
      ext x; simp only [Best, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [this]
    exact (hs n).inter (MeasurableSet.iInter fun k => (hs k).compl.union (measurableSet_le (he k) (he n)))
  have hz (n) : MeasurableSet {x | Zero4 ((selectedWall (S x) n).datum .left)} := by
    have h3 : Measurable fun x => (selectedWall (S x) n).level :=
      (P206.measurable_wallCode.comp ((P203.measurable_selectedWall n).comp hS)).snd.snd
    exact h3 (MeasurableSet.of_discrete (s := {l : ℤ | Zero4 (sideHeight (integerHeight l) .left)}))
  exact Measurable.iSup fun n => Measurable.ite (hb n) (Measurable.ite (hz n) (hm n .left) (hm n .right)) measurable_const

end CriticalFK.P1827
#print axioms CriticalFK.P1827.exists_real_reader
#print axioms CriticalFK.P1827.blueReader_measurable
#print axioms CriticalFK.P1827.blueReader_eq
