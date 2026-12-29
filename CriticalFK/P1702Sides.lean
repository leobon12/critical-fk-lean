import CriticalFK.P1702Area
import CriticalFK.P192Count
import CriticalFK.P1656Stage

/-! P1702: the central loop of the sphere: simple, bounded, without area; the areas of its two sides; clause `filling`, and clause
`central` from the convergence of the central loops alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637 P594

theorem side_off (η : ST3.Loop) (s : Bool) : Disjoint (S08.sideDomain η s) η.trace := by
  refine disjoint_left.2 fun p h1 h2 => ?_
  cases s
  · exact h1 (Or.inl h2)
  · exact connectedComponentIn_subset _ _ h1 h2

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

theorem Ready.regular (h : Ready Φ x q e y) (s : Bool) (a : List ℕ) : RegularDisk (T.disk (Φ.node ((q y).2.2 s) a)) :=
  ((h.good s).1 a).1.1.1

theorem Ready.central_simple (h : Ready Φ x q e y) : (x.sphere y).2.1.IsSimple := by
  obtain ⟨b, h1, -⟩ := h.fits.loops
  have h2 := h.fits.simple.1 (b (.inr ()))
  rw [h1] at h2
  exact h2

theorem Ready.central_bounded (h : Ready Φ x q e y) : (OnePoint.infty : ST3.Sphere) ∉ (x.sphere y).2.1.trace := by
  have h1 := h.fits.sides true
  have h2 : (S08.closureExtension (e y true) '' ball 0 1).Nonempty := ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [h1] at h2
  intro hn
  have h3 : S08.sideDomain (x.sphere y).2.1 true = ∅ := connectedComponentIn_eq_empty (fun h => h hn)
  exact h2.ne_empty h3

theorem Ready.central_open (h : Ready Φ x q e y) (s : Bool) : IsOpen (S08.sideDomain (x.sphere y).2.1 s) :=
  (P192.isOpen_jordan_side s).preimage
    ((continuous_const (y := (⟨_, h.central_simple, h.central_bounded⟩ : P192.JordanLoop))).prodMk continuous_id)

theorem Ready.side_low (h : Ready Φ x q e y) (s : Bool) : ENNReal.ofReal (limArea Φ (q y).2 (sideAddress s []) / Real.exp (2 * x.height y)) ≤
    ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere y).2.1 s) := by
  have hS := (h.central_open s).measurableSet
  have h1 : ENNReal.ofReal (Real.exp (2 * x.height y)) • ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) = P1701.areaSum Φ (q y).2 (e y) :=
    h.fits.area
  have h2 := congrArg (fun μ => μ (S08.sideDomain (x.sphere y).2.1 s)) h1
  have h3 : ENNReal.ofReal (limArea Φ (q y).2 (sideAddress s [])) ≤ P1701.areaSum Φ (q y).2 (e y) (S08.sideDomain (x.sphere y).2.1 s) := by
    unfold P1701.areaSum
    rw [Measure.finsetSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (P170.measurable_closureExtension _) hS, limArea_side]
    have hsub : ball (0 : ℂ) 1 ⊆ S08.closureExtension (e y s) ⁻¹' S08.sideDomain (x.sphere y).2.1 s := fun w hw => by
      have h5 := h.fits.sides s
      exact h5.subset (mem_image_of_mem _ hw)
    have hr := h.regular s []
    have hf : IsFiniteMeasure (rootDisk Φ (q y).2 s).area := by unfold LoopDisk.area; infer_instance
    have e1 : (rootDisk Φ (q y).2 s).area univ = (rootDisk Φ (q y).2 s).area (ball 0 1) := by
      rw [← measure_add_measure_compl (s := ball (0 : ℂ) 1) isOpen_ball.measurableSet]
      have : (rootDisk Φ (q y).2 s).area (ball 0 1)ᶜ = 0 := hr.2.2.1
      rw [this, add_zero]
    have e2 : ENNReal.ofReal (rootDisk Φ (q y).2 s).totalArea = (rootDisk Φ (q y).2 s).area univ :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    have e3 : (q y).2.1 * Φ.size ((q y).2.2 s) [] = (q y).2.1 := mul_one _
    rw [e3, ENNReal.ofReal_mul (sq_nonneg _)]
    change _ * ENNReal.ofReal (rootDisk Φ (q y).2 s).totalArea ≤ _
    rw [e2, e1]
    gcongr
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [← h2] at h3
  have h4 : ENNReal.ofReal (Real.exp (2 * x.height y)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  calc _ ≤ (ENNReal.ofReal (Real.exp (2 * x.height y)))⁻¹ * (ENNReal.ofReal (Real.exp (2 * x.height y)) *
        ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere y).2.1 s)) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h4 ENNReal.ofReal_ne_top, one_mul]

theorem Ready.sides_real (h : Ready Φ x q e y) :
    (∀ s, (((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere y).2.1 s)).toReal =
      limArea Φ (q y).2 (sideAddress s []) / Real.exp (2 * x.height y)) ∧
    ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (x.sphere y).2.1.trace = 0 := by
  let ν : Measure ST1.Sphere := ((x.sphere y).1.1.1.2 : Measure ST1.Sphere)
  let η := (x.sphere y).2.1
  have hm (s : Bool) := (h.central_open s).measurableSet
  have low (s : Bool) : limArea Φ (q y).2 (sideAddress s []) / Real.exp (2 * x.height y) ≤ ν.real (S08.sideDomain η s) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h.side_low s)
  have htot : limArea Φ (q y).2 (sideAddress false []) / Real.exp (2 * x.height y) +
      limArea Φ (q y).2 (sideAddress true []) / Real.exp (2 * x.height y) = 1 := by
    rw [← add_div]
    change (limArea Φ (q y).2 [] + limArea Φ (q y).2 [0]) / _ = 1
    rw [h.total, div_self (Real.exp_pos _).ne']
  have hd := P192.sides_disjoint η false
  have e1 : ν.real (S08.sideDomain η false ∪ S08.sideDomain η true) =
      ν.real (S08.sideDomain η false) + ν.real (S08.sideDomain η true) := measureReal_union hd (hm true)
  have e2 : ν.real (S08.sideDomain η false ∪ S08.sideDomain η true) + ν.real (S08.sideDomain η false ∪ S08.sideDomain η true)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl ((hm false).union (hm true))]; exact probReal_univ
  have e3 : 0 ≤ ν.real (S08.sideDomain η false ∪ S08.sideDomain η true)ᶜ := measureReal_nonneg
  have l1 := low false
  have l2 := low true
  refine ⟨fun s => ?_, ?_⟩
  · change ν.real (S08.sideDomain η s) = _
    cases s <;> linarith
  · have e4 : ν.real (S08.sideDomain η false ∪ S08.sideDomain η true)ᶜ = 0 := by linarith
    have e5 : ν (S08.sideDomain η false ∪ S08.sideDomain η true)ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e4
    refine measure_mono_null (t := (S08.sideDomain η false ∪ S08.sideDomain η true)ᶜ) (fun p (hp : p ∈ η.trace) hn => ?_) e5
    rcases hn with hn | hn
    · exact disjoint_left.1 (side_off η false) hn hp
    · exact disjoint_left.1 (side_off η true) hn hp

/-- **The fillings.** -/
theorem Ready.filling (h : Ready Φ x q e y) (side : Bool) :
    Tendsto (fun j => S09.markedFillingArea (x.finiteMarked j y) side) atTop
      (𝓝 (((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere y).2.1 side)).toReal) := by
  rw [h.sides_real.1 side]; exact h.fillingLimit side

/-- **Mesh.** -/
theorem Ready.flagMesh (h : Ready Φ x q e y) :
    S09.placedFlagMesh (fun j => (x.finiteMarked j y).1) (x.primary.placement y) := (P661.cells_of h.placed).2

/-- The central loop of the finite map j, placed. -/
def centralLoop (x : RawSurfaceData Y) (y : Y) (j : ℕ) : ST3.ParametrizedLoop :=
  P1656.loopH (x.primary.finite j y) (x.primary.placement y j) (markedLoop (x.primary.finite j y)).loop

/-- **The central loop**, once the finite central loops converge. -/
theorem Ready.central (h : Ready Φ x q e y)
    (hl : Tendsto (fun j => ST3.dLoop (ST3.loopOf (centralLoop x y j)) (x.sphere y).2.1) atTop (𝓝 0)) :
    ∃ η : ℕ → ST3.ParametrizedLoop, (∀ j, Function.Injective (η j) ∧ range (η j) =
      x.primary.placement y j '' ST1.interfaceTrace (ST1.representative (x.primary.finite j y).2.1.1.1).1.val
        (ST1.representative (x.primary.finite j y).2.1.1.1).2 (markedLoop (x.primary.finite j y)).loop) ∧
    Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) (x.sphere y).2.1) atTop (𝓝 0) ∧
    ∀ side, Tendsto (fun j => (S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j)
        (S08.sideDomain (ST3.loopOf (η j)) side)).toReal) atTop
      (𝓝 (((x.sphere y).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere y).2.1 side)).toReal) := by
  refine ⟨centralLoop x y, fun j => ⟨P1656.loopH_injective _ _ _, P1656.loopH_range _ _ _⟩, hl, fun side => ?_⟩
  have : ∀ j, IsProbabilityMeasure (S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j)) :=
    fun j => P191.placed_probability _ _
  exact P191.side_areas h.area (fun j => ⟨_, rfl, P1656.loopH_injective _ _ _⟩) h.central_simple h.central_bounded
    h.sides_real.2 (tendsto_iff_dist_tendsto_zero.2 hl) side

end one
end CriticalFK.P1702
#print axioms CriticalFK.P1702.Ready.central
#print axioms CriticalFK.P1702.Ready.filling
