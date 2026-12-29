import CriticalFK.P1817Mirror
import CriticalFK.P266Measure
import CriticalFK.P418Finite
import CriticalFK.P547Uniformization
import CriticalFK.P495CutArea
import CriticalFK.P539Sides

/-! P1817: the reflection of the flags is conformal, keeps the area, and exchanges the two sides of a loop. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1817
open ST1

variable {n : ℕ+} {x y : Decorated n} (m : Mirror x y)

/-- The sixth root of unity. -/
def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem om_norm : ‖om‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [om, div_pow, this]; norm_num

/-- The reflection of the plane. -/
def refl (z : ℂ) : ℂ := star om * star z + om

theorem coordinate_turn (p : Triangle) : triangleCoordinate (turn p) = refl (triangleCoordinate p) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [P84.coordinate_re]
    simp only [refl, om, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, P84.coordinate_re,
      P84.coordinate_im, turn]
    linear_combination (p.val.2 / 4) * h3
  · rw [P84.coordinate_im]
    simp only [refl, om, Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, P84.coordinate_re,
      P84.coordinate_im, turn]
    ring

theorem oriented_turn {t u : ST1.Flag n} (h : u.2 = !t.2) (p : Triangle) :
    orientedCoordinate u (turn p) = (if t.2 then star om else om) * orientedCoordinate t p + (if t.2 then om else star om) := by
  unfold orientedCoordinate
  rw [h, coordinate_turn, refl]
  cases t.2 <;> simp

theorem Mirror.conf_cone {z : FlagSphere x.1.val} (hz : z ∈ conePoints x.1.val) : m.conf z ∈ conePoints y.1.val := by
  obtain ⟨t, i, rfl⟩ := hz
  have : ∃ j, turn (triangleCorner i) = triangleCorner j := by
    fin_cases i
    · exact ⟨2, Subtype.ext (by simp [turn, triangleCorner])⟩
    · exact ⟨1, Subtype.ext (by simp [turn, triangleCorner])⟩
    · exact ⟨0, Subtype.ext (by simp [turn, triangleCorner])⟩
  obtain ⟨j, hj⟩ := this
  exact ⟨m.Q t, j, by rw [m.conf_apply, hj]⟩

def Mirror.pullFlat (c : FlatChart y.1.val) : FlatChart x.1.val where
  chart := m.conf.transOpenPartialHomeomorph c.chart
  regular := fun _ hx hc => c.regular hx (m.conf_cone hc)
  flat := by
    intro t p hp hpos
    have hpos' : ∀ i, 0 < barycentric (turn p) i := by
      have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
      change 0 < 1 - p.val.1 - p.val.2 at h0
      change 0 < p.val.1 at h1
      change 0 < p.val.2 at h2
      intro i; fin_cases i
      · change 0 < 1 - p.val.1 - (1 - p.val.1 - p.val.2); linarith
      · exact h1
      · exact h0
    obtain ⟨a, b, ha, U, hU, hpU, hq⟩ := c.flat (m.Q t) (turn p) hp hpos'
    refine ⟨a * (if t.2 then star om else om), a * (if t.2 then om else star om) + b, ?_, turn ⁻¹' U,
      hU.preimage turn_continuous, hpU, fun q hqU => ?_⟩
    · rw [norm_mul, ha, one_mul]; split_ifs <;> simp [om_norm]
    · obtain ⟨h1, h2⟩ := hq (turn q) hqU
      refine ⟨h1, ?_⟩
      change c.chart (flagInclusion y.1.val (m.Q t) (turn q)) = _
      rw [h2, oriented_turn (m.bit t)]; ring

def Mirror.pushConformal (c : ConformalChart x.1.val) : ConformalChart y.1.val where
  chart := m.conf.symm.transOpenPartialHomeomorph c.chart
  compatible := fun d => c.compatible (m.pullFlat d)

theorem Mirror.uniformization {f : FlagSphere y.1.val ≃ₜ Sphere} (hf : IsConformalUniformization y.1.val f) :
    IsConformalUniformization x.1.val (m.conf.trans f) :=
  ⟨⟨_, rfl⟩, fun c => hf.2 (m.pushConformal c)⟩

/-- The marks in the dual map. -/
def Mirror.marks (p : MarkTriple x.1.val) : MarkTriple y.1.val := ⟨fun i => m.conf (p.val i), m.conf.injective.comp p.2⟩

/-- The normalized uniformizations are the same. -/
theorem Mirror.uniform (p : MarkTriple x.1.val) (z : FlagSphere x.1.val) :
    ST4.uniformization y.1 (m.marks p) (m.conf z) = ST4.uniformization x.1 p z := by
  have h1 := P418.uniformization_spec y.1 (m.marks p)
  have h2 := P418.uniformization_spec x.1 p
  obtain ⟨⟨⟨f, hf⟩, h3⟩, h4⟩ := h1
  have h5 : IsNormalized x.1.val p (m.conf.trans f) := by
    refine ⟨m.uniformization ⟨⟨f, rfl⟩, ?_⟩, fun i => ?_⟩
    · rw [hf]; exact h3
    · rw [← h4 i, ← hf]; rfl
  have h6 : (ST4.uniformization x.1 p : FlagSphere x.1.val → Sphere) = m.conf.trans f :=
    P547.normalizedUniformization_exists_unique x.1 p |>.unique h2 h5
  rw [h6, ← hf]; rfl

/-! Area. -/

theorem refl_volume (s : Set ℂ) : volume (refl '' s) = volume s := by
  let c : Circle := ⟨star om, by simp [Submonoid.unitSphere, om_norm]⟩
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation c)
  have h : refl '' s = (fun z => z + om) '' (e '' s) := by
    rw [image_image]; rfl
  rw [h, image_add_right, measure_preimage_add_right, e.image_eq_preimage_symm]
  exact e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv) s

theorem turn_area : triangleArea.map turn = triangleArea := by
  ext s hs
  rw [Measure.map_apply turn_continuous.measurable hs, P84.triangleArea_apply, P84.triangleArea_apply]
  congr 1
  have : triangleCoordinate '' (turn ⁻¹' s) = refl '' (triangleCoordinate '' s) := by
    rw [image_image]
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨turn p, hp, (coordinate_turn (turn p)).symm.trans (by rw [turn_turn])⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨turn p, by simpa [turn_turn] using hp, coordinate_turn p⟩
  rw [this, refl_volume]

theorem Mirror.area : (ST1.area x.1.val).map m.conf = ST1.area y.1.val := by
  ext s hs
  have hm := m.conf.continuous.measurable
  rw [Measure.map_apply hm hs, P84.area_apply _ (hm hs), P84.area_apply _ hs]
  congr 1
  rw [← Equiv.sum_comp m.Q fun t => triangleArea (flagInclusion y.1.val t ⁻¹' s)]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← turn_area, Measure.map_apply turn_continuous.measurable ((P84.inclusion_continuous _ _).measurable hs)]
  rfl

/-! The two sides of a loop. -/

/-- The corner f of a flag of the loop is off the loop and not on its blue side. -/
theorem red_corner (M : ST1.F n) (L : Interface (representative M).1.val (representative M).2) (u : ST1.Flag n)
    (hu : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk u = L) :
    flagInclusion (representative M).1.val u (triangleCorner 2) ∉ interfaceTrace (representative M).1.val (representative M).2 L ∧
      flagInclusion (representative M).1.val u (triangleCorner 2) ∉ S03.blueSide (representative M) L := by
  obtain ⟨t, htL, ht⟩ : ∃ t : ST1.Flag n, P84.comp (representative M) t = L ∧ t.2 = false := by
    cases h : u.2
    · exact ⟨u, hu, h⟩
    · exact ⟨across (representative M).1.val 1 u, (P84.comp_one _ u).trans hu, by rw [P70.across_bit, h]; rfl⟩
  obtain ⟨w, D, E, hw⟩ := (P84.cut_exists (representative M) (P84.side_facts P70.U3_tutte_of M) ht rfl rfl)
  have hcut : P84.CutAt M t w D E := hw
  obtain ⟨A, B, bl, -, -, -, -, hS, -⟩ := P84.sides_of_cut P70.U3_tutte_of hcut
  have H := hS ht
  rw [htL] at H
  generalize representative M = N at *
  obtain ⟨R, S, hR, hSo, hRS, hc, hm⟩ := P84.regions H
  have hnt : flagInclusion N.1.val u (triangleCorner 2) ∉ interfaceTrace N.1.val N.2 L := by
    rintro ⟨v, hv, s, e⟩
    have h1 := P84.glue_lift N (Q := fun q => P84.comp N q.1 = L ∧ P191.OnSegment N q.1 q.2)
      (fun u p i hp hq => P191.segment_step N _ u p i hp hq) (Quotient.exact e)
    have h2 := (h1.mpr ⟨hv, P191.onSegment_point N v s⟩).2
    unfold P191.OnSegment at h2
    split_ifs at h2 <;> simp [triangleCorner] at h2
  have hnR : flagInclusion N.1.val u (triangleCorner 2) ∉ R := by
    intro h2
    rcases (hm _ _).1 h2 with h3 | ⟨-, h3⟩
    · exact H.al _ h3 hu
    · unfold P84.BlueP at h3
      split_ifs at h3 <;> simp [triangleCorner] at h3 <;> norm_num at h3
  refine ⟨hnt, fun h => hnR ?_⟩
  have h0 : flagInclusion N.1.val L.out (triangleCorner 0) ∈ R :=
    (hm _ _).2 (Or.inr ⟨L.out_eq, by unfold P84.BlueP; split_ifs <;> simp [triangleCorner]⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hSo hRS
    (by rw [← hc]; exact connectedComponentIn_subset _ _) ⟨_, mem_connectedComponentIn (P539.corner_off N L _), h0⟩ h

/-- The side of the loop which contains the corner f of its flags, seen through the second map, is the blue side of the dual. -/
theorem Mirror.blueSide (L : Interface x.1.val x.2) : ∃ u, (interfaceGraph x.1.val x.2).connectedComponentMk u = L ∧
    S03.blueSide y (m.loops L) = m.bend '' connectedComponentIn (interfaceTrace x.1.val x.2 L)ᶜ
      (flagInclusion x.1.val u (triangleCorner 2)) := by
  obtain ⟨u, hu⟩ := m.Q.surjective (m.loops L).out
  have h1 : m.bend (flagInclusion x.1.val u (triangleCorner 2)) = flagInclusion y.1.val (m.loops L).out (triangleCorner 0) := by
    rw [m.bend_apply, hu, S48.swapCorners_corner_two]
  refine ⟨u, (m.loops_iff u L).1 (by rw [hu]; exact (m.loops L).out_eq), ?_⟩
  have h2 : flagInclusion x.1.val u (triangleCorner 2) ∈ (interfaceTrace x.1.val x.2 L)ᶜ := by
    intro h
    refine P539.corner_off y (m.loops L) (m.loops L).out ?_
    rw [← h1, ← m.trace]; exact mem_image_of_mem _ h
  rw [m.bend.image_connectedComponentIn h2, h1, image_compl_eq m.bend.bijective, m.trace]
  rfl

end CriticalFK.P1817
