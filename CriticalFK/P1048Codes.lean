import CriticalFK.P1048Arc
import CriticalFK.P995Outline
import CriticalFK.P891Codes

/-! P1048, part 4: welded arcs are read by two continuous functions on the closed unit half-disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P1048
open P721 S49 ST3

/-- The unit half-disk, its closure and its flat edge. -/
def hd : Window := halfBallW 0 1
def Dc : Set ℂ := Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im}
def Jh : Set ℝ := Ioo (-1) 1

theorem flat_hd : FlatEdge hd Jh := by
  have h := S03A9A.flat_half 0 1
  rwa [show Ioo ((0 : ℝ) - 1) (0 + 1) = Jh by unfold Jh; norm_num] at h

theorem mem_hd {z : ℂ} : z ∈ points hd ↔ ‖z‖ < 1 ∧ 0 < z.im := by
  change z ∈ Metric.ball ((0 : ℝ) : ℂ) 1 ∧ 0 < z.im ↔ _
  rw [Complex.ofReal_zero, mem_ball_zero_iff]

theorem mem_Dc {z : ℂ} : z ∈ Dc ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by
  change z ∈ Metric.closedBall 0 1 ∧ _ ↔ _
  rw [mem_closedBall_zero_iff]; rfl

theorem hd_Dc : points hd ⊆ Dc := fun _ hz => mem_Dc.2 ⟨(mem_hd.1 hz).1.le, (mem_hd.1 hz).2.le⟩

theorem real_Dc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (t : ℂ) ∈ Dc :=
  mem_Dc.2 ⟨by rw [Complex.norm_real]; exact abs_le.2 ht, (Complex.ofReal_im t).ge⟩

theorem compact_Dc : IsCompact Dc := (isCompact_closedBall _ _).inter_right
  (isClosed_le continuous_const Complex.continuous_im)

theorem union_Dc : points hd ∪ onLine Jh ⊆ Dc := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  exacts [hd_Dc hz, real_Dc (Ioo_subset_Icc_self ht)]

instance : CompactSpace Dc := isCompact_iff_compactSpace.1 compact_Dc

abbrev HalfCode := C(Dc, ℂ)
instance : MeasurableSpace HalfCode := borel _
instance : BorelSpace HalfCode := ⟨rfl⟩

def side (f : HalfCode) : ℂ → ℂ := Pf.S23_T1.ext f

theorem side_coe (f : HalfCode) (z : Dc) : side f z = f z := Pf.S23_T1.ext_coe f z

theorem side_cont (f : HalfCode) : ContinuousOn (side f) Dc := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (side_coe f z).symm

def halfGood : Set HalfCode := {f | DifferentiableOn ℂ (side f) (points hd) ∧
  Function.Injective f ∧ MapsTo (side f) Dc (ring 0)}

theorem side_inj {f : HalfCode} (hf : f ∈ halfGood) : InjOn (side f) Dc :=
  (Pf.S23_T1.injOn_ext_iff f).2 hf.2.1

theorem side_conf {f : HalfCode} (hf : f ∈ halfGood) : Conf (side f) hd pWin :=
  ⟨hf.1, (side_inj hf).mono hd_Dc, by
    rw [P615.points_ringWin]; exact hf.2.2.mono_left hd_Dc⟩

/-- The boundary length on the edge of the half-disk, and the arc. -/
def len (h : PField) (f : HalfCode) : Measure ℝ :=
  ENNReal.ofReal (S04.boundaryScale 2) • S04.boundaryCritical hd Jh (chg 2 hd (side f) h)
def arc (f : HalfCode) : Set ℂ := (fun x : ℝ => side f x) '' Jh

def Edges (f g : HalfCode) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (-1 : ℝ) 1, side g t = side f s) ∧
  (∀ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, side f s = side g t) ∧
  (side f (-1 : ℝ) = side g (-1 : ℝ) ∧ side f (1 : ℝ) = side g (1 : ℝ) ∨
    side f (-1 : ℝ) = side g (1 : ℝ) ∧ side f (1 : ℝ) = side g (-1 : ℝ))

/-- Two codes welded along a common arc of the loop. -/
structure Weld (h : PField) (L : Loop) (f g : HalfCode) : Prop where
  inner : MapsTo (side f) (points hd) (inside L)
  outer : MapsTo (side g) (points hd) (outside pWin L)
  trace : ∀ t ∈ Icc (-1 : ℝ) 1, side f t ∈ flat L.trace
  edges : Edges f g
  cgf : P291.CG Jh (chg 2 hd (side f) h)
  cgg : P291.CG Jh (chg 2 hd (side g) h)
  push : len h f univ < ⊤ ∧ len h g univ < ⊤ ∧
    (len h f).map (fun x : ℝ => side f x) = (len h g).map (fun x : ℝ => side g x)

theorem real_side {f : HalfCode} (hf : f ∈ halfGood) :
    InjOn (fun x : ℝ => side f x) (Icc (-1) 1) := fun _ hs _ ht he =>
  Complex.ofReal_injective (side_inj hf (real_Dc hs) (real_Dc ht) he)

theorem arc_subset {f g : HalfCode} (hf : f ∈ halfGood) (h : Edges f g) : arc f ⊆ arc g := by
  rintro _ ⟨s, hs, rfl⟩
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨t, ht, he⟩ := h.1 s hs'
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have n1 : side f s ≠ side f (1 : ℝ) := fun h => hs.2.ne (real_side hf hs' h1 h)
  have n2 : side f s ≠ side f (-1 : ℝ) := fun h => hs.1.ne' (real_side hf hs' h2 h)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  · rintro rfl
    rcases h.2.2 with h | h
    exacts [n2 (he.symm.trans h.1.symm), n1 (he.symm.trans h.2.symm)]
  · rintro rfl
    rcases h.2.2 with h | h
    exacts [n1 (he.symm.trans h.2.symm), n2 (he.symm.trans h.1.symm)]

theorem Edges.symm {f g : HalfCode} (h : Edges f g) : Edges g f :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.2.symm, h.1.symm⟩⟩

/-- A good code with genuine convergence is a flat side. -/
def toSide {h : PField} {D : Set ℂ} {f : HalfCode} (hf : f ∈ halfGood)
    (hD : MapsTo (side f) (points hd) D) (hc : P291.CG Jh (chg 2 hd (side f) h)) :
    FlatSide h D (arc f) where
  W := hd
  I := Jh
  edge := flat_hd
  f := side f
  conf := side_conf hf
  maps := hD
  cont := (side_cont f).mono union_Dc
  inj := (side_inj hf).mono union_Dc
  image := rfl
  good := hc

/-- Evaluation of a code, extended by zero, is Borel in the code and the point together. -/
theorem measurable_ext_joint {Ω : Set ℂ} (mΩ : MeasurableSet Ω) [LocallyCompactSpace Ω]
    [MeasurableSpace C(Ω, ℂ)] [BorelSpace C(Ω, ℂ)] :
    Measurable fun p : C(Ω, ℂ) × ℂ => Pf.S23_T1.ext p.1 p.2 := by
  have hs : MeasurableSet {p : C(Ω, ℂ) × ℂ | p.2 ∈ Ω} := mΩ.preimage measurable_snd
  have h1 : Continuous fun p : {p : C(Ω, ℂ) × ℂ | p.2 ∈ Ω} =>
      p.val.1 (⟨p.val.2, p.property⟩ : Ω) :=
    continuous_eval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  exact Measurable.dite (s := {p : C(Ω, ℂ) × ℂ | p.2 ∈ Ω}) h1.measurable
    (g := fun _ => (0 : ℂ)) measurable_const hs

theorem side_joint : Measurable fun p : HalfCode × ℂ => side p.1 p.2 :=
  measurable_ext_joint compact_Dc.measurableSet

theorem side_measurable (f : HalfCode) : Measurable (side f) :=
  side_joint.comp measurable_prodMk_left

theorem map_len (h : PField) (f : HalfCode) : (len h f).map (fun x : ℝ => side f x) =
    ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical hd Jh (chg 2 hd (side f) h)).map (fun x : ℝ => side f x) :=
  Measure.map_smul _ ((side_measurable f).comp Complex.measurable_ofReal).aemeasurable

theorem weldArc_of {h : PField} {L : Loop} {f g : HalfCode} (hf : f ∈ halfGood) (hg : g ∈ halfGood)
    (H : Weld h L f g) : WeldArc h L (arc f) := by
  have he : arc g = arc f := Subset.antisymm (arc_subset hg H.edges.symm) (arc_subset hf H.edges)
  refine Or.inr ⟨?_, toSide hf H.inner H.cgf, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact H.trace t (Ioo_subset_Icc_self ht)
  · suffices key : ∀ B, arc g = B → ∃ v : FlatSide h (outside pWin L) B,
        (toSide hf H.inner H.cgf).length = v.length from key _ he
    rintro _ rfl
    refine ⟨toSide hg H.outer H.cgg, ?_⟩
    have h1 := H.push.2.2
    rwa [map_len, map_len] at h1

/-! ## A flat side cut to a small half-disk -/

def aff (x r : ℝ) (z : ℂ) : ℂ := x + r * z

theorem aff_real (x r t : ℝ) : aff x r t = ((x + r * t : ℝ) : ℂ) := by simp [aff]

theorem aff_Icc {x r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => x + r * t) '' Icc (-1) 1 = Icc (x - r) (x + r) := by
  have := Set.image_affine_Icc' hr x (-1) 1
  simp only [add_comm x]; rw [this]; congr 1 <;> ring

theorem aff_Ioo {x r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => x + r * t) '' Jh = Ioo (x - r) (x + r) := by
  have := Set.image_affine_Ioo hr x (-1) 1
  simp only [add_comm x]; rw [Jh, this]; congr 1 <;> ring

/-- What the cut of a flat side at a real interval gives. -/
structure Cut {h : PField} {D A : Set ℂ} (u : FlatSide h D A) (x r : ℝ) (f : HalfCode) : Prop where
  good : f ∈ halfGood
  eq : ∀ z ∈ Dc, side f z = u.f (aff x r z)
  maps : MapsTo (side f) (points hd) D
  cg : P291.CG Jh (chg 2 hd (side f) h)
  fin : len h f univ < ⊤
  map : (len h f).map (fun t : ℝ => side f t) =
    u.length.restrict ((fun t : ℝ => u.f t) '' Ioo (x - r) (x + r))

theorem exists_cut {h : PField} {D A : Set ℂ} (u : FlatSide h D A) (hD : D ⊆ ring 0)
    (hA : A ⊆ ring 0) {x r : ℝ} (hr : 0 < r) (hW : ∀ z : ℂ, ‖z - x‖ ≤ r → 0 < z.im → z ∈ points u.W)
    (hI : Icc (x - r) (x + r) ⊆ u.I) : ∃ f, Cut u x r f := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have im z : (aff x r z).im = r * z.im := by simp [aff]
  have nm z : ‖aff x r z - x‖ = r * ‖z‖ := by
    rw [aff, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have mW : MapsTo (aff x r) (points hd) (points u.W) := fun z hz => by
    have hz := mem_hd.1 hz
    exact hW _ (by rw [nm]; nlinarith) (by rw [im]; exact mul_pos hr hz.2)
  have mI {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : x + r * t ∈ u.I :=
    hI (aff_Icc hr ▸ mem_image_of_mem _ ht)
  have mD : MapsTo (aff x r) Dc (points u.W ∪ onLine u.I) := fun z hz => by
    have hz := mem_Dc.1 hz
    rcases hz.2.lt_or_eq with h1 | h1
    · exact Or.inl (hW _ (by rw [nm]; nlinarith) (by rw [im]; exact mul_pos hr h1))
    · have h2 : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h1.symm)
      right
      rw [h2, aff_real]
      refine ⟨_, mI (abs_le.1 ?_), rfl⟩
      rw [h2, Complex.norm_real] at hz; exact hz.1
  have ca : Continuous (aff x r) := by unfold aff; fun_prop
  have ia : Function.Injective (aff x r) := fun z w he =>
    mul_left_cancel₀ hrc (add_left_cancel he)
  have cu : ContinuousOn (u.f ∘ aff x r) Dc := u.cont.comp ca.continuousOn mD
  let f : HalfCode := Pf.S23_T1.res _ cu
  have he : EqOn (side f) (u.f ∘ aff x r) Dc := Pf.S23_T1.eqOn_ext_res cu
  have heh := he.mono hd_Dc
  have hf : f ∈ halfGood := by
    refine ⟨DifferentiableOn.congr (u.conf.diff.comp ?_ mW) heh, ?_, ?_⟩
    · unfold aff; fun_prop
    · intro z w hz
      exact Subtype.ext (ia (u.inj (mD z.2) (mD w.2) hz))
    · intro z hz
      rw [he hz]
      rcases mD hz with h1 | ⟨t, ht, h1⟩
      · exact hD (u.maps h1)
      · exact hA (u.image.subset ⟨t, ht, congrArg u.f h1⟩)
  have cm : Conf (aff x r) hd u.W := ⟨by unfold aff; fun_prop, ia.injOn, mW⟩
  have ec : EdgeChart (aff x r) hd u.W Jh u.I (fun t => x + r * t) :=
    ⟨cm, flat_hd, fun t ht => ⟨mI (Ioo_subset_Icc_self ht), by
      rw [← aff_real]; exact ca.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  obtain ⟨g1, g2⟩ := P291.cg_chart u.edge u.good ec
  rw [chg_comp 2 u.conf cm, S03S2.chg_congr' 2 heh.symm h] at g1 g2
  have mD' : MapsTo (side f) (points hd) D := fun z hz => by rw [heh hz]; exact u.maps (mW hz)
  let s : FlatSide h D (arc f) := toSide hf mD' g1
  let p : P893.Patch s u :=
    { W := hd, sub := le_rfl, I := Jh, edge := flat_hd, subset := subset_rfl
      ψ := aff x r, g := fun t => x + r * t, chart := ec, bulk := heh.symm
      boundary := fun t ht => by
        change u.f ((x + r * t : ℝ) : ℂ) = side f t
        rw [he (real_Dc (Ioo_subset_Icc_self ht)), Function.comp_apply, aff_real] }
  have hp : p.arc = arc f := rfl
  have ha : arc f = (fun t : ℝ => u.f t) '' Ioo (x - r) (x + r) := by
    rw [← aff_Ioo hr, image_image]
    exact image_congr fun t ht => (p.boundary t ht).symm
  have h1 := P995.Gap2_of h D _ _ s u p
  have mf : Measurable fun t : ℝ => side f t := (side_measurable f).comp Complex.measurable_ofReal
  have h0 := (g1.spec flat_hd.1).1
  have marc : MeasurableSet (arc f) := isOpen_Ioo.measurableSet.image_of_continuousOn_injOn
    ((side_cont f).comp Complex.continuous_ofReal.continuousOn
      fun t ht => real_Dc (Ioo_subset_Icc_self ht)) ((real_side hf).mono Ioo_subset_Icc_self)
  refine ⟨f, hf, fun z hz => he hz, mD', g1, ?_, ?_⟩
  · rw [len, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← measure_inter_conull h0, univ_inter, g2 _ subset_rfl flat_hd.1.measurableSet, aff_Ioo hr]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt ((u.good.spec u.edge.1).2.1 _ isCompact_Icc hI)
  · rw [← ha, ← hp, ← h1, hp, map_len]
    symm
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ z ∂(ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical hd Jh (chg 2 hd (side f) h)).map (fun t : ℝ => side f t)), z ∈ arc f
    apply Measure.ae_smul_measure
    refine (ae_map_iff (p := fun z => z ∈ arc f) mf.aemeasurable marc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
    exact ⟨t, not_not.1 ht, rfl⟩

end CriticalFK.P1048

#print axioms CriticalFK.P1048.weldArc_of
#print axioms CriticalFK.P1048.exists_cut
