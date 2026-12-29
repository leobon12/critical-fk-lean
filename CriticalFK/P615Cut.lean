import CriticalFK.P615PlanDefs
import CriticalFK.P612RootIntegral
import CriticalFK.P612CutUnique

/-! P615: integrals over the cuts of a core at a uniform root, and the law of the cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {n : ℕ}

theorem label_circle {r : ℝ} (h : Fld (ringWin r)) (t : ℝ) : label 2 h t ∈ S04.boundaryCircle :=
  P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) t

theorem Hole.pole {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : pole ∉ L.trace := by
  intro hp
  obtain ⟨z, -, he⟩ := H.2.2.sub hp
  exact OnePoint.coe_ne_infty z he

theorem Hole.charts {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) {a b : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) z a) (hb : RingChart 0 (inside L) (flat L.trace) z b) :
    EqOn a b (ring 0 ∪ S04.boundaryCircle) :=
  P612.inner_chart_unique H.2.2.simple H.pole H.2.2.around ha hb

theorem Hole.unique {y : Core} {L : Loop} {z : ℂ} {O O' : Rim} {I I' : Core} (H : Hole n y L z O I) (H' : Hole n y L z O' I') :
    O = O' ∧ I = I' := Prod.ext_iff.1 (P612.cut_unique_at_root H.2.2 H'.2.2)

theorem Hole.mem {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : z ∈ flat L.trace := by
  obtain ⟨b, hb, -⟩ := H.2.2.inner
  rw [← hb.edge, ← hb.root]
  exact mem_image_of_mem b (by show ‖(1 : ℂ)‖ = 1; simp)

theorem one_occ {Γ : LoopCollection} {i : Occurrence Γ} {L : Loop} (hi : occurrenceLoop i = L) (mS : MeasurableSet ({L} : Set Loop))
    (h : S08.loopCounting Γ {L} = 0) : False := by
  rw [S08.loopCounting, Measure.sum_apply _ mS, ENNReal.tsum_eq_zero] at h
  have := h i
  rw [Measure.dirac_apply' _ mS, hi] at this
  simp at this

namespace CutReader
variable (C : CutReader n)

/-- The cut of `y` at the point at the fraction `t` from the root `z`. -/
def at' (y : Core) (z : ℂ) (t : ℝ) : Rim × Core := C.cut (y, C.pos (y, z, t))
/-- The integral over the core and a uniform root. -/
def cutInt (l : ℝ) (Φ : Rim × Core → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ y, (∫⁻ t in Ico (0 : ℝ) 1, Φ (C.at' y (C.base y) t)) ∂coreLaw l

theorem measurable_at : Measurable fun q : (Core × ℂ) × ℝ => C.at' q.1.1 q.1.2 q.2 :=
  C.mcut.comp (measurable_fst.fst.prodMk (C.mpos.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))

theorem measurable_base_at : Measurable fun q : Core × ℝ => C.at' q.1 (C.base q.1) q.2 :=
  C.measurable_at.comp ((measurable_fst.prodMk (C.mbase.comp measurable_fst)).prodMk measurable_snd)

variable {C}

theorem pos_mem {y : Core} (hy : y ∈ C.good) {z : ℂ} (hz : z ∈ flat (C.loop y).trace) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    C.pos (y, z, t) ∈ flat (C.loop y).trace := (C.point y hy z hz t ht).2

theorem at_hole {y : Core} (hy : y ∈ C.good) {z : ℂ} (hz : z ∈ flat (C.loop y).trace) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Hole n y (C.loop y) (C.pos (y, z, t)) (C.at' y z t).1 (C.at' y z t).2 := C.hole y hy _ (pos_mem hy hz ht)

theorem loop_eq {y : Core} (hy : y ∈ C.good) {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : L = C.loop y := by
  obtain ⟨⟨i, hi⟩, hN, -⟩ := H
  by_contra hne
  have mS : MeasurableSet ({L} : Set Loop) := by
    haveI := loop_polish
    exact measurableSet_singleton L
  have h1 : counting (aroundAt n) y.2 {L} = 0 := by
    rw [C.count y hy, Measure.dirac_apply' _ mS]
    simp [Ne.symm hne]
  rw [counting, Measure.restrict_apply mS] at h1
  have h3 : ({L} : Set Loop) ∩ {K | (y.2, K) ∈ aroundAt n} = {L} := by
    ext K; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hN⟩⟩
  rw [h3] at h1
  exact one_occ hi mS h1

/-- A cut at any root is read by the reader. -/
theorem read {y : Core} (hy : y ∈ C.good) {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) :
    L = C.loop y ∧ z ∈ flat (C.loop y).trace ∧ C.cut (y, z) = (O, I) := by
  have hL := loop_eq hy H
  subst hL
  have := H.unique (C.hole y hy z H.mem)
  exact ⟨rfl, H.mem, Prod.ext this.1.symm this.2.symm⟩

theorem pos_label {y : Core} (hy : y ∈ C.good) {z : ℂ} (hz : z ∈ flat (C.loop y).trace) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    AtLabel (C.loop y) z (C.cut (y, z)).2 t (C.pos (y, z, t)) := by
  exact ⟨_, C.ring y hy z hz, (C.point y hy z hz t ht).1⟩

theorem label_pos {y : Core} (hy : y ∈ C.good) {z z₁ : ℂ} (hz : z ∈ flat (C.loop y).trace) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : AtLabel (C.loop y) z (C.cut (y, z)).2 t z₁) : z₁ = C.pos (y, z, t) := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [(C.point y hy z hz t ht).1]
  exact (C.hole y hy z hz).charts hb (C.ring y hy z hz) (Or.inr (label_circle _ _))

/-- **The first root does not matter.** -/
theorem root_int {y : Core} (hy : y ∈ C.good) {z z' : ℂ} (hz : z ∈ flat (C.loop y).trace) (hz' : z' ∈ flat (C.loop y).trace)
    {Φ : Rim × Core → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ t in Ico (0 : ℝ) 1, Φ (C.at' y z t) = ∫⁻ t in Ico (0 : ℝ) 1, Φ (C.at' y z' t) := by
  let r : ℂ → Rec pWin := fun z => ((y, C.loop y), z, C.cut (y, z))
  let G : ((Fld pWin × LoopCollection) × Loop) × ℂ → ℝ≥0∞ := fun q => Φ (C.cut (q.1.1, q.2))
  have hG : Measurable G := hΦ.comp (C.mcut.comp (measurable_fst.fst.prodMk measurable_snd))
  have key : ∀ z ∈ flat (C.loop y).trace, ∫⁻ t in Ico (0 : ℝ) 1, G ((r z).1, (r z).chart (label 2 (r z).core.1 t)) =
      ∫⁻ t in Ico (0 : ℝ) 1, Φ (C.at' y z t) := by
    intro z hz
    refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    have h := label_pos hy hz ht (z₁ := (r z).chart (label 2 (r z).core.1 t))
      ⟨(r z).chart, Classical.epsilon_spec ((C.hole y hy z hz).2.2.inner.imp fun _ h => h.1), rfl⟩
    show Φ (C.cut (y, (r z).chart (label 2 (r z).core.1 t))) = _
    rw [h]; rfl
  rw [← key z hz, ← key z' hz']
  exact P612.root_integral_eq (Or.inl rfl) (ρ := pt 1) (r := r z) (r' := r z') (C.hole y hy z hz).2.2 (C.hole y hy z' hz').2.2 rfl hG

theorem unit_mass : (volume.restrict (Ico (0 : ℝ) 1)) univ = 1 := by simp

end CutReader
end CriticalFK.P615
