import CriticalFK.P25JoJoint
import CriticalFK.P25JoTouch

/-! P25, Jordan cells: probabilities of events of (first line, layer) are the same on every typed tree
and on the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal trunk_ready)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- The final nodes of a typed tree have one value. -/
theorem Typed.leaf_vl {T : Tr} {p : Pm} {τ : Nd → Ty} (hT : Typed T p τ) {ω : Om} {ν : Nd}
    (hν : T.bd (Typed.Nf p τ) ω ν) : ν ≠ [] ∧ p.Leaf (τ ν) ∧ (T.vl ν).2 = (T.vl ν).1 := by
  obtain ⟨h1, h2⟩ := not_not.1 hν.1.2
  refine ⟨h1, h2, ?_⟩
  rw [hT.vl ν h1]
  have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
    obtain rfl : k = .P := h
    rfl
  rw [key _ h2.1]

/-- The hypotheses on a tree: typed, with the standard first line. -/
structure Gt (T : Tr) (p : Pm) (τ : Nd → Ty) (B : ℝ) : Prop where
  ty : Typed T p τ
  ok : T.Ok B
  x0 : T.x0 = (0, 0)
  ni : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)
  rt : T.S [] = std (0, 0) 0 1

/-- The layer of a tree. -/
abbrev Tr.ly (T : Tr) (p : Pm) (τ : Nd → Ty) (U : Window) (φ : ℂ → ℂ) (c : ℝ) (ω : Om) : Layer :=
  mkL U φ c (T.rg (Typed.Nf p τ) ω) (T.vf (Typed.Nf p τ) ω)

theorem nil_Nf (p : Pm) (τ : Nd → Ty) : [] ∈ Typed.Nf p τ := fun h => h.1 rfl

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  (hU : BoundedDisk U) {p : Pm} {c : ℝ} {F : Fld U → Layer} (hF : TwoValuedMap U c p.a p.b F)
  {T : Tr} {τ : Nd → Ty} {B : ℝ}
include hφ hU hF

/-- **The field of the tree**: its first line is the line of the field, its layer is the layer of the
field. -/
theorem Gt.joint (h : Gt T p τ B) : ∃ Q : Measure (Om × HField), IsProbabilityMeasure Q ∧
    Q.map Prod.fst = T.P ∧ Q.map Prod.snd = trunk.field 4 ∧
    Q.map (fun q => fU hφ c q.2) = gffLaw U (fun _ => c) ∧
    ∀ᵐ q ∂Q, graphPath 4 trunk q.2 = q.1 [] ∧ (F (fU hφ c q.2)).trace = (T.ly p τ U φ c q.1).trace := by
  have hP := h.ok.prob
  have hR := h.ty.rgn h.ok h.x0 h.ni
  obtain ⟨N, hN, hNc, hC⟩ := hR.coupling' hφ hU c
  have hw := trunk_ready
  have hJ := CriticalFK.P25.joint h.ok (nil_Nf p τ) h.rt (h.ty.full h.ok)
    (fun ω Φ => h.ok.sum_eq (fun ν hν => (h.ty.leaf_vl hν).2.2) Φ) N hNc
  have hf : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hX : Measurable fun q : Om × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hL := hR.measL hφ c
  have hf2 : Measurable fun q : Om × HField => (fU hφ c q.2, T.ly p τ U φ c q.1) :=
    hX.prodMk (hL.comp measurable_fst)
  refine ⟨T.P ⊗ₘ N, inferInstance, Measure.fst_compProd T.P N, ?_, ?_, ?_⟩
  · rw [← N37_3.paired_snd ord4.1 hw.1, ← hJ, Measure.map_map measurable_snd hf]; rfl
  · rw [← hC.2.1, Measure.map_map measurable_fst hf2]; rfl
  · have h1 := ae_of_ae_map hf2.aemeasurable
      (unique U hU c p.a p.b p.ha p.hb p.hab F hF _ hC)
    have h2 := (N15_6.fieldGraph_graphPath ord4.1 hw.1).2
    rw [← hJ] at h2
    filter_upwards [h1, ae_of_ae_map hf.aemeasurable h2] with q a1 a2 using ⟨a2, a1.1.symm⟩

/-- **The transfer of probabilities.** -/
theorem Gt.prob_eq (h : Gt T p τ B) {E : Set Curve} (hE : MeasurableSet E) {J : Set Sph}
    (hJ : IsClosed J) {w : ℂ} (hw : w ∈ H) :
    T.P {ω | ω [] ∈ E ∧ ω ∈ T.ts (Typed.Nf p τ) J w} =
      trunk.field 4 {u | graphPath 4 trunk u ∈ E ∧ F (fU hφ c u) ∈ BL U φ J (φ w)} := by
  obtain ⟨Q, hQ, q1, q2, -, q4⟩ := h.joint hφ hU hF
  have hG := (N15_6.fieldGraph_graphPath ord4.1 trunk_ready.1).1
  have m1 : MeasurableSet {ω : Om | ω [] ∈ E ∧ ω ∈ T.ts (Typed.Nf p τ) J w} :=
    ((measurable_pi_apply ([] : Nd) : Measurable fun ω : Om => ω []) hE).inter (h.ok.meas_ts _ hJ w)
  have m2 : MeasurableSet {u : HField | graphPath 4 trunk u ∈ E ∧ F (fU hφ c u) ∈ BL U φ J (φ w)} :=
    (hG hE).inter ((hF.1.comp (measurable_fU hφ c)) (meas_BL hφ hJ _))
  rw [← q1, ← q2, Measure.map_apply measurable_fst m1, Measure.map_apply measurable_snd m2]
  refine measure_congr ?_
  filter_upwards [q4] with q hq
  refine propext ?_
  show (q.1 [] ∈ E ∧ q.1 ∈ T.ts (Typed.Nf p τ) J w) ↔
    (graphPath 4 trunk q.2 ∈ E ∧ F (fU hφ c q.2) ∈ BL U φ J (φ w))
  rw [hq.1, BL_congr hq.2, mem_BL hφ h.ok _ _ c J hw]

/-- **The transfer of almost sure properties.** -/
theorem Gt.ae_eq (h : Gt T p τ B) {P : Curve → Layer → Prop}
    (hP : ∀ c A A', A.trace = A'.trace → P c A → P c A')
    (hae : ∀ᵐ ω ∂T.P, P (ω []) (T.ly p τ U φ c ω)) :
    ∀ᵐ u ∂trunk.field 4, P (graphPath 4 trunk u) (F (fU hφ c u)) := by
  obtain ⟨Q, hQ, q1, q2, -, q4⟩ := h.joint hφ hU hF
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  rw [← q1] at hae
  rw [← q2]
  refine ae_map_of_ae measurable_snd ?_
  filter_upwards [q4, ae_of_ae_map measurable_fst.aemeasurable hae] with q hq h1
  rw [hq.1]
  exact hP _ _ _ hq.2.symm h1

/-- The law of the field of the domain. -/
theorem Gt.law_eq (h : Gt T p τ B) : (trunk.field 4).map (fU hφ c) = gffLaw U (fun _ => c) := by
  obtain ⟨Q, hQ, -, q2, q3, -⟩ := h.joint hφ hU hF
  rw [← q2, Measure.map_map (measurable_fU hφ c) measurable_snd, ← q3]; rfl

/-- The probability that the final cell touches, from the field of the domain. -/
theorem Gt.prob_gff (h : Gt T p τ B) {J : Set Sph} (hJ : IsClosed J) {w : ℂ} (hw : w ∈ H) :
    T.P (T.ts (Typed.Nf p τ) J w) = gffLaw U (fun _ => c) {g | F g ∈ BL U φ J (φ w)} := by
  have h1 := h.prob_eq hφ hU hF MeasurableSet.univ hJ hw
  simp only [mem_univ, true_and] at h1
  have h2 := Measure.map_apply (μ := trunk.field 4) (measurable_fU hφ c) (hF.1 (meas_BL hφ hJ (φ w)))
  rw [h.law_eq hφ hU hF] at h2
  exact h1.trans h2.symm

end

/-- The standard tree, if its first line has the height zero. -/
theorem St_root {p : Pm} (h0 : p.ht 0 = 0) : p.St ⟨.P, 0⟩ = std (0, 0) 0 1 := by
  have h1 : ¬ p.Leaf ⟨.P, 0⟩ := fun hl => by
    have h2 := p.ha
    have h3 := p.hb
    rcases hl.2 with h | h
    · have : (0 : ℝ) = -p.a := h
      linarith
    · have : (0 : ℝ) = p.b := h
      linarith
  unfold Pm.St
  rw [ite_eq_right h1]
  show std (0, 0) (p.ht 0) 1 = _
  rw [h0]

theorem T0_gt {p : Pm} (h0 : p.ht 0 = 0) : Gt (T0 p) p (ty0 p) (max p.a p.b) :=
  ⟨T0_typed p, T0_ok p, rfl, fun ν => Pm.St_ni (ty0_vt p ν), St_root h0⟩

end CriticalFK.P25
