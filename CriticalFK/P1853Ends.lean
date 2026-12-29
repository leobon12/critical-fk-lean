import CriticalFK.K13Law
import CriticalFK.P468Circle
import CriticalFK.P192Push

/-! P1853. **Fresh ends of two charts of one caller can be coupled so that they are the same points of the sphere.** Deterministic input: both charts
have the same circle on the sphere and the same lengths of arcs. The coupling uses one uniform number for each point (`boundaryLabel`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open S04 K13

/-- Two measures on the circle with maps E, E' to the sphere which show the same circle and the same lengths. -/
structure Rims (ν ν' : Measure ℂ) (E E' : ℂ → Sph) : Prop where
  good : ∃ s, 0 < s ∧ CircleLength ν s
  good' : ∃ s, 0 < s ∧ CircleLength ν' s
  circle : E '' boundaryCircle = E' '' boundaryCircle
  inj : InjOn E boundaryCircle
  arcs : ∀ x ∈ boundaryCircle, ∀ y ∈ boundaryCircle, ∀ x' ∈ boundaryCircle, ∀ y' ∈ boundaryCircle, E x = E' x' → E y = E' y' →
    arc ν x y = arc ν' x' y'

/-- The two points lie on the circles and are the same point of the sphere. -/
def Meets (E E' : ℂ → Sph) (p : ℂ × ℂ) : Prop := p.1 ∈ boundaryCircle ∧ p.2 ∈ boundaryCircle ∧ E p.1 = E' p.2

theorem one_mem : (1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]
theorem neg_one_mem : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]

theorem arc_turn (ν : Measure ℂ) (x y : ℂ) : lengthTurn ν x y = arc ν x y / (ν univ).toReal := by
  unfold lengthTurn arc arcMeasure
  rw [Measure.restrict_apply_univ, ENNReal.toReal_div]

theorem turn_own {ν : Measure ℂ} {a : ℂ} (ha : a ∈ boundaryCircle) : lengthTurn ν a a = 0 := by
  have h0 : a ≠ 0 := by rintro rfl; simp [boundaryCircle] at ha
  have h : turn a a = 0 := by simp [turn, div_self h0]
  have h1 : initialArc a (turn a a) = ∅ := by
    ext z
    simp only [initialArc, h, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun _ => (P91.turn_mem a z).1
  unfold lengthTurn
  rw [h1]; simp

/-- The whole length from two arcs. -/
theorem arcs_whole {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {a x : ℂ} (ha : a ∈ boundaryCircle) (hx : x ∈ boundaryCircle)
    (hne : x ≠ a) : arc ν a x + arc ν x a = s := by
  have hm : (ν univ).toReal = s := by rw [H.2.1, ENNReal.toReal_ofReal hs.le]
  have h1 := P468.coord_mem hs H ha x
  have h2 : lengthTurn ν a x ≠ 0 := fun h => hne (by
    have e1 := P468.label_coord hs H ha hx
    have e2 := P468.label_coord hs H ha ha
    rw [turn_own ha] at e2
    rw [h] at e1
    exact e1.symm.trans e2)
  have h3 := P468.coord_change hs H ha hx ha
  rw [turn_own ha, zero_sub] at h3
  have h4 : Int.fract (-lengthTurn ν a x) = 1 - lengthTurn ν a x := by
    rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [h1.2], by linarith [h1.1.lt_of_ne h2.symm]⟩]; ring
  rw [h4, arc_turn, arc_turn, hm] at h3
  field_simp at h3
  linarith

namespace Rims
variable {ν ν' : Measure ℂ} {E E' : ℂ → Sph}

theorem partner (R : Rims ν ν' E E') {x : ℂ} (hx : x ∈ boundaryCircle) : ∃ x' ∈ boundaryCircle, E x = E' x' := by
  have : E x ∈ E' '' boundaryCircle := R.circle ▸ mem_image_of_mem E hx
  obtain ⟨y,hy,h⟩ := this
  exact ⟨y,hy,h.symm⟩

theorem mass (R : Rims ν ν' E E') : ν univ = ν' univ := by
  obtain ⟨s,hs,H⟩ := R.good
  obtain ⟨s',hs',H'⟩ := R.good'
  obtain ⟨a,ha,ea⟩ := R.partner one_mem
  obtain ⟨x,hx,ex⟩ := R.partner neg_one_mem
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  have h2 : x ≠ a := by
    rintro rfl
    exact h1 (R.inj neg_one_mem one_mem (ex.trans ea.symm))
  have e1 := arcs_whole hs H one_mem neg_one_mem h1
  have e2 := arcs_whole hs' H' ha hx h2
  rw [R.arcs _ one_mem _ neg_one_mem _ ha _ hx ea ex, R.arcs _ neg_one_mem _ one_mem _ hx _ ha ex ea, e2] at e1
  rw [H.2.1, H'.2.1, e1]

/-- The points with the same label are the same point of the sphere. -/
theorem label (R : Rims ν ν' E E') {a a' : ℂ} (ha : a ∈ boundaryCircle) (ha' : a' ∈ boundaryCircle) (e : E a = E' a') (t : ℝ) :
    E (boundaryLabel ν a t) = E' (boundaryLabel ν' a' t) := by
  obtain ⟨s,hs,H⟩ := R.good
  obtain ⟨s',hs',H'⟩ := R.good'
  have hz := P91.label_mem ν ha t
  obtain ⟨z,hz',ez⟩ := R.partner hz
  have h1 : lengthTurn ν' a' z = Int.fract t := by
    rw [← P468.coord_label hs H ha t, arc_turn, arc_turn, R.mass, R.arcs _ ha _ hz _ ha' _ hz' e ez]
  rw [ez, ← P468.label_coord hs' H' ha' hz', h1, P91.label_fract]

/-- One uniform number for both. -/
theorem point (R : Rims ν ν' E E') : ∃ P : Measure (ℂ × ℂ), IsProbabilityMeasure P ∧ P.map Prod.fst = S11.seedLaw 0 ν ∧
    P.map Prod.snd = S11.seedLaw 0 ν' ∧ ∀ᵐ p ∂P, Meets E E' p := by
  obtain ⟨s,hs,H⟩ := R.good
  obtain ⟨s',hs',H'⟩ := R.good'
  obtain ⟨a,ha,ea⟩ := R.partner one_mem
  have m1 := (P91.label_cont hs H one_mem).measurable
  have m2 := (P91.label_cont hs' H' ha).measurable
  have hU : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have key : ∀ {μ : Measure ℂ} {l : ℝ}, 0 < l → CircleLength μ l → S11.seedLaw 0 μ = lengthProbability μ := fun {μ l} hl h => by
    unfold S11.seedLaw S11.lengthSampling lengthProbability
    rw [ite_eq_left]
    rw [h.2.1]
    exact ⟨ENNReal.ofReal_pos.2 hl,ENNReal.ofReal_lt_top⟩
  refine ⟨(volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (boundaryLabel ν 1 t,boundaryLabel ν' a t),
    (Measure.isProbabilityMeasure_map_iff (m1.prodMk m2).aemeasurable).2 hU,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst (m1.prodMk m2), key hs H, ← P91.map_label hs H one_mem]; rfl
  · rw [Measure.map_map measurable_snd (m1.prodMk m2), key hs' H', ← P91.map_label hs' H' ha]; rfl
  · exact P192.ae_map_push (m1.prodMk m2) (ae_of_all _ fun t => ⟨P91.label_mem ν one_mem t,P91.label_mem ν' ha t,R.label one_mem ha ea t⟩)

/-- Source and targets. -/
theorem ends (R : Rims ν ν' E E') : ∃ P : Measure (S11.CallerEndpoints × S11.CallerEndpoints), IsProbabilityMeasure P ∧
    P.map Prod.fst = (S11.seedLaw 0 ν).prod (S11.densePoolLaw 0 ν) ∧ P.map Prod.snd = (S11.seedLaw 0 ν').prod (S11.densePoolLaw 0 ν') ∧
    ∀ᵐ p ∂P, Meets E E' (p.1.1,p.2.1) ∧ ∀ i, Meets E E' (p.1.2 i,p.2.2 i) := by
  obtain ⟨P,hP,h1,h2,h3⟩ := R.point
  let Φ : (ℂ × ℂ) × (ℕ → ℂ × ℂ) → S11.CallerEndpoints × S11.CallerEndpoints := fun q => ((q.1.1,fun i => (q.2 i).1),(q.1.2,fun i => (q.2 i).2))
  have m1 : Measurable fun y : ℕ → ℂ × ℂ => fun i => (y i).1 := by fun_prop
  have m2 : Measurable fun y : ℕ → ℂ × ℂ => fun i => (y i).2 := by fun_prop
  have mΦ : Measurable Φ := by fun_prop
  have i1 : IsProbabilityMeasure (P.prod (Measure.infinitePi fun _ : ℕ => P)) := inferInstance
  have p1 : IsProbabilityMeasure (S11.seedLaw 0 ν) := h1 ▸ (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hP
  have p2 : IsProbabilityMeasure (S11.seedLaw 0 ν') := h2 ▸ (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hP
  refine ⟨(P.prod (Measure.infinitePi fun _ : ℕ => P)).map Φ,(Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 i1,?_,?_,?_⟩
  · have e := Measure.map_prod_map P (Measure.infinitePi fun _ : ℕ => P) measurable_fst m1
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => P) (f := fun _ => Prod.fst) fun _ => measurable_fst, h1] at e
    rw [Measure.map_map measurable_fst mΦ]
    exact e.symm
  · have e := Measure.map_prod_map P (Measure.infinitePi fun _ : ℕ => P) measurable_snd m2
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => P) (f := fun _ => Prod.snd) fun _ => measurable_snd, h2] at e
    rw [Measure.map_map measurable_snd mΦ]
    exact e.symm
  · refine P192.ae_map_push mΦ ?_
    have a1 : ∀ᵐ q ∂P.prod (Measure.infinitePi fun _ : ℕ => P), Meets E E' q.1 := Measure.quasiMeasurePreserving_fst.ae h3
    have a2 : ∀ᵐ q ∂P.prod (Measure.infinitePi fun _ : ℕ => P), ∀ i, Meets E E' (q.2 i) := by
      refine ae_all_iff.2 fun i => Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℕ → ℂ × ℂ => Meets E E' (y i)) ?_
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae h3
    filter_upwards [a1,a2] with q b1 b2 using ⟨b1,b2⟩

/-- The point of the central loop. -/
theorem root (R : Rims ν ν' E E') (hE : Measurable E) (hE' : Measurable E') : (S11.seedLaw 0 ν).map E = (S11.seedLaw 0 ν').map E' := by
  obtain ⟨P,hP,h1,h2,h3⟩ := R.point
  rw [← h1, ← h2, Measure.map_map hE measurable_fst, Measure.map_map hE' measurable_snd]
  exact Measure.map_congr (h3.mono fun p hp => hp.2.2)

end Rims

theorem embed_measurable (q : S11.QuantumChart) : Measurable q.embed := q.continuous_embed.measurable

/-- **All ends of two bases together**: for each caller with matching rims (`G`) the ends are the same points of the sphere. -/
theorem ends_coupled {b b' : Base} {G : ℕ → Prop}
    (h : ∀ n, G n → Rims (rim (withBase b) n) (rim (withBase b') n) (quantum (withBase b) n).embed (quantum (withBase b') n).embed) :
    ∃ P : Measure (ℕ → S11.CallerEndpoints × S11.CallerEndpoints), IsProbabilityMeasure P ∧ P.map (fun x n => (x n).1) = endsLaw b ∧
      P.map (fun x n => (x n).2) = endsLaw b' ∧ ∀ᵐ x ∂P, ∀ n, G n →
        Meets (quantum (withBase b) n).embed (quantum (withBase b') n).embed ((x n).1.1,(x n).2.1) ∧
        ∀ i, Meets (quantum (withBase b) n).embed (quantum (withBase b') n).embed ((x n).1.2 i,(x n).2.2 i) := by
  have hp : ∀ (d : Base) k, IsProbabilityMeasure (S11.callerEndpointLaw (alone (withBase d)).1 0 k) := fun d k => P227.endpointLaw_prob 0 _
  have hc : ∀ n, ∃ P : Measure (S11.CallerEndpoints × S11.CallerEndpoints), IsProbabilityMeasure P ∧
      P.map Prod.fst = S11.callerEndpointLaw (alone (withBase b)).1 0 n ∧ P.map Prod.snd = S11.callerEndpointLaw (alone (withBase b')).1 0 n ∧
      ∀ᵐ p ∂P, G n → Meets (quantum (withBase b) n).embed (quantum (withBase b') n).embed (p.1.1,p.2.1) ∧
        ∀ i, Meets (quantum (withBase b) n).embed (quantum (withBase b') n).embed (p.1.2 i,p.2.2 i) := by
    intro n
    by_cases hn : G n
    · obtain ⟨P,h1,h2,h3,h4⟩ := (h n hn).ends
      exact ⟨P,h1,h2,h3,h4.mono fun p hp _ => hp⟩
    · refine ⟨(S11.callerEndpointLaw (alone (withBase b)).1 0 n).prod (S11.callerEndpointLaw (alone (withBase b')).1 0 n),inferInstance,?_,?_,
        ae_of_all _ fun p hG => absurd hG hn⟩
      · rw [Measure.map_fst_prod, measure_univ, one_smul]
      · rw [Measure.map_snd_prod, measure_univ, one_smul]
  choose P h1 h2 h3 h4 using hc
  refine ⟨Measure.infinitePi P,inferInstance,?_,?_,?_⟩
  · rw [Measure.infinitePi_map_pi (μ := P) (f := fun _ => Prod.fst) fun _ => measurable_fst]
    simp only [h2]; rfl
  · rw [Measure.infinitePi_map_pi (μ := P) (f := fun _ => Prod.snd) fun _ => measurable_snd]
    simp only [h3]; rfl
  · exact ae_all_iff.2 fun n => (measurePreserving_eval_infinitePi P n).quasiMeasurePreserving.ae (h4 n)

end CriticalFK.P1853
#print axioms CriticalFK.P1853.ends_coupled
#print axioms CriticalFK.P1853.Rims.root
