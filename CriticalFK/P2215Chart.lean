import CriticalFK.P2215Pair
import CriticalFK.P1967Final
import CriticalFK.P622Move
import CriticalFK.P1897Chart
import CriticalFK.P1897Field
import CriticalFK.P2085Twin
import CriticalFK.P2081Side
import CriticalFK.P639Labels

/-! P2215, charts (deterministic): the rim of a chart (`rim_side`); one length for two charts of one domain (`length_same`); a cut pair, seen in the frame of the marks and with the height,
gives charts on both sides of the moved loop with one length on it (`Halves`, `halves_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2215
open S08 S11
open S04 (boundaryCircle boundaryLabel CircleLength)

/-- The rim of a chart of a side is the curve. -/
theorem rim_side {q : QuantumChart} {D : Window} (f : P223.Fits q D) {T A B : Set Sph} (h : P209.TwoSides T A B) (e : q.embed '' IGBlueprint.D = A) :
    q.embed '' boundaryCircle = T := by
  have inj : InjOn q.embed (Metric.closedBall 0 1) := by rw [← P223.cB_eq]; exact f.2
  have hD : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := rfl
  have h1 : q.embed '' Metric.closedBall 0 1 = closure A := by
    rw [← e, hD, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (image_closure_subset_closure_image q.continuous_embed).antisymm ?_
    refine closure_minimal (image_mono subset_closure) ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact ((isCompact_closedBall (0 : ℂ) 1).image q.continuous_embed).isClosed
  rw [P639.circle_eq, ← Metric.closedBall_sdiff_ball, inj.image_sdiff_subset Metric.ball_subset_closedBall, h1, h.closureA, ← hD, e]
  ext z
  have : z ∈ A → z ∈ T → False := fun hz hz' => disjoint_left.1 h.disjA hz hz'
  simp only [Set.mem_sdiff, mem_union]
  tauto

/-- **Two charts of one domain give the same length on the rim.** -/
theorem length_same {q₁ q₂ : QuantumChart} {D₁ D₂ : Window} (h₁ : P223.Fits q₁ D₁) (h₂ : P223.Fits q₂ D₂) (e : q₁.embed '' IGBlueprint.D = q₂.embed '' IGBlueprint.D)
    {L : PlaneField} (p₁ : q₁.Pulls 2 L (S05.unitField 2 q₁.disk)) (p₂ : q₂.Pulls 2 L (S05.unitField 2 q₂.disk)) (g₁ : P223.GoodDisk q₁.disk)
    (g₂ : P223.GoodDisk q₂.disk) : (q₁.disk.2.2 : Measure ℂ).map q₁.embed = (q₂.disk.2.2 : Measure ℂ).map q₂.embed := by
  have hD : points D₁ = points D₂ := by
    obtain ⟨⟨R, r1, r2⟩, -⟩ := h₁
    obtain ⟨⟨R', r1', r2'⟩, -⟩ := h₂
    rw [← r1, ← r1', ← P223.embed_image r2, ← P223.embed_image r2', e]
  have k := P223.length_local h₁ h₂ (O := ⊤) (by rw [hD]) p₁ p₂ rfl g₁ g₂
  have full : ∀ {q : QuantumChart} {D : Window}, P223.Fits q D → P223.GoodDisk q.disk →
      ((q.disk.2.2 : Measure ℂ).map q.embed).restrict (onSphere ⊤) = (q.disk.2.2 : Measure ℂ).map q.embed := fun h g => by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [P1897.onSphere_top]
    exact measure_eq_zero_iff_ae_notMem.1 (P2085.lng_atom h g pole)
  rwa [full h₁ g₁, full h₂ g₂] at k

/-- Charts of the field g on both sides of the curve T, with one length on it. -/
structure Halves (g : PlaneField) (T : Set Sph) (q : Bool → QuantumChart) : Prop where
  fits : ∀ s, ∃ D, P223.Fits (q s) D
  pulls : ∀ s, (q s).Pulls 2 g (S05.unitField 2 (q s).disk)
  good : ∀ s, P223.GoodDisk (q s).disk
  sides : P209.TwoSides T ((q false).embed '' IGBlueprint.D) ((q true).embed '' IGBlueprint.D)
  length : ((q true).disk.2.2 : Measure ℂ).map (q true).embed = ((q false).disk.2.2 : Measure ℂ).map (q false).embed

/-- The disk of a cut with its height, in the frame of the marks. -/
theorem half_of {s : ST2.State} {η η' : ST3.Loop} {b c c' : Bool} {d : S04.DiskState} {e : SphereClosureMap} {m : Fin 3 → ST2.Sphere} (hm : ST2.DistinctMarks m) (t : ℝ)
    (h : InteriorCut 2 (s, η, b) c d e) (he : Function.Injective e) (hg : P223.GoodDisk d) (hs : sideDomain η c = ST2.normalizingMap m '' sideDomain η' c')
    (ho : IsOpen (sideDomain η' c')) {q : QuantumChart} (hq : q = ⟨P1897.upD t d, P622.moveClosure (ST2.normalizingMap m) e⟩) :
    (∃ D, P223.Fits q D) ∧ q.Pulls 2 (shift (ST2.localField 2 (ST2.resampledState s m).1) t) (S05.unitField 2 q.disk) ∧ P223.GoodDisk q.disk ∧
      q.embed '' IGBlueprint.D = sideDomain η' c' := by
  have cut : InteriorCut 2 (ST2.resampledState s m, η', c') c' d (P622.moveClosure (ST2.normalizingMap m) e) :=
    P622.move_cut (L := η) _ (ST2.normalizingMap_spec hm).1 rfl (P49.resampledState_area s m) hs ho (by exact h)
  have hi : Function.Injective (P622.moveClosure (ST2.normalizingMap m) e) := (ST2.normalizingMap m).symm.injective.comp he
  have hc : q.chart = P622.moveClosure (ST2.normalizingMap m) e := by rw [hq]
  have hd : q.disk = P1897.upD t d := by rw [hq]
  have hD : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := rfl
  have im : q.embed '' IGBlueprint.D = sideDomain η' c' := by
    rw [← P635.cut_image cut, hD]
    exact image_congr fun z hz => P1967.embed_ext hc (Metric.ball_subset_closedBall hz)
  have f : P223.Fits q ⟨pt ⁻¹' sideDomain η' c', ho.preimage OnePoint.continuous_coe⟩ := P1967.cut_fits cut hi hc (by rw [P635.cut_image cut]; rfl)
  refine ⟨⟨_, f⟩, ?_, by rw [hd]; exact P1897.upD_good t hg, im⟩
  rw [hd, P1897.upD_unit]
  refine P1967.pulls_resc f (P1967.cut_pulls cut hc f fun z hz => ?_) t
  obtain ⟨M, φ, cφ, k⟩ := P1967.cut_unit cut
  rw [k]
  exact P1967.noPoint _ _ cφ (by rw [P189.points_disk]; exact hz.1)

/-- **A cut pair gives charts on both sides of the loop in the frame of the marks.** -/
theorem halves_of {s : ST2.State} {η η' : ST3.Loop} {m : Fin 3 → ST2.Sphere} (hm : ST2.DistinctMarks m) (t : ℝ) (h : Paired (s, η)) (h1 : OnePoint.infty ∉ η.trace)
    (h2 : η'.IsSimple) (h3 : OnePoint.infty ∉ η'.trace) (h4 : η.trace = ST2.normalizingMap m '' η'.trace) :
    ∃ q, Halves (shift (ST2.localField 2 (ST2.resampledState s m).1) t) η'.trace q := by
  obtain ⟨p, b, e, ⟨s0, -, -, -, -, a1, a2, i1, i2, c1, c2, seam⟩, g1, g2⟩ := h
  obtain ⟨b', m1, m2⟩ := P622.move_sides (ST2.normalizingMap m) h2 h1 h3 h4 b
  let M := ST2.normalizingMap m
  let q : Bool → QuantumChart := fun u => if u then ⟨P1897.upD t p.2.1.2, P622.moveClosure M (e true)⟩ else ⟨P1897.upD t p.2.1.1, P622.moveClosure M (e false)⟩
  obtain ⟨f1, p1, d1, r1⟩ := half_of hm t a1 i1 g1 m1 (P495.sideDomain_open h2 h3 b') (q := q false) rfl
  obtain ⟨f2, p2, d2, r2⟩ := half_of hm t a2 i2 g2 m2 (P495.sideDomain_open h2 h3 (!b')) (q := q true) rfl
  have cl : ∀ (ν : Measure ℂ) (u : ℝ), boundaryLabel ν (-1) u ∈ Metric.closedBall (0 : ℂ) 1 := fun ν u =>
    Metric.sphere_subset_closedBall (by rw [← P639.circle_eq]; exact P91.label_mem ν P639.base u)
  have em : ∀ u, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (q u).embed z = M.symm (closureExtension (e u) z) := fun u z hz => by
    rw [← P622.closure_move M (e u) hz]
    exact P1967.embed_ext (by cases u <;> rfl) hz
  refine ⟨q, fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_⟩
  · cases u; exacts [f1, f2]
  · cases u; exacts [p1, p2]
  · cases u; exacts [d1, d2]
  · rw [r1, r2]
    have T := P495.sideDomains_twoSides h2 h3
    cases b'
    exacts [T, T.symm]
  · have k := P639.seam s0 c1 c2 (E := (q false).embed) (E' := (q true).embed) (q false).continuous_embed.measurable (q true).continuous_embed.measurable (w := p.2.2)
      fun u => by rw [em _ _ (cl _ _), em _ _ (cl _ _), seam u]
    rw [show ((q true).disk.2.2 : Measure ℂ) = _ from P1897.upD_len t p.2.1.2, show ((q false).disk.2.2 : Measure ℂ) = _ from P1897.upD_len t p.2.1.1,
      Measure.map_smul _ (q true).continuous_embed.measurable.aemeasurable, Measure.map_smul _ (q false).continuous_embed.measurable.aemeasurable, k]

end CriticalFK.P2215
#print axioms CriticalFK.P2215.halves_of
