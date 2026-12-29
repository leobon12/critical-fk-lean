import CriticalFK.P2056Over
import CriticalFK.P1896Slots
import CriticalFK.P1896
import CriticalFK.P1863Off
import CriticalFK.P1990Rim
import CriticalFK.P1625Defs
import CriticalFK.P1628
import CriticalFK.K13Borel

/-! P2056, part 5: **large callers and large cells near a window.** `CallerTest`, `CellTest` say that a caller (a cell) meets Y and has two points at distance > δ, in countably many words. For almost every
r they hold for finitely many callers and addresses (`callers_finite`, `cells_finite`), and what meets W and leaves V passes them (`caller_test`, `cell_test`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open S10 S11
open CriticalFK.I01
open K13 (Met caller quantum Data Input IsExploration treePart placed frame)
open P1864 (signs)
open P1991 (Known)
open P1552 (Full)
open P598 (Inside)
open P1625 (ballUnion_basis)

/-- A dense sequence of the plane. -/
def dp (i : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ i

theorem dp_in {O : Set ℂ} (hO : IsOpen O) (h : O.Nonempty) : ∃ i, dp i ∈ O := by
  obtain ⟨_,h1,i,rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty O hO h
  exact ⟨i,h1⟩

def CallerTest (Y : Window) (δ : ℝ) (k : ℕ) (r : Full) : Prop :=
  Met r.2.1 k ∧ ∃ i j, dp i ∈ IGBlueprint.D ∧ dp j ∈ IGBlueprint.D ∧ (quantum r.2.1 k).embed (dp i) ∈ onSphere Y ∧ δ < dist ((quantum r.2.1 k).embed (dp i)) ((quantum r.2.1 k).embed (dp j))

def CellTest (Y : Window) (δ : ℝ) (b : S12.Address) (v : Input) : Prop :=
  ∃ i j, ((treePart v).2 b i = true ∧ (treePart v).2 b j = true) ∧ ballUnion i ⊆ onSphere Y ∧ ∀ p ∈ ballUnion i, ∀ q ∈ ballUnion j, δ < dist p q

/-- W has a positive distance from the outside of V. -/
theorem gap_of {W V : Window} (h : Inside W V) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ onSphere W, ∀ q ∉ onSphere V, δ ≤ dist p q := by
  have hK : IsCompact (pt '' closure (points W) : Set Sph) := h.1.image OnePoint.continuous_coe
  obtain ⟨δ,h1,h2⟩ := hK.exists_thickening_subset_open (P1990.open_onSphere V) (image_mono h.2)
  refine ⟨δ,h1,fun p hp q hq => not_lt.1 fun hd => hq (h2 (Metric.mem_thickening_iff.2 ⟨p,image_mono subset_closure hp,by rwa [dist_comm]⟩))⟩

theorem pt_uniform : UniformContinuous fun v : ℂ => (pt v : Sph) :=
  OnePoint.continuous_coe.uniformContinuous_of_tendsto_cocompact (x := OnePoint.infty) (by
    have := OnePoint.tendsto_coe_infty (X := ℂ)
    rwa [coclosedCompact_eq_cocompact] at this)

theorem open_disk : IsOpen IGBlueprint.D := Metric.isOpen_ball

/-- **A caller which meets Y and has a far point passes the test.** -/
theorem caller_test {Y : Window} {δ δ₀ : ℝ} (hδ : δ < δ₀) {k : ℕ} {r : Full} (hk : Met r.2.1 k) (h1 : (closure (callerRegion (K13.alone r.2.1) 0 k) ∩ onSphere Y).Nonempty) {q : Sph}
    (hq : q ∈ closure (callerRegion (K13.alone r.2.1) 0 k)) (hd : ∀ p ∈ onSphere Y, δ₀ ≤ dist p q) : CallerTest Y δ k r := by
  have hc := (quantum r.2.1 k).continuous_embed
  obtain ⟨p,hp1,hp2⟩ := h1
  obtain ⟨_,hu,v,hv,rfl⟩ := mem_closure_iff.1 hp1 _ (P1990.open_onSphere Y) hp2
  obtain ⟨i,hi⟩ := dp_in (open_disk.inter ((P1990.open_onSphere Y).preimage hc)) ⟨v,hv,hu⟩
  have ho : IsOpen {y : Sph | δ < dist ((quantum r.2.1 k).embed (dp i)) y} := isOpen_lt continuous_const (continuous_const.dist continuous_id)
  obtain ⟨_,hu',v',hv',rfl⟩ := mem_closure_iff.1 hq _ ho (hδ.trans_le (hd _ hi.2))
  obtain ⟨j,hj⟩ := dp_in (open_disk.inter (ho.preimage hc)) ⟨v',hv',hu'⟩
  exact ⟨hk,i,j,hi.1,hj.1,hi.2,hj.2⟩

/-- **Few callers pass it.** -/
theorem callers_finite {Y : Window} (hY : IsCompact (closure (points Y))) {δ : ℝ} (hδ : 0 < δ) {r : Full} (h : Known (r.1.1,r.2)) (hG : P1896.Good r.2.1.1.1) : {k | CallerTest Y δ k r}.Finite := by
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuous_iff.1 pt_uniform δ hδ
  refine (P1896.large_finite (d := K13.depth) (b := (K13.alone r.2.1).1) (s := 0) (fun _ _ _ => rfl) hG h.facts.fair (P1991.centred_of h) (V := points Y)
    (hY.isBounded.subset subset_closure) (ε := ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).subset ?_
  rintro k ⟨hk,i,j,hi,hj,h1,h2⟩
  have hc := h.shown.charts k hk
  obtain ⟨v,hv,ev⟩ := h1
  have m1 : v ∈ points (caller r.2.1 k).node.domain := (P1864.mem_region hc).1 (by rw [ev]; exact ⟨_,hi,rfl⟩)
  have m2 : (quantum r.2.1 k).embed (dp j) ∈ closure (onSphere (caller r.2.1 k).node.domain) := by
    rw [← P231.closed_image (P1864.fits_of hc)]; exact ⟨_,P223.D_cB hj,rfl⟩
  have ho : IsOpen {y : Sph | δ < dist ((quantum r.2.1 k).embed (dp i)) y} := isOpen_lt continuous_const (continuous_const.dist continuous_id)
  obtain ⟨_,hf,v',hv',rfl⟩ := mem_closure_iff.1 m2 _ ho h2
  refine ⟨hk.1,⟨v,m1,hv⟩,?_⟩
  have h3 : δ < dist (pt v : Sph) (pt v') := by rw [show (pt v : Sph) = _ from ev]; exact hf
  refine le_trans ?_ (Metric.edist_le_ediam_of_mem m1 hv')
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (not_lt.1 fun h4 => lt_asymm h3 (hu h4))

/-- **A cell which meets Y and has a far point passes the test.** -/
theorem cell_test {Y : Window} {δ δ₀ : ℝ} (hδ : δ < δ₀) {b : S12.Address} {v : Input} {p q : Sph} (hp : p ∈ frame v.2.1.1.1 '' placed v b) (hp' : p ∈ onSphere Y)
    (hq : q ∈ frame v.2.1.1.1 '' placed v b) (hd : δ₀ ≤ dist p q) : CellTest Y δ b v := by
  have hη : 0 < (δ₀ - δ) / 2 := by linarith
  obtain ⟨i,i1,i2⟩ := ballUnion_basis ((P1990.open_onSphere Y).inter Metric.isOpen_ball) ⟨hp',Metric.mem_ball_self (x := p) hη⟩
  obtain ⟨j,j1,j2⟩ := ballUnion_basis Metric.isOpen_ball (Metric.mem_ball_self (x := q) hη)
  refine ⟨i,j,⟨decide_eq_true ⟨p,hp,i1⟩,decide_eq_true ⟨q,hq,j1⟩⟩,fun x hx => (i2 hx).1,fun x hx y hy => ?_⟩
  have h1 := Metric.mem_ball.1 (i2 hx).2
  have h2 := Metric.mem_ball.1 (j2 hy)
  have h3 := dist_triangle4 p x y q
  rw [dist_comm p x] at h3
  linarith

/-- **Few cells pass it.** -/
theorem cells_finite (Y : Window) {δ : ℝ} (hδ : 0 < δ) {v : Input} (h : P2036.TreeFacts v) : {b | CellTest Y δ b v}.Finite := by
  have huc : UniformContinuous (frame v.2.1.1.1) := CompactSpace.uniformContinuous_of_continuous (frame v.2.1.1.1).continuous
  obtain ⟨η,h1,h2⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  obtain ⟨ε,h3,h4⟩ := exists_rat_btwn h1
  obtain ⟨A,hA⟩ := h.mesh ε (by exact_mod_cast h3)
  refine A.finite_toSet.subset ?_
  rintro b ⟨i,j,⟨hi,hj⟩,-,hd⟩
  by_contra hb
  obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := of_decide_eq_true hi
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := of_decide_eq_true hj
  have h5 := hA b hb (x,y) hx hy
  exact absurd (h2 (lt_of_le_of_lt h5 h4)) (not_lt.2 (hd _ hx' _ hy').le)

theorem cellTest_measurable (Y : Window) (δ : ℝ) (b : S12.Address) : MeasurableSet {r : Full | CellTest Y δ b r.1.1} := by
  have e : {r : Full | CellTest Y δ b r.1.1} = ⋃ i, ⋃ j, ({r : Full | (treePart r.1.1).2 b i = true} ∩ {r : Full | (treePart r.1.1).2 b j = true}) ∩
      {_r : Full | ballUnion i ⊆ onSphere Y ∧ ∀ p ∈ ballUnion i, ∀ q ∈ ballUnion j, δ < dist p q} := by
    ext r; simp only [CellTest, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  have m : ∀ i, MeasurableSet {r : Full | (treePart r.1.1).2 b i = true} := fun i =>
    ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp (K13.treePart_measurable.snd.comp measurable_fst.fst))) (measurableSet_singleton true)
  exact .iUnion fun i => .iUnion fun j => ((m i).inter (m j)).inter (.const _)

section Law
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

/-- To be met is an event up to a null set. -/
theorem met_null (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (n : ℕ) :
    NullMeasurableSet {r : Full | Met r.2.1 n} (K13.jointInput x q) := by
  have := K13.surface_finite hx
  have h1 := P201.U6_1a_new
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  by_cases hk : ∃ b₀ : ComparisonBase, (slotCaller K13.depth b₀ 0 n).kind ≠ 1
  swap
  · have e : {r : Full | Met r.2.1 n} = ∅ := eq_empty_of_forall_notMem fun z hz => hk ⟨_, hz.2⟩
    rw [e]; exact nullMeasurableSet_empty
  obtain ⟨b₀, hk⟩ := hk
  have hm : MeasurableSet {r : Full | P223.Prs K13.depth L (K13.alone r.2.1).1 (0, n)} :=
    (K13.alone_measurable.comp measurable_snd) (P223.meas_prs (d := K13.depth) h1.1.2 h6.2.1 hL (0, n))
  have hG := P1992.lower hF hx hq (P1853.field_ae hC h6 ((P223.ae_goodJ h1 h6.1 h6.2.1).and hLg) (K13.surface_onSphere hx) hq)
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [hG] with z hz
  have hB : P223.GoodB L (K13.alone z.2.1).1 := ⟨fun _ => hz.1, fun _ => hz.2⟩
  exact propext ⟨fun h => ⟨(P223.present_iff hB (0, n)).2 h, fun h1 => hk ((P1860.kind_iff K13.depth _ b₀ 0 n).1 h1)⟩, fun h => (P223.present_iff hB (0, n)).1 h.1⟩

theorem embed_measurable (k : ℕ) (v : ℂ) : Measurable fun r : Full => (quantum r.2.1 k).embed v :=
  (P1863.measurable_embed k).comp ((measurable_snd.fst.fst).prodMk measurable_const)

theorem callerTest_null (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (Y : Window) (δ : ℝ) (k : ℕ) :
    NullMeasurableSet {r : Full | CallerTest Y δ k r} (K13.jointInput x q) := by
  have e : {r : Full | CallerTest Y δ k r} = {r : Full | Met r.2.1 k} ∩ ⋃ i, ⋃ j, {_r : Full | dp i ∈ IGBlueprint.D ∧ dp j ∈ IGBlueprint.D} ∩
      ({r : Full | (quantum r.2.1 k).embed (dp i) ∈ onSphere Y} ∩ {r : Full | δ < dist ((quantum r.2.1 k).embed (dp i)) ((quantum r.2.1 k).embed (dp j))}) := by
    ext r; simp only [CallerTest, mem_iUnion, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [e]
  refine (met_null hF hC h6 hx hq k).inter (MeasurableSet.nullMeasurableSet ?_)
  exact .iUnion fun i => .iUnion fun j => (MeasurableSet.const _).inter ((embed_measurable k _ (P1990.meas_onSphere Y)).inter
    (measurableSet_lt measurable_const ((embed_measurable k _).dist (embed_measurable k _))))

end Law
end CriticalFK.P2056
#print axioms CriticalFK.P2056.callers_finite
#print axioms CriticalFK.P2056.cells_finite
#print axioms CriticalFK.P2056.callerTest_null
