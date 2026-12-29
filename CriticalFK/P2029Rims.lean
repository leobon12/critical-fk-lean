import CriticalFK.P2029Point
import CriticalFK.P2029Ends
import CriticalFK.P2056
import CriticalFK.P2072Nest

/-! P2029, part 5: **small balls miss the rims.** For almost every exploration the images of the small balls miss the rim of any given caller (`clear_ev`); this is an event up to a null set (`clear_null`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open S10 S11 CriticalFK.I01
open P1868 (Full)
open P1602 (shellShift shellSphere)
open P1899 (size balls)
open P1991 (Known)
open K13 (Met caller quantum Input Data IsExploration)

/-- The rim in the chart. -/
theorem rim_eq {r : Full} (h : Known (r.1.1,r.2)) {k : ℕ} (hk : Met r.2.1 k) :
    frontier (callerRegion (K13.alone r.2.1) 0 k) = (quantum r.2.1 k).embed '' Metric.sphere (0:ℂ) 1 := by
  have f := P1864.fits_of (h.shown.charts k hk)
  have ho : IsOpen (callerRegion (K13.alone r.2.1) 0 k) := P2072.region_open h.facts hk
  have e1 : callerRegion (K13.alone r.2.1) 0 k = (quantum r.2.1 k).embed '' IGBlueprint.D := rfl
  have e2 : closure (callerRegion (K13.alone r.2.1) 0 k) = (quantum r.2.1 k).embed '' P223.cB := by
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal (image_mono fun v hv => P223.D_cB hv) ?_
      rw [P231.closed_image f]; exact isClosed_closure
    · rintro _ ⟨v,hv,rfl⟩; exact P2056.embed_closed _ v
  rw [ho.frontier_eq, e2, e1]
  ext u
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,h2⟩
    have h3 : ‖v‖ ≤ 1 := P223.mem_cB.1 hv
    refine ⟨v,?_,rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm h3 (not_lt.1 fun h4 => h2 ⟨v,mem_ball_zero_iff.2 h4,rfl⟩)
  · rintro ⟨v,hv,rfl⟩
    have h3 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hc : v ∈ P223.cB := P223.mem_cB.2 h3.le
    refine ⟨⟨v,hc,rfl⟩,?_⟩
    rintro ⟨w,hw,e⟩
    have := f.2 (P223.D_cB hw) hc e
    subst this
    exact absurd h3 (mem_ball_zero_iff.1 hw).ne

theorem balls_compact (c : S15.GridCode) (S : Finset ℂ) (ρ : ℝ) : IsCompact (shellSphere c '' balls S ρ) := by
  have h1 : IsCompact (balls S ρ) := (S.isCompact_biUnion fun s _ => isCompact_closedBall s ρ).image OnePoint.continuous_coe
  refine h1.image ?_
  rw [P1897.shell_aff]; exact (P1917.aff _ _ _).continuous

/-- Dense points of the circle. -/
def cs (j : ℕ) : ℂ := (TopologicalSpace.denseSeq Circle j : ℂ)

/-- `Clear` in countably many words. -/
def Test (c : S15.GridCode) (S : Finset ℂ) (ρ : ℝ) (k : ℕ) (r : Full) : Prop :=
  ∃ m : ℕ, ∀ j, (quantum r.2.1 k).embed (cs j) ∉ Metric.thickening (1 / ((m : ℝ) + 1)) (shellSphere c '' balls S ρ)

theorem clear_iff {c : S15.GridCode} {S : Finset ℂ} {ρ : ℝ} {r : Full} (h : Known (r.1.1,r.2)) {k : ℕ} (hk : Met r.2.1 k) : Clear c S ρ k r ↔ Test c S ρ k r := by
  have hK := balls_compact c S ρ
  have hc := (quantum r.2.1 k).continuous_embed
  unfold Clear
  rw [rim_eq h hk]
  constructor
  · intro hd
    have hR : IsCompact ((quantum r.2.1 k).embed '' Metric.sphere (0:ℂ) 1) := (isCompact_sphere _ _).image hc
    obtain ⟨δ,h1,h2⟩ := hK.exists_thickening_subset_open hR.isClosed.isOpen_compl hd.subset_compl_left
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt h1
    refine ⟨m,fun j hj => h2 (Metric.thickening_mono hm.le _ hj) ⟨cs j,?_,rfl⟩⟩
    rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _
  · rintro ⟨m,hm⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨v,hv,rfl⟩ hb
    have hp : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have ho : IsOpen {u : Circle | (quantum r.2.1 k).embed (u : ℂ) ∈ Metric.thickening (1 / ((m : ℝ) + 1)) (shellSphere c '' balls S ρ)} :=
      Metric.isOpen_thickening.preimage (hc.comp continuous_subtype_val)
    obtain ⟨_,h1,j,rfl⟩ := (TopologicalSpace.denseRange_denseSeq Circle).inter_open_nonempty _ ho
      ⟨⟨v,hv⟩,Metric.self_subset_thickening hp _ hb⟩
    exact hm j h1

section Law
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

theorem clear_null (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (c : S15.GridCode) (S : Finset ℂ) (ρ : ℝ) (k : ℕ) :
    NullMeasurableSet {r : Full | Met r.2.1 k → Clear c S ρ k r} (K13.jointInput x q) := by
  have m1 : MeasurableSet {r : Full | Test c S ρ k r} := by
    simp only [Test, ofPred_exists, ofPred_forall]
    exact .iUnion fun m => .iInter fun j => (P2056.embed_measurable k (cs j)) Metric.isOpen_thickening.measurableSet.compl
  refine ((P2056.met_null hF hC h6 hx hq k).compl.union m1.nullMeasurableSet).congr ?_
  filter_upwards [P2056.known_ae hF hC h6 hx hq] with r hr
  refine propext ⟨fun h hk => (clear_iff hr.1 hk).2 (h.resolve_left fun h2 => h2 hk),fun h => ?_⟩
  by_cases hk : Met r.2.1 k
  · exact .inr ((clear_iff hr.1 hk).1 (h hk))
  · exact .inl hk

theorem clear_ev (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h5 : S44.P5_3) (hd : S44.Q13_dense) (m2 : S44.Q13_fresh) (hF : FieldInputMeasurable) (hx : IsSurface κ x)
    (hq : IsExploration q (inputLaw x)) (c : S15.GridCode) (S : Finset ℂ) {ρ : ℕ → ℝ} (h0 : Tendsto ρ atTop (𝓝 0)) :
    ∀ᵐ r ∂K13.jointInput x q, ∀ k, Met r.2.1 k → ∀ᶠ n in atTop, Clear c S (ρ n) k r := by
  have h1 : ∀ᵐ r ∂K13.jointInput x q, ∀ s ∈ S, ∀ k, Met r.2.1 k → shellShift c + size c * s ∉ frontier (points (caller r.2.1 k).node.domain) :=
    (ae_ball_iff S.countable_toSet).2 fun s _ => rim_free hC h6 hs h5 hd m2 hF hx hq _
  filter_upwards [h1,P2056.known_ae hF hC h6 hx hq] with r a1 a2 k hk
  have hc := a2.1.shown.charts k hk
  let F := frontier (callerRegion (K13.alone r.2.1) 0 k)
  let g : ℂ → Sph := fun w => shellSphere c (pt w)
  have hg : Continuous g := by
    show Continuous fun w => shellSphere c (pt w)
    rw [P1897.shell_aff]; exact (P1917.aff _ _ _).continuous.comp OnePoint.continuous_coe
  have ho : IsOpen (g ⁻¹' Fᶜ) := isClosed_frontier.isOpen_compl.preimage hg
  have hs' : ∀ s ∈ S, ∀ᶠ n in atTop, Metric.closedBall s (ρ n) ⊆ g ⁻¹' Fᶜ := fun s hs => by
    have h2 : s ∈ g ⁻¹' Fᶜ := fun h3 => a1 s hs k hk (by
      have e : pt ⁻¹' callerRegion (K13.alone r.2.1) 0 k = points (caller r.2.1 k).node.domain := ext fun v => P1864.mem_region hc
      rw [← e]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe (callerRegion (K13.alone r.2.1) 0 k)).le h3)
    obtain ⟨δ,h3,h4⟩ := Metric.isOpen_iff.1 ho s h2
    filter_upwards [h0.eventually (gt_mem_nhds h3)] with n hn
    exact (Metric.closedBall_subset_ball hn).trans h4
  filter_upwards [(eventually_all_finset S).2 hs'] with n hn
  refine disjoint_left.2 fun u hu hb => ?_
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hb
  obtain ⟨s,hs,hw⟩ := mem_iUnion₂.1 hw
  exact hn s hs hw hu

end Law
end CriticalFK.P2029
#print axioms CriticalFK.P2029.clear_null
#print axioms CriticalFK.P2029.clear_ev
