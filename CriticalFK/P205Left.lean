import CriticalFK.P170Loops
import CriticalFK.P206Coding
import CriticalFK.P205Side
import IGBlueprint.Lib.N21_2FinOut

/-! P205: the left side of a wall is Borel in the wall. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P205

/-- The component of a point off a loop is open jointly in loop, point and target. -/
theorem isOpen_component : IsOpen {x : ST3.Loop × ST3.Sphere × ST3.Sphere |
    x.2.2 ∈ connectedComponentIn x.1.traceᶜ x.2.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨η, q, z⟩ hz
  have hz : z ∈ connectedComponentIn η.traceᶜ q := hz
  have hoc := (P170.trace_isClosed η).isOpen_compl
  have hinf : q ∈ η.traceᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hC : IsOpen (connectedComponentIn η.traceᶜ q) := hoc.connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn η.traceᶜ q) :=
    hC.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hinf)
  obtain ⟨p, hp⟩ := hpc.joinedIn _ (mem_connectedComponentIn hinf) z hz
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (hC.mem_nhds hz)
  obtain ⟨V, hVK, hVo, hzV, hVc⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance z K hK)
  obtain ⟨K', hK', hKs', hKc'⟩ := local_compact_nhds (hC.mem_nhds (mem_connectedComponentIn hinf))
  obtain ⟨V', hVK', hVo', hzV', hVc'⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance q K' hK')
  have hR : IsCompact (range p) := isCompact_range p.continuous
  have hRs : range p ⊆ η.traceᶜ := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hp t)
  have hm : Disjoint η.trace ((K' ∪ K) ∪ range p) := Set.disjoint_right.2 fun x hx hxt => by
    rcases hx with (hx | hx) | hx
    · exact connectedComponentIn_subset _ _ (hKs' hx) hxt
    · exact connectedComponentIn_subset _ _ (hKs hx) hxt
    · exact hRs hx hxt
  filter_upwards [prod_mem_nhds ((P170.isOpen_miss ((hKc'.union hKc).union hR)).mem_nhds hm)
    (prod_mem_nhds (hVo'.mem_nhds hzV') (hVo.mem_nhds hzV))] with x hx
  have hcon : IsPreconnected (V ∪ range p) :=
    hVc.isPreconnected.union z hzV ⟨1, p.target⟩ (isPreconnected_range p.continuous)
  have hcon' : IsPreconnected (V' ∪ (V ∪ range p)) :=
    hVc'.isPreconnected.union q hzV' (Or.inr ⟨0, p.source⟩) hcon
  refine hcon'.subset_connectedComponentIn (Or.inl hx.2.1) ?_ (Or.inr (Or.inl hx.2.2))
  rintro y (hy | hy | hy) hyt
  · exact Set.disjoint_left.1 hx.1 hyt (Or.inl (Or.inl (hVK' hy)))
  · exact Set.disjoint_left.1 hx.1 hyt (Or.inl (Or.inr (hVK hy)))
  · exact Set.disjoint_left.1 hx.1 hyt (Or.inr hy)

theorem isOpen_left (W : S10.Wall) : IsOpen W.left :=
  (P170.trace_isClosed W.loop).isOpen_compl.connectedComponentIn

theorem points_left (W : S10.Wall) : points (sideWindow W .left) = pt ⁻¹' W.left := by
  have h : IsOpen (pt ⁻¹' W.left) := (isOpen_left W).preimage OnePoint.continuous_coe
  exact h.interior_eq

/-- Walls whose left side contains a given compact set. -/
theorem measurableSet_left {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {W : S10.Wall | K ⊆ points (sideWindow W .left)} := by
  let := P12.loop_secondCountable
  have h : IsOpen {y : ST3.Loop × ST3.Sphere | ∀ z ∈ K,
      (pt z : ST3.Sphere) ∈ connectedComponentIn y.1.traceᶜ y.2} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun q : (ST3.Loop × ST3.Sphere) × ℂ =>
        ((q.1.1, q.1.2, pt q.2) : ST3.Loop × ST3.Sphere × ST3.Sphere) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
        (OnePoint.continuous_coe.comp continuous_snd))
    have h1 : ((y.1, y.2, pt z) : ST3.Loop × ST3.Sphere × ST3.Sphere) ∈
        {x : ST3.Loop × ST3.Sphere × ST3.Sphere |
          x.2.2 ∈ connectedComponentIn x.1.traceᶜ x.2.1} := hy z hz
    exact (hc.tendsto (y, z)).eventually (isOpen_component.mem_nhds h1)
  have hm : Measurable fun W : S10.Wall => (W.loop, W.leftPoint) :=
    P206.measurable_wallCode.fst.prodMk P206.measurable_wallCode.snd.fst
  convert hm h.measurableSet using 1
  ext W
  rw [mem_ofPred_eq, points_left]
  rfl

theorem measurable_green_left (φ ψ : ℂ → ℝ) :
    Measurable fun W : S10.Wall => greenCov (points (sideWindow W .left)) φ ψ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun W => (sideWindow W .left).isOpen)
    (fun _ hK => measurableSet_left hK) φ ψ

/-- Every valid wall has a rational ball in its left side. -/
theorem exists_ball_left {W : S10.Wall} (hW : W.Valid) : ∃ (c : ℚ × ℚ) (r : ℚ), 0 < r ∧
    Metric.closedBall (⟨c.1, c.2⟩ : ℂ) r ⊆ points (sideWindow W .left) := by
  have ho : IsOpen (points (sideWindow W .left)) := (sideWindow W .left).isOpen
  have hne : (points (sideWindow W .left)).Nonempty := by
    rw [points_left]
    have h1 : W.leftPoint ∈ W.left := mem_connectedComponentIn hW.2
    have h2 : Dense (range (pt : ℂ → Sph)) := OnePoint.denseRange_coe
    obtain ⟨_, h3, z, rfl⟩ := h2.inter_open_nonempty _ (isOpen_left W) ⟨_, h1⟩
    exact ⟨z, h3⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho z hz
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < ε / 2 by linarith)
  have hr0' : (0:ℝ) < r := hr0
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re < z.re + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im < z.im + r / 2 by linarith)
  refine ⟨(a, b), r, by exact_mod_cast hr0, fun w hw => hb ?_⟩
  rw [Metric.mem_closedBall] at hw
  have h4 : dist (⟨a, b⟩ : ℂ) z ≤ r := by
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  rw [Metric.mem_ball]
  linarith [dist_triangle w (⟨a, b⟩ : ℂ) z]

end CriticalFK.P205
