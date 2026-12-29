import CriticalFK.P157Node
import CriticalFK.P121Analytic

/-! P157: the closed domains of the nodes, their boundaries and diameters. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 S05 S04

variable {f : ℂ → ℂ}

lemma nc_open (h : Noncollapsed f) : IsOpen (f '' ball 0 1) :=
  QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.2.1 h.2.2 isOpen_ball Subset.rfl

lemma nc_closure (h : Noncollapsed f) : closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image_of_continuousOn h.1).isClosed) ?_
  exact closed_of_open h.1 Subset.rfl

lemma nc_off (h : Noncollapsed f) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : f z ∉ f '' ball 0 1 := by
  rintro ⟨x, hx, e⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hx)
  have ho : IsOpen (f '' ball 0 r) := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.2.1 h.2.2
    isOpen_ball (ball_subset_ball hr2.le)
  have hzc : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have h1 : ∀ᶠ y in 𝓝[ball 0 1] z, f y ∈ f '' ball 0 r :=
    ((h.1 z hzc).mono ball_subset_closedBall) (ho.mem_nhds (e ▸ mem_image_of_mem f (mem_ball_zero_iff.2 hr1)))
  have h2 : ∀ᶠ y in 𝓝[ball 0 1] z, r < ‖y‖ := by
    refine nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_const_lt ?_)
    change r < ‖z‖; rwa [mem_sphere_zero_iff_norm.1 hz]
  have hne : (𝓝[ball (0 : ℂ) 1] z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]; exact hzc
  obtain ⟨y, ⟨⟨y', hy', e'⟩, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have : y' = y := h.2.2 (ball_subset_ball hr2.le hy') h5 e'
  rw [this] at hy'
  exact absurd (mem_ball_zero_iff.1 hy') (not_lt.2 h4.le)

lemma nc_frontier (h : Noncollapsed f) : frontier (f '' ball 0 1) = f '' sphere 0 1 := by
  rw [frontier, (nc_open h).interior_eq, nc_closure h]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    refine ⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun hl => ?_)), rfl⟩
    exact hz ⟨x, mem_ball_zero_iff.2 hl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, nc_off h hx⟩

lemma nc_diam (h : Noncollapsed f) : ediam (closure (f '' ball 0 1)) ≤ ediam (frontier (f '' ball 0 1)) := by
  rw [nc_closure h, nc_frontier h]
  exact P121.U4_7_domain_of f h.2.1 h.1

/-- Nested images of the disk with the same boundary are equal. -/
lemma eq_of_frontier {U V : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected V) (hVo : IsOpen V) (hUV : U ⊆ V)
    (hne : U.Nonempty) (h : frontier U = frontier V) : U = V := by
  refine Subset.antisymm hUV ?_
  refine hc.subset_of_closure_inter_subset hU (hne.mono fun x hx => ⟨hUV hx, hx⟩) ?_
  rintro x ⟨hx, hxV⟩
  by_contra hn
  have : x ∈ frontier U := by rw [frontier, hU.interior_eq]; exact ⟨hx, hn⟩
  rw [h, frontier, hVo.interior_eq] at this
  exact this.2 hxV

lemma nc_conn (h : Noncollapsed f) : IsPreconnected (f '' ball 0 1) :=
  (convex_ball (0 : ℂ) 1).isPreconnected.image _ (h.1.mono ball_subset_closedBall)

/-- On the closed unit disk a set of large Euclidean diameter has a large spherical diameter. -/
lemma sphere_diam {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ S : Set ℂ, S ⊆ closedBall 0 1 →
    ENNReal.ofReal ε ≤ ediam S → δ < Metric.diam (OnePoint.some '' S : Set ST3.Sphere) := by
  set K : Set (ℂ × ℂ) := (closedBall 0 1 ×ˢ closedBall 0 1) ∩ {p | ε / 2 ≤ dist p.1 p.2} with hK
  have hKc : IsCompact K := ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hF : Continuous fun p : ℂ × ℂ => dist (OnePoint.some p.1 : ST3.Sphere) (OnePoint.some p.2) :=
    (OnePoint.continuous_coe.comp continuous_fst).dist (OnePoint.continuous_coe.comp continuous_snd)
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ p ∈ K, δ < dist (OnePoint.some p.1 : ST3.Sphere) (OnePoint.some p.2) := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p, hp, hm⟩ := hKc.exists_isMinOn hne hF.continuousOn
      have hpos : 0 < dist (OnePoint.some p.1 : ST3.Sphere) (OnePoint.some p.2) := by
        refine dist_pos.2 fun e => ?_
        have : p.1 = p.2 := OnePoint.coe_injective e
        have h2 : ε / 2 ≤ dist p.1 p.2 := hp.2
        rw [this, dist_self] at h2; linarith
      exact ⟨_, half_pos hpos, fun q hq => (half_lt_self hpos).trans_le (hm hq)⟩
  refine ⟨δ, hδ, fun S hS hd => ?_⟩
  have h1 : ENNReal.ofReal (ε / 2) < ediam S :=
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)).trans_le hd
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ S, ∃ y ∈ S, ENNReal.ofReal (ε / 2) < edist x y := by
    by_contra hn
    push Not at hn
    exact absurd h1 (not_lt.2 (ediam_le hn))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hxy
  refine (h (x, y) ⟨⟨hS hx, hS hy⟩, hxy.le⟩).trans_le (dist_le_diam_of_mem ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  have hb : IsCompact (univ : Set ST3.Sphere) := isCompact_univ
  exact hb.isBounded.subset (subset_univ _)

end CriticalFK.P157
