import CriticalFK.P1974Point
import CriticalFK.P1946Pull
import CriticalFK.P227ChartLayer

/-! P1974: **a chart of a part of the domain**: the chart q of D after a conformal map f of the disk into the disk, continuous and injective on the closed
disk, is a chart of its image, and pulls the fields back, also across infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1974
open S11 P223 MoT

variable {q q' : QuantumChart} {D D' : Window} {f : ℂ → ℂ}

/-- The chart q' is q after f. -/
structure Under (q q' : QuantumChart) (f : ℂ → ℂ) : Prop where
  conf : Conf f dWin dWin
  cont : ContinuousOn f (Metric.closedBall 0 1)
  inj : InjOn f (Metric.closedBall 0 1)
  eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q'.embed z = q.embed (f z)

theorem pts : points dWin = IGBlueprint.D := P189.points_disk

theorem Under.maps (u : Under q q' f) : MapsTo f IGBlueprint.D IGBlueprint.D := by
  have := u.conf.maps; rwa [pts] at this

theorem Under.closed (u : Under q q' f) : MapsTo f (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  have := u.maps.closure_of_continuousOn (by change ContinuousOn f cB; rw [cB_eq]; exact u.cont)
  change MapsTo f cB cB at this
  rwa [cB_eq] at this

theorem Under.eq_on (u : Under q q' f) {z : ℂ} (hz : z ∈ IGBlueprint.D) : q'.embed z = q.embed (f z) := u.eq z (Metric.ball_subset_closedBall hz)

theorem Under.image (u : Under q q' f) : q'.embed '' IGBlueprint.D = q.embed '' (f '' IGBlueprint.D) := by
  rw [image_image]; exact image_congr fun z hz => u.eq_on hz

/-- A chart maps open parts of the disk to open sets of the sphere. -/
theorem fits_open (h : Fits q D) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ IGBlueprint.D) : IsOpen (q.embed '' O) := by
  have hE : IsOpen (q.embed '' IGBlueprint.D) := by
    obtain ⟨⟨R, -, h2⟩, -⟩ := h
    rw [embed_image h2]; exact h2.2.1.1
  have e : q.embed '' O = q.embed '' IGBlueprint.D ∩ q.inverse ⁻¹' O := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem _ (hs hz), by rw [mem_preimage, q.inverse_embed h.2 (D_cB (hs hz))]; exact hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      rw [mem_preimage, q.inverse_embed h.2 (D_cB hz)] at hp
      exact mem_image_of_mem _ hp
  rw [e]
  exact (h.inverse_cont.mono (image_mono subset_closure)).isOpen_inter_preimage hE hO

theorem under_open (h : Fits q D) (u : Under q q' f) : IsOpen (q'.embed '' IGBlueprint.D) := by
  rw [u.image]
  refine fits_open h ?_ u.maps.image_subset
  rw [← pts]; exact P475.conf_open u.conf dWin.isOpen Subset.rfl

theorem under_le (h : Fits q D) (u : Under q q' f) (hD : points D' = pt ⁻¹' (q'.embed '' IGBlueprint.D)) : D' ≤ D := by
  intro z hz
  have hz : z ∈ points D' := hz
  rw [hD, u.image] at hz
  exact h.mem_iff.1 (image_mono u.maps.image_subset hz)

/-- **The image is a domain with the chart q'.** -/
theorem under_fits (h : Fits q D) (u : Under q q' f) (hD : points D' = pt ⁻¹' (q'.embed '' IGBlueprint.D)) : Fits q' D' := by
  have hi : InjOn q'.embed cB := by
    intro x hx y hy e
    rw [cB_eq] at hx hy
    rw [u.eq x hx, u.eq y hy] at e
    exact u.inj hx hy (h.2 (cB_eq ▸ u.closed hx) (cB_eq ▸ u.closed hy) e)
  obtain ⟨hc, hj⟩ := P227.sphere_embed hi
  have hd : IsRegion disc := by obtain ⟨⟨R, -, h2⟩, -⟩ := h; exact h2.1
  have hcD : IsConnected IGBlueprint.D := ⟨⟨0, Metric.mem_ball_self one_pos⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  refine ⟨⟨q'.embed '' IGBlueprint.D, hD.symm, hd, ⟨under_open h u, hcD.image _ q'.continuous_embed.continuousOn⟩,
    ⟨?_, hj.mono subset_closure, ?_⟩, hc.mono subset_closure, ?_⟩, hi⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro z ⟨x, hx, e⟩ hp
    obtain rfl : x = z := OnePoint.coe_injective e
    have hp : q'.embed x ≠ pole := hp
    rw [u.eq_on hx] at hp
    have h1 := h.coord_diff (u.maps hx) hp
    have h2 : DifferentiableAt ℂ f x := u.conf.diff.differentiableAt (dWin.isOpen.mem_nhds (by change x ∈ points dWin; rw [pts]; exact hx))
    refine (h1.comp x h2).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    show value (q'.embed y) = value (q.embed (f y))
    rw [u.eq_on hy]

theorem under_off (u : Under q q' f) : Conf f (offPole q') (offPole q) := by
  have hle : ∀ z ∈ points (offPole q'), z ∈ points dWin := fun z hz => by
    rw [points_offPole] at hz; rw [pts]; exact hz.1
  refine ⟨u.conf.diff.mono hle, u.conf.inj.mono hle, fun z hz => ?_⟩
  rw [points_offPole, poles_closed] at hz ⊢
  exact ⟨u.maps hz.1, by rw [mem_preimage, ← u.eq_on hz.1]; exact hz.2⟩

theorem off_le (q : QuantumChart) : offPole q ≤ dWin := fun z hz => by
  have hz : z ∈ points (offPole q) := hz
  rw [points_offPole] at hz
  change z ∈ points dWin
  rw [pts]; exact hz.1

/-- **The fields go with the chart.** -/
theorem under_pulls (h : Fits q D) (h' : Fits q' D') (u : Under q q' f) (γ : ℝ) {U U' : Window} (hU : D ≤ U) (hU' : D' ≤ U') (hUU : U' ≤ U)
    {L : Fld U} {k : Fld dWin} (hp : q.Pulls (Q γ) L k) : q'.Pulls (Q γ) (restrictField U' L) (chg γ dWin f k) := by
  have ho := under_off u
  have hc := P231.coord_into h
  have hc' := P231.coord_into h'
  have hcU : Conf q'.coord (offPole q') U' := ⟨hc'.diff, hc'.inj, fun z hz => hU' (hc'.maps hz)⟩
  refine ⟨?_, fun z hz => ?_⟩
  · have e : restrictField (offPole q') (chg γ dWin f k) = chg γ (offPole q') q'.coord (restrictField U' L) := by
      rw [S03S2.rest_chg γ u.conf (off_le q'), ← S03S2.chg_rest γ ho (off_le q), P231.pulls_off h γ hU hp, chg_comp γ hc ho,
        S03S2.chg_rest γ (hc.comp ho) hU, S03S2.chg_rest γ hcU hUU]
      refine S03S2.chg_congr' γ (fun z hz => ?_) L
      rw [points_offPole] at hz
      show value (q.embed (f z)) = value (q'.embed z)
      rw [u.eq_on hz.1]
    show PullAdd q'.coord (corr γ q'.coord) (restrictField U' L) (restrictField (offPole q') (chg γ dWin f k))
    rw [e]
    exact P1946.pullAdd_rel hcU (hcU.corr_cont γ) _
  · refine noPoint_conf u.conf (by rw [pts]; exact hz.1) (hp.2 _ ⟨u.maps hz.1, ?_⟩) (u.conf.corr_cont γ)
    rw [← u.eq_on hz.1]; exact hz.2

end CriticalFK.P1974
