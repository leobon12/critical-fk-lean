import CriticalFK.P201Dir
import IGBlueprint.Lib.N11_4Modulus

/-! P201: an exterior Dirichlet window is a conformal image of a disc without one point, and that
point is not one of the rational points which name the cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical

namespace CriticalFK.P201

/-- A window without a point. -/
def pn (D : Window) (q : ℂ) : Window := ⟨(D : Set ℂ) \ {q}, D.isOpen.sdiff isClosed_singleton⟩

theorem mem_pn {D : Window} {q z : ℂ} : z ∈ pn D q ↔ z ∈ D ∧ z ≠ q := Iff.rfl

theorem pn_le (D : Window) (q : ℂ) : pn D q ≤ D := fun _ h => h.1

/-- The chart of an exterior window `U`. -/
structure Punct (D U : Window) (q : ℂ) (f g : ℂ → ℂ) : Prop where
  dir : (∃ f, IsUniformization f disc (onSphere D)) ∧ IsBounded (points D)
  qD : q ∈ D
  qr : ∀ n, rationalPoint n ≠ q
  hf : IsConformalBijection f (pn D q : Set ℂ) (U : Set ℂ)
  hg : IsConformalBijection g (U : Set ℂ) (pn D q : Set ℂ)
  gf : ∀ z ∈ pn D q, g (f z) = z
  fg : ∀ z ∈ U, f (g z) = z
  inf : Tendsto f (𝓝[≠] q) (cobounded ℂ)
  inf' : Tendsto g (cobounded ℂ) (𝓝 q)
  ub : IsBounded (U : Set ℂ)ᶜ
  uc : IsConnected (U : Set ℂ)ᶜ
  un : IsConnected (U : Set ℂ)

/-- Uniformizations are open. -/
theorem unif_open {F : SphereMap} {V : Region} (hF : IsUniformization F disc V) (hne : (V)ᶜ.Nonempty)
    {S : Set Sph} (hS : IsOpen S) (hSd : S ⊆ disc) : IsOpen (F '' S) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hM, hg⟩ := MoT.S05M7.move (MoT.S05M7.disc_half hF) x
  have hp : pole ∉ M '' V := by
    rintro ⟨y, hy, e⟩
    exact hx (M.injective (hM.trans e.symm) ▸ hy)
  set T := Lib.HydroBdry.T
  have h1 : IsOpen (T ⁻¹' S) := hS.preimage T.continuous
  have h2 : T ⁻¹' S ⊆ half := by
    intro y hy
    have : T y ∈ T '' half := by rw [Lib.HydroBdry.T_image_half]; exact hSd hy
    obtain ⟨w, hw, e⟩ := this
    exact T.injective e ▸ hw
  have h3 := Lib.N11_4F.Room.chart_open_sph hg hp h1 h2
  have e : (M ∘ F ∘ T) '' (T ⁻¹' S) = M '' (F '' S) := by
    rw [image_comp, image_comp, image_preimage_eq _ T.surjective]
  rw [e] at h3
  exact M.isOpen_image.1 h3

theorem tendsto_pt_cobounded : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

theorem tendsto_of_pt {X : Type} {l : Filter X} {u : X → ℂ} (h : Tendsto (fun x => pt (u x)) l (𝓝 pole)) :
    Tendsto u l (cobounded ℂ) := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
  exact tendsto_comap_iff.2 h

/-- **The chart.** -/
theorem exists_punct {U : Window} (h : ∃ f, IsUniformization f disc (onSphere U ∪ {pole})) :
    ∃ (D : Window) (q : ℂ) (f g : ℂ → ℂ), Punct D U q f g := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨un, ⟨ub, uc⟩, -⟩ := dirichlet_iff2.1 ⟨F, hF⟩
  have hopen : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hVne : (onSphere U ∪ {pole})ᶜ.Nonempty := by rw [ext_compl]; exact uc.nonempty.image _
  obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hFq⟩ := hF.2.2.1.surjOn (show pole ∈ onSphere U ∪ {pole} from Or.inr rfl)
  -- a translation which moves the point away from the rational points
  obtain ⟨t, ht⟩ : ∃ t : ℂ, ∀ n, rationalPoint n ≠ q₀ + t := by
    have hc : (range fun n => rationalPoint n - q₀).Countable := countable_range _
    obtain ⟨t, ht⟩ := (hc.dense_compl ℂ).nonempty
    exact ⟨t, fun n e => ht ⟨n, by simp [e]⟩⟩
  set D : Window := ⟨Metric.ball t 1, Metric.isOpen_ball⟩ with hD
  have memD : ∀ z, z ∈ D ↔ z - t ∈ Metric.ball (0 : ℂ) 1 := fun z => by
    show z ∈ Metric.ball t 1 ↔ _
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm]
  set q := q₀ + t with hq
  have hqt : q - t = q₀ := by rw [hq]; ring
  set f : ℂ → ℂ := fun z => localCoord F (z - t) with hf
  have hFm : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ q₀ → F (pt w) ∈ onSphere U := fun w hw hne =>
    (hF.2.2.1.mapsTo ⟨w, hw, rfl⟩).resolve_right fun e => hne <| hopen.injective
      (hF.2.2.1.injOn ⟨w, hw, rfl⟩ ⟨q₀, hq₀, rfl⟩ (Eq.trans e hFq.symm))
  have hpt : ∀ z ∈ pn D q, pt (f z) = F (pt (z - t)) ∧ f z ∈ U := by
    rintro z ⟨h1, h2⟩
    obtain ⟨u, hu, e⟩ := hFm (z - t) ((memD z).1 h1) fun e => h2 (by
      show z = q; rw [hq, ← e]; ring)
    have : f z = u := by show value (F (pt (z - t))) = u; rw [← e]; rfl
    rw [this]; exact ⟨e, hu⟩
  have hconf : IsConformalBijection f (pn D q : Set ℂ) (U : Set ℂ) := by
    refine ⟨fun z hz => ?_, fun z hz => (hpt z hz).2, fun z hz w hw e => ?_, fun u hu => ?_⟩
    · have h1 : DifferentiableAt ℂ (localCoord F) (z - t) := by
        refine hF.2.2.2.2 _ ⟨z - t, (memD z).1 hz.1, rfl⟩ fun e => ?_
        rw [← (hpt z hz).1] at e; exact OnePoint.coe_ne_infty _ e
      exact (h1.comp z (differentiableAt_id.sub_const t)).differentiableWithinAt
    · have e1 : F (pt (z - t)) = F (pt (w - t)) := by rw [← (hpt z hz).1, ← (hpt w hw).1, e]
      have e2 := hopen.injective (hF.2.2.1.injOn ⟨_, (memD z).1 hz.1, rfl⟩ ⟨_, (memD w).1 hw.1, rfl⟩ e1)
      simpa using congrArg (· + t) e2
    · obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hF.2.2.1.surjOn (show pt u ∈ onSphere U ∪ {pole} from Or.inl ⟨u, hu, rfl⟩)
      have hwz : w + t ∈ pn D q := by
        refine ⟨(memD _).2 (by rw [add_sub_cancel_right]; exact hw), fun e' => ?_⟩
        have : w = q₀ := by
          have e'' : w + t = q₀ + t := e'
          simpa using e''
        subst this
        exact OnePoint.coe_ne_infty u (e.symm.trans hFq)
      refine ⟨w + t, hwz, hopen.injective ?_⟩
      show pt (f (w + t)) = pt u
      rw [(hpt _ hwz).1, add_sub_cancel_right, e]
  set g := Function.invFunOn f (pn D q : Set ℂ)
  have hgm : ∀ z ∈ U, g z ∈ pn D q ∧ f (g z) = z := fun z hz =>
    ⟨Function.invFunOn_mem (hconf.2.surjOn hz), Function.invFunOn_eq (hconf.2.surjOn hz)⟩
  refine ⟨D, q, f, g, ⟨?_, ?_, ht, hconf, InteractingSLE.isConformalBijection_invFunOn (pn D q).isOpen hconf,
    fun z hz => hconf.2.injOn.leftInvOn_invFunOn hz, fun z hz => (hgm z hz).2, ?_, ?_, ub, uc, un⟩⟩
  · refine dirichlet_iff1.2 ⟨Metric.isConnected_ball one_pos, Metric.isBounded_ball, ?_⟩
    have h1 : IsPreconnected (Metric.ball t 1)ᶜ := by
      have h2 := (Lib.N34_4.isPreconnected_compl_closedBall t (zero_le_one (α := ℝ))).closure
      rwa [closure_compl, interior_closedBall t one_ne_zero] at h2
    refine ⟨nonempty_compl.2 fun h => ?_, h1⟩
    have h2 : Metric.ball t 1 = univ := h
    have := h2 ▸ (Metric.isBounded_ball (x := t) (r := 1))
    exact NormedSpace.unbounded_univ ℝ ℂ this
  · exact (memD q).2 (hqt ▸ hq₀)
  · refine tendsto_of_pt ?_
    have h1 : ContinuousAt F (pt q₀) := hF.2.2.2.1.continuousAt (hF.1.1.mem_nhds ⟨q₀, hq₀, rfl⟩)
    have h2 : Tendsto (fun z : ℂ => F (pt (z - t))) (𝓝 q) (𝓝 pole) := by
      have h3 : Tendsto (fun z : ℂ => pt (z - t)) (𝓝 q) (𝓝 (pt q₀)) := by
        have : Continuous fun z : ℂ => pt (z - t) := hopen.continuous.comp (continuous_id.sub continuous_const)
        have h4 := this.tendsto q
        rwa [hqt] at h4
      have h5 := h1.tendsto.comp h3
      rwa [hFq] at h5
    refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (D.isOpen.mem_nhds ((memD q).2 (hqt ▸ hq₀)))] with z h3 h4
    exact (hpt z ⟨h4, h3⟩).1.symm
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set S : Set Sph := pt '' (Metric.ball q₀ ε ∩ Metric.ball 0 1)
    have hS : IsOpen (F '' S) := unif_open hF hVne
      (hopen.isOpenMap _ (Metric.isOpen_ball.inter Metric.isOpen_ball)) (image_mono inter_subset_right)
    have hpS : pole ∈ F '' S := ⟨pt q₀, ⟨q₀, ⟨Metric.mem_ball_self hε, hq₀⟩, rfl⟩, hFq⟩
    have h1 := tendsto_pt_cobounded (hS.mem_nhds hpS)
    have h2 : (U : Set ℂ) ∈ cobounded ℂ := by
      have := isBounded_def.1 ub
      rwa [compl_compl] at this
    filter_upwards [h1, h2] with w hw hwU
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hw
    obtain ⟨h3, h4⟩ := hgm w hwU
    have e2 : F (pt (g w - t)) = F (pt v) := by rw [← (hpt _ h3).1, h4, e]
    have e3 := hopen.injective (hF.2.2.1.injOn ⟨_, (memD _).1 h3.1, rfl⟩ ⟨_, hv.2, rfl⟩ e2)
    rw [dist_eq_norm, show g w - q = (g w - t) - q₀ by rw [hq]; ring, e3, ← dist_eq_norm]
    exact hv.1

end CriticalFK.P201
