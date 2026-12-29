import CriticalFK.P30RingTop
import CriticalFK.P30Box

/-! P30: the ring domain with its inner boundary inside the outer one, uniformized. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15 LQGMetric.JordanMap InteractingSLE.WangWu

/-- A Jordan ring as a map of the plane. -/
structure TopRing (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g cl2
  inj : InjOn g cl2

variable {g : ℂ → ℂ}

theorem TopRing.isOpen (H : TopRing g) : IsOpen (g '' op2) :=
  IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_op2 (H.cont.mono op2_sub) (H.inj.mono op2_sub)

theorem TopRing.jordan1 (H : TopRing g) : IsJordanCurve (g '' sphere 0 1) :=
  isJordan_scale one_pos (H.cont.mono s1_sub) (H.inj.mono s1_sub)

theorem TopRing.jordan2 (H : TopRing g) : IsJordanCurve (g '' sphere 0 2) :=
  isJordan_scale two_pos (H.cont.mono s2_sub) (H.inj.mono s2_sub)

theorem disjoint_images {S T : Set ℂ} (H : TopRing g) (hS : S ⊆ cl2) (hT : T ⊆ cl2)
    (h : ∀ z ∈ S, z ∉ T) : Disjoint (g '' S) (g '' T) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact h z hz (H.inj (hT hw) (hS hz) e ▸ hw)

theorem TopRing.d1 (H : TopRing g) : Disjoint (g '' op2) (g '' sphere 0 1) :=
  disjoint_images H op2_sub s1_sub fun z hz h => by
    have := hz.1; rw [mem_sphere_zero_iff_norm.1 h] at this; exact lt_irrefl _ this

theorem TopRing.d2 (H : TopRing g) : Disjoint (g '' op2) (g '' sphere 0 2) :=
  disjoint_images H op2_sub s2_sub fun z hz h => by
    have := hz.2; rw [mem_sphere_zero_iff_norm.1 h] at this; exact lt_irrefl _ this

theorem TopRing.d12 (H : TopRing g) : Disjoint (g '' sphere 0 1) (g '' sphere 0 2) :=
  disjoint_images H s1_sub s2_sub fun z hz h => by
    have h1 := mem_sphere_zero_iff_norm.1 hz
    rw [mem_sphere_zero_iff_norm.1 h] at h1; norm_num at h1

/-- The ring with its inner boundary is connected, so it lies on one side of the outer curve. -/
theorem TopRing.side (H : TopRing g) :
    g '' op2 ∪ g '' sphere 0 1 ⊆ jordanIn (g '' sphere 0 2) ∨
    g '' op2 ∪ g '' sphere 0 1 ⊆ jordanOut (g '' sphere 0 2) := by
  refine IsPreconnected.subset_jordanIn_or_subset_jordanOut H.jordan2 ?_
    (disjoint_union_left.2 ⟨H.d2, H.d12⟩)
  rw [← image_union]
  refine (isPreconnected_op2.subset_closure subset_union_left
    (union_subset subset_closure (s1_sub.trans cl2_sub_closure))).image g
    (H.cont.mono (union_subset op2_sub s1_sub))

theorem subset_closure_ann {r : ℝ} (hr : r < 1) (hr0 : 0 < r) : cann r ⊆ closure (ann r) := by
  intro z hz
  exact IGBlueprint.Lib.GrownRing.subset_closure_ann hr0 hr hz

theorem TopRing.uniform_in (H : TopRing g)
    (hin : g '' op2 ∪ g '' sphere 0 1 ⊆ jordanIn (g '' sphere 0 2)) :
    ∃ L h, RingPar L h (g '' op2) (g '' sphere 0 1) (g '' sphere 0 2) := by
  obtain ⟨Φ, Φc, Φi, Φd, Φb, Φs⟩ := jordan_disc H.jordan2
  have bc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  -- the inverse map
  set Ψ := Function.invFunOn Φ (closedBall 0 1) with hΨ
  have Ψc : ContinuousOn Ψ (Φ '' closedBall 0 1) :=
    continuousOn_inv_compact (isCompact_closedBall _ _) Φc Φi
  have ΨΦ : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (Φ z) = z := fun z hz => Φi.leftInvOn_invFunOn hz
  have all : g '' cl2 ⊆ Φ '' closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_lt_of_le hz.2 with e | e
    · have : g z ∈ g '' sphere 0 2 := mem_image_of_mem g (by simpa using e)
      rw [← Φs] at this; exact image_mono sphere_subset_closedBall this
    · have : g z ∈ jordanIn (g '' sphere 0 2) := hin (by
        rcases eq_or_lt_of_le hz.1 with e' | e'
        · exact Or.inr (mem_image_of_mem g (by simpa using e'.symm))
        · exact Or.inl (mem_image_of_mem g ⟨e', e⟩))
      rw [← Φb] at this; exact image_mono bc this
  have Ψg : ContinuousOn (fun z => Ψ (g z)) cl2 := Ψc.comp H.cont fun z hz => all (mem_image_of_mem g hz)
  have ΦΨ : ∀ z ∈ cl2, Ψ (g z) ∈ closedBall (0 : ℂ) 1 ∧ Φ (Ψ (g z)) = g z := fun z hz => by
    obtain ⟨w, hw, e⟩ := all (mem_image_of_mem g hz)
    exact ⟨Function.invFunOn_mem ⟨w, hw, e⟩, Function.invFunOn_eq ⟨w, hw, e⟩⟩
  have inBall : ∀ z ∈ cl2, g z ∈ jordanIn (g '' sphere 0 2) → Ψ (g z) ∈ ball (0 : ℂ) 1 := by
    intro z _ h
    rw [← Φb] at h
    obtain ⟨w, hw, e⟩ := h
    rw [← e, ΨΦ w (bc hw)]; exact hw
  -- the ring and the inner circle inside the disc
  set E : Set ℂ := ball 0 1 ∩ Φ ⁻¹' (g '' op2) with hE
  have hEo : IsOpen E := (Φc.mono bc).isOpen_inter_preimage isOpen_ball H.isOpen
  have hEe : E = (fun z => Ψ (g z)) '' op2 := by
    ext w; constructor
    · rintro ⟨hw, z, hz, e⟩
      exact ⟨z, hz, by show Ψ (g z) = w; rw [e, ΨΦ w (bc hw)]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨inBall z (op2_sub hz) (hin (Or.inl (mem_image_of_mem g hz))), by
        rw [mem_preimage, (ΦΨ z (op2_sub hz)).2]; exact mem_image_of_mem g hz⟩
  have hEc : IsPreconnected E := by
    rw [hEe]; exact isPreconnected_op2.image _ (Ψg.mono op2_sub)
  have hEne : E.Nonempty := by
    rw [hEe]; exact ⟨_, (3 / 2 : ℝ), by constructor <;> norm_num [abs_of_pos], rfl⟩
  set K1 : Set ℂ := (fun z => Ψ (g z)) '' sphere 0 1 with hK1
  have K1c : IsCompact K1 := (isCompact_sphere _ _).image_of_continuousOn (Ψg.mono s1_sub)
  have K1b : K1 ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact inBall z (s1_sub hz) (hin (Or.inr (mem_image_of_mem g hz)))
  have K1E : Disjoint K1 E := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    have := h.2
    rw [mem_preimage, (ΦΨ z (s1_sub hz)).2] at this
    exact disjoint_left.1 H.d1 this (mem_image_of_mem g hz)
  have mem_K1 : ∀ w ∈ closedBall (0 : ℂ) 1, Φ w ∈ g '' sphere 0 1 → w ∈ K1 := by
    rintro w hw ⟨z, hz, e⟩
    exact ⟨z, hz, by show Ψ (g z) = w; rw [e, ΨΦ w hw]⟩
  -- the rest of the disc is open
  set V : Set ℂ := ball 0 1 ∩ Φ ⁻¹' (g '' cl2)ᶜ with hV
  have cl2c : IsCompact cl2 := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  have hVo : IsOpen V := (Φc.mono bc).isOpen_inter_preimage isOpen_ball
    (cl2c.image_of_continuousOn H.cont).isClosed.isOpen_compl
  have hVE : Disjoint E V := disjoint_left.2 fun w h1 h2 => h2.2 (image_mono op2_sub h1.2)
  have part : ∀ w ∈ ball (0 : ℂ) 1, w ∉ K1 → w ∈ E ∪ V := by
    intro w hw hn
    by_cases h : Φ w ∈ g '' cl2
    · left
      obtain ⟨z, hz, e⟩ := h
      refine ⟨hw, z, ⟨lt_of_le_of_ne hz.1 fun h1 => ?_, lt_of_le_of_ne hz.2 fun h2 => ?_⟩, e⟩
      · exact hn (mem_K1 w (bc hw) ⟨z, by simpa using h1.symm, e⟩)
      · have h3 : Φ w ∈ jordanIn (g '' sphere 0 2) := by rw [← Φb]; exact mem_image_of_mem Φ hw
        exact h3.1 ⟨z, by simpa using h2, e⟩
    · exact Or.inr ⟨hw, h⟩
  -- a collar
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ w ∈ K1, ‖w‖ ≤ ρ := by
    have hne : K1.Nonempty := ⟨_, 1, by simp, rfl⟩
    obtain ⟨w, hw, hmax⟩ := K1c.exists_isMaxOn hne continuous_norm.continuousOn
    have h1 : ‖w‖ < 1 := by simpa using K1b hw
    exact ⟨max ‖w‖ (1 / 2), by positivity, max_lt h1 (by norm_num), fun v hv =>
      (hmax hv).trans (le_max_left _ _)⟩
  have collar : {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} ⊆ E := by
    refine (IGBlueprint.Lib.N79_2.isPreconnected_annulus ρ0 one_pos).subset_left_of_subset_union
      hEo hVo hVE (fun w hw => part w (by simpa using hw.2) fun h => ?_) ?_
    · exact absurd (hρ w h) (not_le.2 hw.1)
    · have h2 : (2 : ℂ) ∈ cl2 := by constructor <;> simp
      have hs : Ψ (g 2) ∈ sphere (0 : ℂ) 1 := by
        have : g 2 ∈ g '' sphere 0 2 := mem_image_of_mem g (by simp)
        rw [← Φs] at this
        obtain ⟨w, hw, e⟩ := this
        rw [← e, ΨΦ w (sphere_subset_closedBall hw)]; exact hw
      have ht : Tendsto (fun z => ‖Ψ (g z)‖) (𝓝[op2] 2) (𝓝 1) := by
        have := ((Ψg 2 h2).mono op2_sub).norm
        rw [ContinuousWithinAt, mem_sphere_zero_iff_norm.1 hs] at this
        exact this
      have hnb : (𝓝[op2] (2 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (cl2_sub_closure h2)
      obtain ⟨z, h3, h4⟩ := ((ht.eventually (lt_mem_nhds ρ1)).and self_mem_nhdsWithin).exists
      have h5 : Ψ (g z) ∈ E := by rw [hEe]; exact ⟨z, h4, rfl⟩
      exact ⟨Ψ (g z), ⟨h3, by simpa using h5.1⟩, h5⟩
  -- the filled inner part
  set K : Set ℂ := ball 0 1 \ E with hK
  have Kd : ball (0 : ℂ) 1 \ K = E := by rw [hK, diff_diff_right_self]; exact inter_eq_right.2 inter_subset_left
  have Kle : K = closedBall 0 ρ \ E := by
    ext w; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra h
      exact h2 (collar ⟨by simpa using h, by simpa using h1⟩)
    · rintro ⟨h1, h2⟩
      exact ⟨closedBall_subset_ball ρ1 h1, h2⟩
  have Kc : IsCompact K := by rw [Kle]; exact (isCompact_closedBall _ _).diff hEo
  have K1K : K1 ⊆ K := fun w hw => ⟨K1b hw, disjoint_left.1 K1E hw⟩
  have K1cl : K1 ⊆ closure E := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hEe]
    exact ((Ψg z (s1_sub hz)).mono op2_sub).mem_closure_image (cl2_sub_closure (s1_sub hz))
  have EK : E ⊆ Kᶜ := fun w hw h => h.2 hw
  have hfr : frontier K = K1 := by
    apply Subset.antisymm
    · intro w hw
      by_contra hn
      have hwK : w ∈ K := Kc.isClosed.frontier_subset hw
      have hwV : w ∈ V := (part w hwK.1 hn).resolve_left hwK.2
      refine hw.2 (mem_interior.2 ⟨V, fun v hv => ⟨hv.1, fun h => ?_⟩, hVo, hwV⟩)
      exact disjoint_left.1 hVE h hv
    · intro w hw
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure (K1K hw), closure_mono EK (K1cl hw)⟩
  have K1p : IsPreconnected K1 := by
    have h1 := IGBlueprint.Lib.N8_2Jordan.isPreconnected_of_isJordanCurve H.jordan1
    have : K1 = Ψ '' (g '' sphere 0 1) := (image_image Ψ g _).symm
    rw [this]
    exact h1.image Ψ (Ψc.mono ((image_mono s1_sub).trans all))
  have Kp : IsPreconnected K := by
    have := IGBlueprint.Lib.N8_2Jordan.isPreconnected_compl Kc.isClosed.isOpen_compl
      (by rw [frontier_compl, hfr]; exact K1p)
    rwa [compl_compl] at this
  have m1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have m2 : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have Knt : K.Nontrivial := by
    refine ⟨Ψ (g 1), K1K ⟨1, m1, rfl⟩, Ψ (g (-1)), K1K ⟨-1, m2, rfl⟩, fun e => ?_⟩
    have := congrArg Φ e
    rw [(ΦΨ _ (s1_sub m1)).2, (ΦΨ _ (s1_sub m2)).2] at this
    have := H.inj (s1_sub m1) (s1_sub m2) this
    norm_num [Complex.ext_iff] at this
  obtain ⟨L, hL, f, fd, fb, fc, fs, -, fi⟩ := IGBlueprint.Lib.N78_RingMap.ring_uniformization K Kc
    ⟨Knt.nonempty, Kp⟩ diff_subset Knt (by rw [Kd]; exact ⟨hEne, hEc⟩)
    (by rw [hfr]; exact locConn_image (Ψg.mono s1_sub))
  rw [Kd] at fb
  have hr0 := Real.exp_pos (-L)
  have hr1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have fE : MapsTo f (ann (Real.exp (-L))) E := fb.mapsTo
  have fcl : MapsTo f (cann (Real.exp (-L))) (closedBall 0 1) := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with e | e
    · exact sphere_subset_closedBall (fs.mapsTo (by simpa using e))
    rcases eq_or_lt_of_le hz.1 with e' | e'
    · exact bc (fi (by simpa using e'.symm)).1
    · exact bc (fE ⟨e', e⟩).1
  refine ⟨L, fun z => Φ (f z), hL, Φc.comp fc fcl, Φd.comp fd fun z hz => (fE hz).1, ?_, ?_, ?_,
    H.d1, H.d2, H.d12⟩
  · have hΦE : BijOn Φ E (g '' op2) := by
      refine ⟨fun w hw => hw.2, Φi.mono fun w hw => bc hw.1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨Ψ (g z), by rw [hEe]; exact ⟨z, hz, rfl⟩, (ΦΨ z (op2_sub hz)).2⟩
    exact hΦE.comp fb
  · intro z hz
    have h1 : f z ∈ K := fi (by simpa using hz)
    have hzc : z ∈ cann (Real.exp (-L)) := ⟨hz.ge, by rw [hz]; exact hr1.le⟩
    have h2 : f z ∈ closure E := by
      have := ((fc z hzc).mono (fun w hw => ⟨hw.1.le, hw.2.le⟩ :
        ann (Real.exp (-L)) ⊆ cann (Real.exp (-L)))).mem_closure_image (subset_closure_ann hr1 hr0 hzc)
      exact closure_mono fE.image_subset this
    have h3 : f z ∈ K1 := by
      rw [← hfr, frontier_eq_closure_inter_closure]
      exact ⟨subset_closure h1, closure_mono EK h2⟩
    obtain ⟨y, hy, e⟩ := h3
    show Φ (f z) ∈ _
    rw [← e, (ΦΨ y (s1_sub hy)).2]; exact mem_image_of_mem g hy
  · intro z hz
    rw [← Φs]
    exact mem_image_of_mem Φ (fs.mapsTo (by simpa using hz))

end CriticalFK.P30
