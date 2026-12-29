import CriticalFK.P615Chart
import CriticalFK.P615Plane
import CriticalFK.P30Box
import IGBlueprint.Lib.N28_2P5Side

/-! P615, charts 2: the ring chart of the outside, in the disk, of a simple loop around 0. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49 LQGMetric.JordanMap InteractingSLE.WangWu
open ST3 (Loop loopInterior)

theorem flat_outer {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    flat (outer L) = jordanOut (P39.planeTrace L) := by
  have hJ := P39.planeTrace_jordan hs hp
  have hi := flat_interior hs hp
  have hc := compl_eq_jordanIn_union_jordanOut (Γ := P39.planeTrace L)
  ext z
  have h1 : z ∈ flat (loopInterior L) ↔ ¬ (z ∈ P39.planeTrace L ∨ z ∈ flat (outer L)) := Iff.rfl
  have h2 : z ∈ flat (outer L) → z ∉ P39.planeTrace L := fun h => connectedComponentIn_subset _ _ h
  have h3 : z ∉ P39.planeTrace L ↔ z ∈ jordanIn (P39.planeTrace L) ∨ z ∈ jordanOut (P39.planeTrace L) := by
    rw [← mem_union, ← hc]; rfl
  have h4 : z ∈ jordanOut (P39.planeTrace L) → z ∉ jordanIn (P39.planeTrace L) := fun h h' => h.2 h'.2
  rw [hi] at h1
  have h5 : z ∈ jordanOut (P39.planeTrace L) → z ∉ P39.planeTrace L := fun h => h.1
  tauto

/-- The closed ring `r ≤ |u| ≤ 1`. -/
def cring (r : ℝ) : Set ℂ := {u | r ≤ ‖u‖ ∧ ‖u‖ ≤ 1}

/-- A ring chart of the outside in the disk, with its inner circle. -/
structure FullChart (r : ℝ) (U L : Set ℂ) (p : ℂ) (a : ℂ → ℂ) : Prop extends RingChart r U L p a where
  pos : 0 < r
  full : ContinuousOn a (cring r)
  low : BijOn a (sphere 0 r) (sphere 0 1)

/-- The ring between a Jordan curve around 0 and the unit circle. -/
theorem ring_between {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) (h0 : (0 : ℂ) ∈ jordanIn Γ) (hsub : Γ ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ring r) ∧ ContinuousOn f (cring r) ∧
      InjOn f (ring r ∪ S04.boundaryCircle) ∧ f '' ring r = (ball 0 1 \ {0}) ∩ jordanOut Γ ∧
      f '' S04.boundaryCircle = Γ ∧ MapsTo f (sphere 0 r) (sphere 0 1) := by
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hΓ h0
  obtain ⟨g, gc, gi, gd, g0, gb, gs⟩ := IGBlueprint.Lib.N28_2P5.exterior_disc hΓ h0.1 h0.2
  have hside : Γᶜ \ connectedComponentIn Γᶜ 0 = jordanOut Γ := by
    rw [hcc, compl_eq_jordanIn_union_jordanOut]
    ext x; constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · exact fun h => ⟨Or.inr h, fun h' => h.2 h'.2⟩
  rw [hside] at gb
  have hinv : ∀ w : ℂ, InteractingSLE.Foundations.Schoenflies.invAt 0 w = w⁻¹ := fun w => zero_add _
  have gb1 : ∀ w, w ∈ ball (0 : ℂ) 1 → w ≠ 0 → (g w)⁻¹ ∈ jordanOut Γ := fun w hw hw0 => by
    have : g w ∈ g '' (ball 0 1 \ {0}) := mem_image_of_mem g ⟨hw, hw0⟩
    rw [gb, mem_preimage, hinv] at this; exact this
  have gb2 : ∀ x ∈ jordanOut Γ, ∃ w ∈ ball (0 : ℂ) 1, w ≠ 0 ∧ g w = x⁻¹ := fun x hx => by
    have : x⁻¹ ∈ g '' (ball 0 1 \ {0}) := by rw [gb, mem_preimage, hinv, inv_inv]; exact hx
    obtain ⟨w, hw, e⟩ := this; exact ⟨w, hw.1, hw.2, e⟩
  have gs1 : ∀ w, ‖w‖ = 1 → (g w)⁻¹ ∈ Γ := fun w hw => by
    have : g w ∈ g '' sphere 0 1 := mem_image_of_mem g (by simpa using hw)
    rw [gs, mem_preimage, hinv] at this; exact this
  have gs2 : ∀ x ∈ Γ, ∃ w, ‖w‖ = 1 ∧ g w = x⁻¹ := fun x hx => by
    have : x⁻¹ ∈ g '' sphere 0 1 := by rw [gs, mem_preimage, hinv, inv_inv]; exact hx
    obtain ⟨w, hw, e⟩ := this; exact ⟨w, by simpa using hw, e⟩
  -- everything outside the unit disk is outside the curve
  have hbig : ∀ x : ℂ, 1 ≤ ‖x‖ → x ∈ jordanOut Γ := by
    have hp : IsPreconnected (ball (0 : ℂ) 1)ᶜ := IGBlueprint.Lib.N8_2Jordan.isPreconnected_compl isOpen_ball (by
      rw [frontier_ball _ one_ne_zero]
      exact (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one).isPreconnected)
    have hd : Disjoint (ball (0 : ℂ) 1)ᶜ Γ := disjoint_left.2 fun x hx h => hx (hsub h)
    rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hΓ hp hd with h | h
    · exfalso
      have hb := (JordanSides hΓ).2.2.1.subset h
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      have h1 := hC ((max C 1 + 1 : ℝ) : ℂ) (by
        rw [mem_compl_iff, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [le_max_right C 1])
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith [le_max_left C 1]
    · intro x hx; exact h (by simpa using hx)
  have bc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have m0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have g_ne : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → g w ≠ 0 := fun w hw hw0 e => hw0 (gi hw m0 (e.trans g0.symm))
  -- the inverse on the closed unit disk
  have hall : closedBall (0 : ℂ) 1 ⊆ g '' ball 0 1 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, by simp, g0⟩
    · obtain ⟨w, hw, -, e⟩ := gb2 z⁻¹ (hbig _ (by
        rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 hz0)).2 (by simpa using hz)))
      exact ⟨w, hw, by rw [e, inv_inv]⟩
  set Ψ := Function.invFunOn g (closedBall 0 1) with hΨ
  have Ψc : ContinuousOn Ψ (closedBall 0 1) :=
    (P30.continuousOn_inv_compact (isCompact_closedBall _ _) gc gi).mono (hall.trans (image_mono bc))
  have gΨ : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ z ∈ ball (0 : ℂ) 1 ∧ g (Ψ z) = z := fun z hz => by
    obtain ⟨w, hw, e⟩ := hall hz
    have : Ψ z = w := by rw [← e]; exact gi.leftInvOn_invFunOn (bc hw)
    exact ⟨this ▸ hw, by rw [this, e]⟩
  have Ψi : InjOn Ψ (closedBall 0 1) := fun a ha b hb e => by rw [← (gΨ a ha).2, e, (gΨ b hb).2]
  set K : Set ℂ := Ψ '' closedBall 0 1 with hK
  have Kc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn Ψc
  have Ks : K ⊆ ball 0 1 := by rintro _ ⟨z, hz, rfl⟩; exact (gΨ z hz).1
  have memK : ∀ w ∈ closedBall (0 : ℂ) 1, w ∈ K ↔ ‖g w‖ ≤ 1 := fun w hw => by
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [(gΨ z hz).2]; simpa using hz
    · intro h; exact ⟨g w, by simpa using h, gi.leftInvOn_invFunOn hw⟩
  obtain ⟨hKp, hKf⟩ := cell_compl Ψc Ψi
  have hD : IsPreconnected (ball 0 1 \ K) := isPreconnected_ball_diff Kc Ks hKp
  have hDn : (ball 0 1 \ K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have h2 : IsOpen K := (h.antisymm Ks) ▸ isOpen_ball
    rcases isClopen_iff.1 ⟨Kc.isClosed, h2⟩ with h3 | h3
    · exact absurd (h3 ▸ mem_image_of_mem Ψ m0 : Ψ 0 ∈ (∅ : Set ℂ)) (notMem_empty _)
    · have := Ks (h3 ▸ mem_univ (2 : ℂ)); norm_num at this
  have m1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨M, hM, f, fd, fb, fc, fs, -, fi⟩ := IGBlueprint.Lib.N78_RingMap.ring_uniformization K Kc
    ⟨⟨_, mem_image_of_mem Ψ m0⟩, (convex_closedBall _ _).isPreconnected.image _ Ψc⟩ Ks
    ⟨_, mem_image_of_mem Ψ m0, _, mem_image_of_mem Ψ m1, fun e => zero_ne_one (Ψi m0 m1 e)⟩ ⟨hDn, hD⟩
    (by rw [hKf]; exact P30.locConn_image (Ψc.mono sphere_subset_closedBall))
  set r := Real.exp (-M) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have fcl : MapsTo f (cring r) (closedBall 0 1) := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with e | e
    · exact sphere_subset_closedBall (fs.mapsTo (by simpa using e))
    rcases eq_or_lt_of_le hz.1 with e' | e'
    · exact bc (Ks (fi (by simpa using e'.symm)))
    · exact bc (fb.mapsTo ⟨e', e⟩).1
  have zK : (0 : ℂ) ∈ K := (memK 0 m0).2 (by rw [g0]; simp)
  -- the chart does not meet 0 off the inner circle
  have fne : ∀ z ∈ ring r ∪ S04.boundaryCircle, f z ≠ 0 := by
    rintro z (hz | hz) e
    · exact (fb.mapsTo hz).2 (e ▸ zK)
    · have : f z ∈ sphere (0 : ℂ) 1 := fs.mapsTo (by rw [← circle_eq]; exact hz)
      rw [e] at this; simp at this
  have hsub1 : ring r ∪ S04.boundaryCircle ⊆ cring r := by
    rw [ring_union_circle r1]; exact fun z hz => ⟨hz.1.le, hz.2⟩
  have fK : ∀ z ∈ cring r, ‖z‖ = r → ‖g (f z)‖ = 1 := by
    intro z hz e
    have h1 : f z ∈ K := fi (by simpa using e)
    have h2 : f z ∈ closure (ball 0 1 \ K) := by
      have hz' : z ∈ closure (ring r) := IGBlueprint.Lib.GrownRing.subset_closure_ann r0 r1 hz
      have := ((fc z hz).mono (fun w hw => ⟨hw.1.le, hw.2.le⟩ : ring r ⊆ cring r)).mem_closure_image hz'
      exact closure_mono fb.mapsTo.image_subset this
    have h3 : f z ∈ frontier K := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure h1, closure_mono (fun w hw => hw.2) h2⟩
    rw [hKf] at h3
    obtain ⟨y, hy, e'⟩ := h3
    rw [← e', (gΨ y (sphere_subset_closedBall hy)).2]; simpa using hy
  have ne : ∀ z ∈ cring r, g (f z) ≠ 0 := by
    intro z hz e
    rcases eq_or_lt_of_le hz.1 with e' | e'
    · have := fK z hz e'.symm; rw [e] at this; simp at this
    · exact g_ne _ (fcl hz) (fne z (by rw [ring_union_circle r1]; exact ⟨e', hz.2⟩)) e
  have finj : InjOn f (ring r ∪ S04.boundaryCircle) := by
    have hn : ∀ z ∈ ring r, ∀ w ∈ S04.boundaryCircle, f z ≠ f w := fun z hz w hw e => by
      have h1 := (fb.mapsTo hz).1
      have h2 : f w ∈ sphere (0 : ℂ) 1 := fs.mapsTo (by rw [← circle_eq]; exact hw)
      rw [e] at h1; simp at h1 h2; linarith
    rintro z (hz | hz) w (hw | hw) e
    · exact fb.injOn hz hw e
    · exact absurd e (hn z hz w hw)
    · exact absurd e.symm (hn w hw z hz)
    · exact fs.injOn (by rw [← circle_eq]; exact hz) (by rw [← circle_eq]; exact hw) e
  refine ⟨r, r0, r1, fun z => (g (f z))⁻¹, ?_, (gc.comp fc fcl).inv₀ ne, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.inv (gd.comp fd fun z hz => (fb.mapsTo hz).1) fun z hz => ne z (hsub1 (Or.inl hz))
  · intro z hz w hw e
    exact finj hz hw (gi (fcl (hsub1 hz)) (fcl (hsub1 hw)) (inv_injective e))
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 := fb.mapsTo hz
      have h2 : 1 < ‖g (f z)‖ := by
        by_contra h; exact h1.2 ((memK _ (bc h1.1)).2 (not_lt.1 h))
      refine ⟨⟨?_, inv_ne_zero (ne z (hsub1 (Or.inl hz)))⟩, gb1 _ h1.1 (fne z (Or.inl hz))⟩
      show (g (f z))⁻¹ ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h2
    · rintro ⟨⟨hx1, hx0⟩, hx⟩
      obtain ⟨w, hw, hw0, e⟩ := gb2 x hx
      have h1 : w ∈ ball 0 1 \ K := ⟨hw, fun h => by
        have h2 := (memK w (bc hw)).1 h
        rw [e, norm_inv] at h2
        have h3 : 0 < ‖x‖ := norm_pos_iff.2 hx0
        have h4 : ‖x‖ < 1 := by simpa using hx1
        exact absurd h2 (not_le.2 ((one_lt_inv₀ h3).2 h4))⟩
      obtain ⟨z, hz, rfl⟩ := fb.surjOn h1
      exact ⟨z, hz, by show (g (f z))⁻¹ = x; rw [e, inv_inv]⟩
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have : f z ∈ sphere (0 : ℂ) 1 := fs.mapsTo (by rw [← circle_eq]; exact hz)
      exact gs1 _ (by simpa using this)
    · intro hx
      obtain ⟨w, hw, e⟩ := gs2 x hx
      obtain ⟨z, hz, rfl⟩ := fs.surjOn (by simpa using hw : w ∈ sphere (0 : ℂ) 1)
      exact ⟨z, by rw [circle_eq]; exact hz, by show (g (f z))⁻¹ = x; rw [e, inv_inv]⟩
  · intro z hz
    have hz' : ‖z‖ = r := by simpa using hz
    have := fK z ⟨hz'.ge, by rw [hz']; exact r1.le⟩ hz'
    show (g (f z))⁻¹ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_inv, this, inv_one]

end CriticalFK.P615
