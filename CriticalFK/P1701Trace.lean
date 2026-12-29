import CriticalFK.P39Jordan
import CriticalFK.P485Tree
import CriticalFK.P1637Weld
import InteractingSLE.WangWu.ChamberJordan

/-! P1701: the boundary of a closed cell whose rim is a simple loop is read from the closed cell; central loop and sides of a weld. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1701
open S48

/-- The open cell is open. -/
theorem chart_open {f : ℂ → ℂ} (h : P485.Chart f) : IsOpen (f '' ball 0 1) := by
  rcases (h.diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h1
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have := h.inj h0 h2 ((hw 0 h0).trans (hw _ h2).symm)
    norm_num at this
  · exact h1 _ subset_rfl isOpen_ball

/-- The rim of the cell is in the closure of the outside, if it is a Jordan curve. -/
theorem rim_outside {f : ℂ → ℂ} (h : P485.Chart f) (hJ : LQGMetric.JordanMap.IsJordanCurve (f '' sphere 0 1)) :
    f '' sphere 0 1 ⊆ closure (f '' closedBall 0 1)ᶜ := by
  obtain ⟨-, -, -, -, o2, c2, b2, -, f2⟩ := InteractingSLE.WangWu.JordanSides hJ
  set J := f '' sphere 0 1
  have hO : IsOpen (f '' ball 0 1) := chart_open h
  have hC : IsClosed (f '' closedBall 0 1) := ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed
  have hu : f '' closedBall 0 1 = f '' ball 0 1 ∪ J := by rw [← image_union, ball_union_sphere]
  have hsub : InteractingSLE.WangWu.jordanOut J ⊆ (f '' closedBall 0 1)ᶜ := by
    rcases c2.subset_or_subset hO hC.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (image_mono ball_subset_closedBall hx)) (fun x hx => by
          by_cases hx' : x ∈ f '' closedBall 0 1
          · rw [hu] at hx'
            exact hx'.elim Or.inl fun hj => absurd hj hx.1
          · exact Or.inr hx') with h1 | h1
    · exact absurd (isBounded_ball.subset (h1.trans h.ball.image_subset)) b2
    · exact h1
  calc J = frontier (InteractingSLE.WangWu.jordanOut J) := f2.symm
    _ ⊆ closure (InteractingSLE.WangWu.jordanOut J) := frontier_subset_closure
    _ ⊆ _ := closure_mono hsub

section weld
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}
  {e : Bool → S08.SphereClosureMap}

theorem ext_injOn {e : S08.SphereClosureMap} (h : Function.Injective e) : InjOn (S08.closureExtension e) (closedBall 0 1) := by
  intro u hu v hv huv
  rw [P1637.ext_apply _ hu, P1637.ext_apply _ hv] at huv
  exact congrArg Subtype.val (h huv)

theorem ext_continuousOn (e : S08.SphereClosureMap) : ContinuousOn (S08.closureExtension e) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact e.continuous.congr fun w => (P1637.ext_apply e w.2).symm

theorem ext_range (e : S08.SphereClosureMap) : S08.closureExtension e '' closedBall 0 1 = range e := by
  ext x; constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, (P1637.ext_apply e hw).symm⟩
  · rintro ⟨w, rfl⟩; exact ⟨w.1, w.2, P1637.ext_apply e w.2⟩

theorem weld_injective (h : Welded Φ q e) (s : Bool) : Function.Injective (e s) := by cases s; exacts [h.1, h.2.1]

/-- Both rims are the common part. -/
theorem weld_rim (h0 : Φ.start = none) (hd : ∀ s, RegularDisk (P1637.rootDisk Φ q s)) (h : Welded Φ q e) (s : Bool) :
    S08.closureExtension (e s) '' sphere 0 1 = range (e false) ∩ range (e true) := by
  obtain ⟨-, -, -, a4, a5⟩ := h
  have r0 := P1637.rooted_regular h0 (hd false)
  have r1 := P1637.rooted_regular h0 (hd true)
  rw [a4]
  cases s
  · rfl
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := P1637.label_onto r1 hw
      refine ⟨_, mem_sphere_zero_iff_norm.2 (P660.label_norm r0 (-t)), ?_⟩
      rw [a5, neg_neg]
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := P1637.label_onto r0 hw
      exact ⟨_, mem_sphere_zero_iff_norm.2 (P660.label_norm r1 (-t)), (a5 t).symm⟩

theorem weld_ball (h0 : Φ.start = none) (hd : ∀ s, RegularDisk (P1637.rootDisk Φ q s)) (h : Welded Φ q e) (s : Bool) :
    S08.closureExtension (e s) '' ball 0 1 = (range (e !s))ᶜ := by
  have hr := weld_rim h0 hd h s
  have hi := ext_injOn (weld_injective h s)
  have h1 : S08.closureExtension (e s) '' ball 0 1 = range (e s) \ (range (e false) ∩ range (e true)) := by
    rw [← hr, ← ext_range, ← hi.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  rw [h1]
  have hu := h.2.2.1
  ext x
  have hx : x ∈ range (e false) ∨ x ∈ range (e true) := by
    have : x ∈ range (e false) ∪ range (e true) := hu ▸ mem_univ x
    exact this
  cases s <;> simp only [Bool.not_false, Bool.not_true, Set.mem_sdiff, mem_inter_iff, mem_compl_iff] <;> tauto

/-- **The rim of a cell inside of one disk is the frontier of the closed cell on the sphere.** -/
theorem rim_frontier (h0 : Φ.start = none) (hd : ∀ s, RegularDisk (P1637.rootDisk Φ q s)) (h : Welded Φ q e) (s : Bool)
    {f : ℂ → ℂ} (hf : P485.Chart f) (hJ : LQGMetric.JordanMap.IsJordanCurve (f '' sphere 0 1)) (hb : f '' sphere 0 1 ⊆ ball 0 1) :
    S08.closureExtension (e s) '' (f '' sphere 0 1) = frontier (S08.closureExtension (e s) '' (f '' closedBall 0 1)) := by
  set E := S08.closureExtension (e s)
  have hi : InjOn E (closedBall 0 1) := ext_injOn (weld_injective h s)
  have hc : ContinuousOn E (closedBall 0 1) := ext_continuousOn (e s)
  have hCb : f '' closedBall 0 1 ⊆ ball 0 1 := by
    rw [← ball_union_sphere, image_union]; exact union_subset hf.ball.image_subset hb
  have hW : IsOpen (E '' ball 0 1) := by
    rw [weld_ball h0 hd h s]
    exact (isCompact_range (e !s).continuous).isClosed.isOpen_compl
  -- images of open parts of the ball are open
  have hop : ∀ V ⊆ ball (0 : ℂ) 1, IsOpen V → IsOpen (E '' V) := fun V hV hVo => by
    have h1 : IsClosed (E '' (closedBall 0 1 \ V)) :=
      (((isCompact_closedBall (0 : ℂ) 1).diff hVo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    have h2 : E '' V = E '' ball 0 1 \ E '' (closedBall 0 1 \ V) := by
      ext x; constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨v, hV hv, rfl⟩, ?_⟩
        rintro ⟨u, hu, hu'⟩
        exact hu.2 (hi hu.1 (ball_subset_closedBall (hV hv)) hu' ▸ hv)
      · rintro ⟨⟨v, hv, rfl⟩, hn⟩
        by_contra hx
        exact hn ⟨v, ⟨ball_subset_closedBall hv, fun hvV => hx ⟨v, hvV, rfl⟩⟩, rfl⟩
    rw [h2]; exact hW.sdiff h1
  have hO : IsOpen (f '' ball 0 1) := chart_open hf
  have hcl : IsClosed (E '' (f '' closedBall 0 1)) :=
    (((isCompact_closedBall _ _).image_of_continuousOn hf.cont).image_of_continuousOn
      (hc.mono (hCb.trans ball_subset_closedBall))).isClosed
  have hu : f '' closedBall 0 1 = f '' ball 0 1 ∪ f '' sphere 0 1 := by rw [← image_union, ball_union_sphere]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hxC : x ∈ f '' closedBall 0 1 := hu ▸ Or.inr hx
    refine ⟨subset_closure ⟨x, hxC, rfl⟩, fun hint => ?_⟩
    -- a neighbourhood of `x` goes into the interior; it meets the outside
    have h1 : E ⁻¹' interior (E '' (f '' closedBall 0 1)) ∈ 𝓝 x :=
      (hc.continuousAt (closedBall_mem_nhds_of_mem (hb hx))).preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff_nhds.1 (rim_outside hf hJ hx) _ (inter_mem h1 (isOpen_ball.mem_nhds (hb hx)))
    obtain ⟨u, hu', hu''⟩ := interior_subset hy1
    exact hy3 (hi (ball_subset_closedBall (hCb hu')) (ball_subset_closedBall hy2) hu'' ▸ hu')
  · intro x hx
    rw [hcl.frontier_eq, hu, image_union] at hx
    rcases hx.1 with h1 | h1
    · refine absurd ?_ hx.2
      exact interior_maximal subset_union_left (hop _ hf.ball.image_subset hO) h1
    · exact h1

end weld

end CriticalFK.P1701
#print axioms CriticalFK.P1701.rim_frontier
