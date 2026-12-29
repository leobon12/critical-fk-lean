import CriticalFK.P1889Side
import CriticalFK.P1869Defs
import CriticalFK.P1830Near
import CriticalFK.P1828

/-! P1889, part 6: the bit c, which tells the blue sides of the finite loops, tells the blue side of the central loop of the limit
(`bit_limit`): the first mark is not on the loop, so it stays on its side. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 P704 P705 K13 P1830 P1869 S09

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- The first mark of a finite map in its uniformization. -/
def markAt (b : Bare) : ST1.Sphere := ST4.uniformization (ST1.representative b.2.1).1 b.2.2 (b.2.2.val 0)

/-- One sample. -/
theorem bit_of {ω : Ω} (h : x.SpatialComparison ω) (hG : GoodMarked (x.sphere ω)) (h0 : (x.sphere ω).2.2 = false) {r : ℕ → ℕ}
    (hr : StrictMono r) (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε)
    {c : Label × ST3.Loop → Bool} (hc : BlueTo (fun j => bare x (r j) ω) (P704.label .marks x ω) c) :
    bit (x.sphere ω) = c (P704.label .marks x ω,centralLimit x ω) := by
  obtain ⟨-, -, -, -, c6, ⟨η, c4, c5⟩, hM, -⟩ := h
  have ht := hr.tendsto_atTop
  set S := x.sphere ω with hS
  have hL := goodLoop_of hG
  have e0 : centralLimit x ω = loopOf S := rfl
  -- the uniformizations converge to the chart
  have hu : TendstoUniformly (fun j w => ST4.uniformization (ST1.representative (x.primary.finite (r j) ω).2.1.1.1).1
      (x.primary.finite (r j) ω).2.1.1.2 ((x.primary.placement ω (r j)).symm w)) (S16.prescribedNormalization S.1.2) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hn (ε / 2) (half_pos hε)] with j hj w
    have h1 := hj (primaryCoordinate x.primary ω (r j) w)
    have h2 : surfaceMap .marks x ω (r j) (primaryCoordinate x.primary ω (r j) w) = S16.prescribedNormalization S.1.2 w := by
      simp [surfaceMap, stageMap, gaugeMap, hS]
    rw [h2, coordinate_eq] at h1
    exact h1.trans_lt (half_lt_self hε)
  -- the central loops converge
  have hl : Tendsto (fun j => ringAt (bare x (r j) ω) (centralAt x (r j) ω)) atTop (𝓝 (loopOf S)) :=
    P539.central_limit (z := fun j => x.primary.finite (r j) ω) (S := S)
      ⟨fun j => x.primary.placement ω (r j), fun j => η (r j), fun j => c4 (r j), c5.comp ht, hu⟩
  -- the first marks converge
  have hm : Tendsto (fun j => markAt (bare x (r j) ω)) atTop (𝓝 (frame S.1 (S.1.2 0))) := by
    have h1 := hu.tendsto_comp (frame S.1).continuous.continuousAt ((c6 0).comp ht)
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]; rfl
  -- the central loop is a loop of the label
  obtain ⟨i, hi⟩ : ∃ i : ST3.Occurrence (P704.label .marks x ω).1.1.2, ST3.occurrenceLoop i = loopOf S := by
    obtain ⟨-, ⟨i, hi⟩, -⟩ := hG
    obtain ⟨u, hu⟩ := P1827.gauge_loops .marks S.1
    exact ⟨u i, (hu i).trans (by rw [hi]; rfl)⟩
  have h1 := hc i id strictMono_id (fun j => centralAt x (r j) ω) (by rw [hi]; exact hl)
  rw [hi] at h1
  have h2 := ht.eventually (P705.blue_bit (z := fun j => x.primary.finite j ω) hM hG h0)
  obtain ⟨b, hb⟩ := P539.side_exists hL.simple' hL.plane' hL.off'
  have h3 := P705.mark_side hL.simple' hL.plane' (fun j => P266.ring_injective _ _ _ _) hl hm hb
  have h4 := hl.eventually (P191.trace_open_plane.mem_nhds hL.plane')
  obtain ⟨j, a1, a2, a3, a4⟩ := (h1.and (h2.and (h3.and h4))).exists
  rw [e0]
  refine (agrees_iff hL _).1 ?_
  have b1 : markAt (bare x (r j) ω) ∈ blueAt (bare x (r j) ω) (centralAt x (r j) ω) ↔ FirstBlue (x.primary.finite (r j) ω) := by
    unfold markAt blueAt
    have hinj : Function.Injective (ST4.uniformization (ST1.representative (bare x (r j) ω).2.1).1 (bare x (r j) ω).2.2) := by
      intro p p' hp
      exact (P539.unif (x.primary.finite (r j) ω)).injective ((P539.unif_eq _ p).trans (hp.trans (P539.unif_eq _ p').symm))
    rw [hinj.mem_set_image]; rfl
  have a1 : blueAt (bare x (r j) ω) (centralAt x (r j) ω) = S08.sideDomain (ringAt (bare x (r j) ω) (centralAt x (r j) ω))
      (c (P704.label .marks x ω,loopOf S)) := a1
  have b2 := P539.side_unique (c := c (P704.label .marks x ω,loopOf S)) (η := ringAt (bare x (r j) ω) (centralAt x (r j) ω))
    ⟨_, rfl, P266.ring_injective _ _ _ _⟩ a4 a3
  unfold Agrees
  rw [P539.side_unique hL.simple' hL.plane' hb, ← b2, ← a1, b1]
  exact a2

/-- **The bit c names the blue side of the central loop.** -/
theorem bit_limit (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) {c : Label × ST3.Loop → Bool}
    (hc : Along x fun r ω => BlueTo (fun j => bare x (r j) ω) (P704.label .marks x ω) c) :
    ∀ᵐ ω ∂x.primary.law, bit (x.sphere ω) = c (P704.label .marks x ω,centralLimit x ω) := by
  obtain ⟨s, hs, h⟩ := fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) strictMono_id
  obtain ⟨t, ht, h'⟩ := hc s hs
  filter_upwards [h, h', comparison_ae hx, P1828.surface_ae hx (P705.good_marked hC h9), P1828.surface_bit hx] with ω a b d e f
  refine bit_of d e f (hs.comp ht) (fun ε hε => ?_) b
  filter_upwards [ht.tendsto_atTop.eventually (a ε hε)] with j hj z
  by_contra hz
  exact hj ⟨z, not_le.1 hz⟩

end CriticalFK.P1889
