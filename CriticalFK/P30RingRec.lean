import CriticalFK.P30RingTop2
import CriticalFK.P30RingEL3
import CriticalFK.P30QuadEL
import CriticalFK.S15StatementsEL
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-! P30: every Jordan ring of the plane is conformally a round annulus; the reciprocity of the two
moduli of a quadrilateral and of a ring. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15 LQGMetric.JordanMap InteractingSLE.WangWu

variable {g : ℂ → ℂ}

/-- The inversion at `c`. -/
def inv1 (c z : ℂ) : ℂ := (z - c)⁻¹
def inv2 (c w : ℂ) : ℂ := w⁻¹ + c

theorem inv2_inv1 (c z : ℂ) : inv2 c (inv1 c z) = z := by simp [inv1, inv2]

theorem image_inv (c : ℂ) (S : Set ℂ) : inv2 c '' ((fun z => inv1 c (g z)) '' S) = g '' S := by
  rw [image_image]; simp only [inv2_inv1]

theorem inv1_ne {c z : ℂ} (h : z ≠ c) : inv1 c z ≠ 0 := inv_ne_zero (sub_ne_zero.2 h)

/-- After an inversion at a point inside the outer boundary curve, a ring outside that curve lies
inside its image. -/
theorem TopRing.invert (H : TopRing g) {c : ℂ} (hc : c ∈ jordanIn (g '' sphere 0 2))
    (hout : g '' op2 ∪ g '' sphere 0 1 ⊆ jordanOut (g '' sphere 0 2)) :
    (∀ z ∈ cl2, g z ≠ c) ∧ TopRing (fun z => inv1 c (g z)) := by
  have hne : ∀ z ∈ cl2, g z ≠ c := by
    rintro z hz rfl
    rcases eq_or_lt_of_le hz.2 with e | e
    · exact hc.1 (mem_image_of_mem g (by simpa using e))
    · refine disjoint_left.1 (disjoint_jordanIn_jordanOut _) hc (hout ?_)
      rcases eq_or_lt_of_le hz.1 with e' | e'
      · exact Or.inr (mem_image_of_mem g (by simpa using e'.symm))
      · exact Or.inl (mem_image_of_mem g ⟨e', e⟩)
  refine ⟨hne, (H.cont.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hne z hz),
    fun a ha b hb e => H.inj ha hb ?_⟩
  have := congrArg (inv2 c) e
  simpa only [inv2_inv1] using this

theorem TopRing.uniform_out (H : TopRing g)
    (hout : g '' op2 ∪ g '' sphere 0 1 ⊆ jordanOut (g '' sphere 0 2)) :
    ∃ L h, RingPar L h (g '' op2) (g '' sphere 0 1) (g '' sphere 0 2) := by
  obtain ⟨c, hc⟩ := (JordanSides H.jordan2).2.2.2.1
  obtain ⟨hne, H'⟩ := H.invert hc hout
  have hin : (fun z => inv1 c (g z)) '' op2 ∪ (fun z => inv1 c (g z)) '' sphere 0 1 ⊆
      jordanIn ((fun z => inv1 c (g z)) '' sphere 0 2) := by
    refine H'.side.resolve_right fun h => ?_
    set Γ := (fun z => inv1 c (g z)) '' sphere 0 2 with hΓ
    have hO := isOpen_jordanOut H'.jordan2
    have hOp := isPreconnected_jordanOut H'.jordan2
    have hOu : ¬ Bornology.IsBounded (jordanOut Γ) := (JordanSides H'.jordan2).2.2.2.2.2.2.1
    have hS : IsPreconnected (jordanOut Γ \ {0}) := by
      by_cases h0 : (0 : ℂ) ∈ jordanOut Γ
      · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO 0 h0
        exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hOp hr hb
      · rwa [diff_singleton_eq_self h0]
    have cont2 : ContinuousOn (inv2 c) (jordanOut Γ \ {0}) := fun w hw =>
      ((continuousAt_inv₀ hw.2).add continuousAt_const).continuousWithinAt
    have hS' := hS.image _ cont2
    have hd : Disjoint (inv2 c '' (jordanOut Γ \ {0})) (g '' sphere 0 2) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, e⟩
      refine hw.1.1 ⟨z, hz, ?_⟩
      show inv1 c (g z) = w
      rw [e]; simp [inv1, inv2]
    -- it meets the inside
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_jordanIn H.jordan2) c hc
    have h1 : ∃ w ∈ jordanOut Γ, ε⁻¹ < ‖w‖ := by
      by_contra hn; push Not at hn
      exact hOu (isBounded_iff_forall_norm_le.2 ⟨_, hn⟩)
    obtain ⟨w, hw, hw'⟩ := h1
    have hwp : 0 < ‖w‖ := (inv_pos.2 hε).trans hw'
    have h2 : inv2 c '' (jordanOut Γ \ {0}) ⊆ jordanIn (g '' sphere 0 2) := by
      refine IsPreconnected.subset_jordanIn H.jordan2 hS' hd ⟨inv2 c w,
        mem_image_of_mem _ ⟨hw, norm_pos_iff.1 hwp⟩, hb ?_⟩
      rw [mem_ball, dist_eq_norm, inv2, add_sub_cancel_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hε hw'
    -- but the ring is outside
    have m : (3 / 2 : ℂ) ∈ op2 := by constructor <;> norm_num
    have h3 : g (3 / 2) ∈ jordanIn (g '' sphere 0 2) := h2 ⟨inv1 c (g (3 / 2)),
      ⟨h (Or.inl (mem_image_of_mem _ m)), inv1_ne (hne _ (op2_sub m))⟩, inv2_inv1 c _⟩
    exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) h3 (hout (Or.inl (mem_image_of_mem g m)))
  obtain ⟨L, h, P⟩ := H'.uniform_in hin
  have hval : ∀ {S : Set ℂ} {w : ℂ}, w ∈ (fun z => inv1 c (g z)) '' S → inv2 c w ∈ g '' S := by
    rintro S _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (inv2_inv1 c _).symm⟩
  have hn0 : ∀ {S : Set ℂ} {w : ℂ}, S ⊆ cl2 → w ∈ (fun z => inv1 c (g z)) '' S → w ≠ 0 := by
    rintro S _ hS ⟨z, hz, rfl⟩; exact inv1_ne (hne z (hS hz))
  have hz0 : ∀ z ∈ cann (Real.exp (-L)), h z ≠ 0 := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with e | e
    · exact hn0 s2_sub (P.outer z e)
    rcases eq_or_lt_of_le hz.1 with e' | e'
    · exact hn0 s1_sub (P.inner z e'.symm)
    · exact hn0 op2_sub (P.bij.mapsTo ⟨e', e⟩)
  refine ⟨L, fun z => inv2 c (h z), P.pos, (P.cont.inv₀ hz0).add continuousOn_const,
    (P.diff.inv fun z hz => hz0 z ⟨hz.1.le, hz.2.le⟩).add_const c, ⟨fun z hz => hval (P.bij.mapsTo hz),
      fun a ha b hb e => P.bij.injOn ha hb ?_, ?_⟩, fun z hz => hval (P.inner z hz),
      fun z hz => hval (P.outer z hz), H.d1, H.d2, H.d12⟩
  · have := congrArg (inv1 c) e
    simpa [inv1, inv2] using this
  · rw [← image_inv c op2, ← P.bij.image_eq, image_image]
    exact surjOn_image _ _

/-- **A Jordan ring of the plane is conformally a round annulus**, with continuous boundary
values. -/
theorem TopRing.uniform (H : TopRing g) :
    ∃ L h, RingPar L h (g '' op2) (g '' sphere 0 1) (g '' sphere 0 2) :=
  H.side.elim H.uniform_in H.uniform_out

/-- The map of a ring as a map of the plane. -/
theorem exists_topRing {a : JordanRing ℂ} (ha : a.Jordan) :
    ∃ g : ℂ → ℂ, TopRing g ∧ a.domain = g '' op2 ∧ a.boundary false = g '' sphere 0 1 ∧
      a.boundary true = g '' sphere 0 2 := by
  classical
  let g : ℂ → ℂ := fun z => if h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 then a.map ⟨z, h⟩ else 0
  have hg : ∀ z : ClosedRing, g z.val = a.map z := fun z => dif_pos z.2
  have him : ∀ (S : Set ℂ), S ⊆ cl2 → a.map '' {z | z.val ∈ S} = g '' S := by
    intro S hS
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z.val, hz, hg z⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hS hz⟩, hz, (hg ⟨z, hS hz⟩).symm⟩
  refine ⟨g, ⟨?_, fun z hz w hw e => ?_⟩, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : Continuous fun z : ClosedRing => g z.val := by
      simp only [hg]; exact a.map.continuous
    exact this
  · have : a.map ⟨z, hz⟩ = a.map ⟨w, hw⟩ := by rw [← hg, ← hg]; exact e
    exact congrArg Subtype.val (ha this)
  · exact him op2 op2_sub
  · rw [← him _ s1_sub]; simp [JordanRing.boundary]
  · rw [← him _ s2_sub]; simp [JordanRing.boundary]

theorem reciprocity_ring (a : JordanRing ℂ) (ha : a.Jordan) :
    0 < S15.extremalLength volume a.through ∧ S15.extremalLength volume a.through < ∞ ∧
    0 < S15.extremalLength volume a.essential ∧ S15.extremalLength volume a.essential < ∞ ∧
    S15.extremalLength volume a.through * S15.extremalLength volume a.essential = 1 := by
  obtain ⟨g, H, e0, e1, e2⟩ := exists_topRing ha
  obtain ⟨L, h, P⟩ := H.uniform
  have := P.reciprocity
  rw [← e0, ← e1, ← e2] at this
  exact this

/-- **Reciprocity.** The modulus of a quadrilateral and of its conjugate, and the two moduli of a
ring, are reciprocal. -/
theorem reciprocity : S15.U8_1_reciprocity := ⟨reciprocity_quad, reciprocity_ring⟩

end CriticalFK.P30
