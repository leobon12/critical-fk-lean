import CriticalFK.P2131Core
import CriticalFK.P705Blue
import CriticalFK.P1836Weights
import CriticalFK.P1828Colour
import CriticalFK.P1702Size

/-! P2131: the smaller side of a loop, a number which is read from the map without a chart. A loop with a large smaller side is large in every good placement
(`side_large`); the smaller side of the central loop stays positive (`central_side`); the weight of the loops with large smaller side is bounded (`level_bounded`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2131
open I01 ST3 S09 P704 P1830 P1836

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {ω : Ω}

/-- The normalized area of the smaller side of a loop. -/
def side (b : Bare) (i : Loops b) : ℝ :=
  min (S03.blueArea (ST1.representative b.2.1) i) (1 - S03.blueArea (ST1.representative b.2.1) i)

theorem min_small {μ : Measure ST3.Sphere} [IsProbabilityMeasure μ] {ε : ℝ} {D O : Set ST3.Sphere} (hD : μ D < ENNReal.ofReal ε) (hO : MeasurableSet O)
    (h : O ⊆ D ∨ Oᶜ ⊆ D) : min (μ O).toReal (1 - (μ O).toReal) < ε := by
  have hs (S : Set ST3.Sphere) (hS : S ⊆ D) : (μ S).toReal < ε := ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hS).trans_lt hD)
  rcases h with h | h
  · exact (min_le_left _ _).trans_lt (hs _ h)
  · have h7 := hs _ h
    rw [prob_compl_eq_one_sub hO, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h7
    exact (min_le_right _ _).trans_lt h7

/-- **A loop with a large smaller side is not small.** -/
theorem side_large (h : x.SpatialComparison ω) (h0 : ∀ z, ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) {z} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ (i : Loops (bare x j ω)), ε ≤ side (bare x j ω) i → ∀ η : ParametrizedLoop,
      P1828.Tours (x.primary.finite j ω) (x.primary.placement ω j) i η → d < (loopOf η).diameter := by
  obtain ⟨r, hr, -, h1⟩ := P180.UniformSmallBalls_of ST3.Sphere _ _ h.2.2.1 h0 ε hε
  obtain ⟨d, hd, h2⟩ := P705.small_component hr
  refine ⟨d, hd, ?_⟩
  filter_upwards [h1] with j h4 i hi η hη
  have hp : IsProbabilityMeasure (placedArea (P539.markOf (x.primary.finite j ω)).1 (x.primary.placement ω j)) := P191.placed_probability _ _
  by_contra hc
  obtain ⟨p, h5⟩ := P705.blue_component hη.runs
  have e := (P1828.retarget_mass (x.primary.finite j ω) i).symm.trans h5
  have h7 := min_small (μ := placedArea (P539.markOf (x.primary.finite j ω)).1 (x.primary.placement ω j)) (h4 _) ((isCompact_range (Quot.out (loopOf η)).continuous).isClosed.isOpen_compl.connectedComponentIn).measurableSet
    (h2 (loopOf η) (not_lt.1 hc) p).choose_spec
  refine absurd hi (not_le.2 (lt_of_eq_of_lt ?_ h7))
  exact congrArg (fun a : ℝ => min a (1 - a)) e

/-- **The smaller side of the central loop stays positive.** -/
theorem central_side (h : x.SpatialComparison ω) (hg : P705.GoodMarked (x.sphere ω)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε ≤ side (bare x j ω) (markedLoop (x.primary.finite j ω)).loop := by
  obtain ⟨c1, c2, c3, c4, c5, ⟨η, c6, c7⟩, -⟩ := h
  obtain ⟨⟨-, g1⟩, ⟨i, hi⟩, g2⟩ := hg
  have g3 := g1 i
  have g4 := g2 i
  rw [hi] at g3 g4
  set ν : Measure ST3.Sphere := ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) with hν
  set L := (x.sphere ω).2.1
  have hp (b : Bool) : 0 < (ν (S08.sideDomain L b)).toReal := ENNReal.toReal_pos (g4.2.1 b).ne' (measure_ne_top _ _)
  have hs (b : Bool) : (ν (S08.sideDomain L b)).toReal = 1 - (ν (S08.sideDomain L (!b))).toReal := by
    rw [P705.sides_sum g3.1 g3.2.1 g4.1 b, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  set m := min (ν (S08.sideDomain L false)).toReal (ν (S08.sideDomain L true)).toReal with hm
  have hm0 : 0 < m := lt_min (hp _) (hp _)
  have hmb (b : Bool) : m ≤ (ν (S08.sideDomain L b)).toReal := by cases b; exacts [min_le_left _ _, min_le_right _ _]
  refine ⟨m / 2, half_pos hm0, ?_⟩
  filter_upwards [P705.blue_near (z := fun j => x.primary.finite j ω) (H := x.primary.placement ω) (η := η) c3 g3.1 g3.2.1 g4.1 c6
    (tendsto_iff_dist_tendsto_zero.2 c7) (half_pos hm0)] with j ⟨b, hb⟩
  change |S03.blueArea (ST1.representative (bare x j ω).2.1) (markedLoop (x.primary.finite j ω)).loop - _| < _ at hb
  have h1 := hmb b
  have h2 := hmb (!b)
  have h3 := hs b
  rw [abs_lt] at hb
  exact le_min (by linarith) (by linarith)

/-- The weight of loops of a given length is bounded. -/
theorem heft_near {P B : ℕ → ℝ} (hP : Tendsto P atTop atTop) {E len : ℝ} (hE : 0 < E) (hB : Tendsto (fun j => B j / P j) atTop (𝓝 E)) (hl : 0 < len) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ᶠ j in atTop, ∀ k l : ℕ, |(k : ℝ) / B j - len| ≤ δ → |(l : ℝ) / B j - len| ≤ δ → heft (P j) k l ≤ K := by
  by_contra hc
  push Not at hc
  have h1 (n : ℕ) : ∃ j ≥ n, ∃ k l : ℕ, |(k : ℝ) / B j - len| ≤ 1 / ((n : ℝ) + 1) ∧ |(l : ℝ) / B j - len| ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < heft (P j) k l :=
    frequently_atTop.1 (hc (1 / ((n : ℝ) + 1)) (by positivity) n) n
  choose J hJ k l hk hl' hh using h1
  have hJt : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  have hB0 : ∀ᶠ n in atTop, B (J n) ≠ 0 := (hJt.eventually (hB.eventually (lt_mem_nhds hE))).mono fun n hn h0 => by
    rw [h0, zero_div] at hn; exact lt_irrefl _ hn
  have key {u : ℕ → ℕ} (hu : ∀ n, |(u n : ℝ) / B (J n) - len| ≤ 1 / ((n : ℝ) + 1)) : Tendsto (fun n => (u n : ℝ) / P (J n)) atTop (𝓝 (len * E)) := by
    have a : Tendsto (fun n => (u n : ℝ) / B (J n)) atTop (𝓝 len) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hu tendsto_one_div_add_atTop_nhds_zero_nat)
    refine (a.mul (hB.comp hJt)).congr' ?_
    filter_upwards [hB0] with n hn
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hn]
  have hw : ∀ᶠ n in atTop, S03.centralWindow (k n) (l n) := Eventually.of_forall fun n => by
    by_contra hx
    have := hh n
    rw [heft, ite_eq_right (fun hy => hx hy.2)] at this
    exact absurd this (not_lt.2 (Nat.cast_nonneg n))
  have h2 := heft_limit (hP.comp hJt) (mul_pos hl hE) (key hk) (key hl') hw
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n => (hh n).le) tendsto_natCast_atTop_atTop) _ h2

/-- The weight of the loops with smaller side at least ε. -/
def levelAt (P ε : ℝ) (b : Bare) : ℝ := ∑ c : Loops b, if ε ≤ side b c then heftAt P b c else 0

/-- **The weight of the loops with large smaller side is bounded.** -/
theorem level_bounded (h : x.SpatialComparison ω) (h0 : ∀ z, ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) {z} = 0)
    (hP : Tendsto x.primary.scale atTop atTop) (hP0 : ∀ j, 0 ≤ x.primary.scale j)
    (hl : ∀ i : Occurrence (x.sphere ω).1.1.2, 0 < intrinsicLength (x.sphere ω).1.1.1 (occurrenceLoop i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ j in atTop, levelAt (x.primary.scale j) ε (bare x j ω) ≤ K := by
  obtain ⟨d, hd, h1⟩ := side_large h h0 hε
  obtain ⟨-, -, -, ⟨η, hη, hc⟩, -, -, -, h8⟩ := id h
  have hB : Tendsto (fun j => S03.B (ST4.size (bare x j ω).1) / x.primary.scale j) atTop (𝓝 (Real.exp (x.height ω))) :=
    P1702.scale_limit hP (h8.congr fun j => by simp [ST4.size, bare, bareOf])
  choose δ hδ K hK using fun i => heft_near hP (Real.exp_pos (x.height ω)) hB (hl i)
  have hF := finite_large_occurrences (x.sphere ω).1.1.2 (d / 2) (half_pos hd)
  set F := hF.toFinset with hFd
  have hFm (o) : o ∈ F ↔ d / 2 < (occurrenceLoop o).diameter := by simp [hFd]
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ d / 4 ∧ ∀ o ∈ F, e ≤ δ o := by
    have a0 {c : ℝ} (hc : 0 < c) : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≤ c := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
    have a1 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ o ∈ F, e ≤ δ o := (Finset.eventually_all F).2 fun o _ => a0 (hδ o)
    have a2 : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≤ d / 4 := a0 (by positivity)
    obtain ⟨e, b1, b2, b3⟩ := (a1.and (a2.and self_mem_nhdsWithin)).exists
    exact ⟨e, b3, b2, b1⟩
  refine ⟨∑ o ∈ F, max (K o) 0, ?_⟩
  filter_upwards [h1, hc e he0, (Finset.eventually_all F).2 fun o _ => hK o] with j b1 ⟨A', B', f, b2, b3, _⟩ b4
  have hT (c : Loops (bare x j ω)) : P1828.Tours (x.primary.finite j ω) (x.primary.placement ω j) c (η j c) := hη j c
  have big (c : Loops (bare x j ω)) (hs : ε ≤ side (bare x j ω) c) : ∃ hA : c ∈ A', (f ⟨c,hA⟩).val ∈ F ∧
      heftAt (x.primary.scale j) (bare x j ω) c ≤ K (f ⟨c,hA⟩).val := by
    have a1 := b1 c hs (η j c) (hT c)
    have hA : c ∈ A' := by by_contra hn; linarith [b3 c hn]
    obtain ⟨a2, a3, a4⟩ := b2 ⟨c,hA⟩
    have a5 : (f ⟨c,hA⟩).val ∈ F := by
      rw [hFm]
      have := (abs_le.1 (diameter_lipschitz (loopOf (η j c)) (occurrenceLoop (f ⟨c,hA⟩).val))).2
      linarith
    exact ⟨hA, a5, b4 _ a5 _ _ (a3.le.trans (he2 _ a5)) (a4.le.trans (he2 _ a5))⟩
  choose! hA a5 a6 using big
  have hh (c) : 0 ≤ heftAt (x.primary.scale j) (bare x j ω) c := heft_nonneg (hP0 j) _ _
  rw [levelAt, ← Finset.sum_filter, ← Finset.sum_attach]
  set s := Finset.univ.filter fun c : Loops (bare x j ω) => ε ≤ side (bare x j ω) c with hsd
  have hsm (c : s) : ε ≤ side (bare x j ω) c.1 := (Finset.mem_filter.1 c.2).2
  let g : s → Occurrence (x.sphere ω).1.1.2 := fun c => (f ⟨c.1,hA c.1 (hsm c)⟩).val
  have hg : Function.Injective g := fun c c' hcc => by
    have := congrArg Subtype.val (f.injective (Subtype.ext hcc))
    exact Subtype.ext this
  calc ∑ c ∈ s.attach, heftAt (x.primary.scale j) (bare x j ω) c.1 ≤ ∑ c ∈ s.attach, max (K (g c)) 0 :=
        Finset.sum_le_sum fun c _ => (a6 c.1 (hsm c)).trans (le_max_left _ _)
    _ = ∑ o ∈ s.attach.image g, max (K o) 0 := (Finset.sum_image (f := fun o => max (K o) 0) fun _ _ _ _ h => hg h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun c _ => a5 c.1 (hsm c)) fun _ _ _ => le_max_right _ _

end CriticalFK.P2131
