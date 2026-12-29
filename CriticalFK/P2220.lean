import CriticalFK.P2220Ring
import CriticalFK.P2178Plan
import CriticalFK.P590
import CriticalFK.P1644Law

/-! P2220: `P2178.Gap4`, the two sides of a ring. Along an ultrafilter either the slot is below the least length of the side since the birth, then it is a slot of the ring itself (`ring_close`); or c = 0 and the end is no jump (`spot`),
then the slot was made in a short window behind the step of least length, and there the highest slot of the ring meets the active edge. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2220
open I01 S08 P1153 P1374 P1644 P2178
open P1798 (sg state_ex state_next)
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid BornAt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem edg_some {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {ℓ : ℕ} (h : ℓ ∈ z.frame.slots) : (edg x ℓ).Nonempty := by
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (P1232.slots_mem hz h)
  exact ⟨_, mem_iUnion₂.2 ⟨_, hd, P506.sideOrigin_mem_trace _ _⟩⟩

theorem side_slots {b : SlotFrame} {i : Fin 2} {H ℓ : ℕ} (h : (b.sideList (sg i))[H]? = some ℓ) : ℓ ∈ b.slots := by
  have h := List.mem_of_getElem? h
  fin_cases i
  · have h : ℓ ∈ b.left := h
    simp [SlotFrame.slots, h]
  · have h : ℓ ∈ b.right := h
    simp [SlotFrame.slots, h]

theorem opposite_at (S : P1860.Fit y ω) (S' : P1867.Seen y.primary ω) (hF : ∀ b v, (y.primary.limit ω).tree b = .inr v → Fine (side (path v), life v)) : Opposite dir y ω := by
  intro a p s t h hp hst ht hh k E hE c i e q k' c' hr hq hO n hn
  obtain ⟨p₁, q₁, σ, r1, r2, hb, -, hσt, hs, h1, hup, rfl⟩ := hr
  cases Option.some.inj (hp.symm.trans r1)
  cases Option.some.inj (hq.symm.trans r2)
  obtain ⟨I, n', hI, hg, hn', hcl⟩ := ring_close S S' hF hp hq hb hs h1 (hup σ le_rfl hσt) hO
  refine ⟨n', hn', fun ε hε => ?_⟩
  have g := S.sam.fine.base
  have hP := g.scale
  have hv : (y.primary.limit ω).tree a = .inr p := P2036.nodeAt_inr hp
  have hf := hF a p hv
  have ht0 : 0 < t := zero_le.trans_lt hσt
  have hσ : (σ : ℝ≥0∞) < life p := (ENNReal.coe_lt_coe.2 hσt).trans ht
  -- heights
  have hc : 0 ≤ c := ge_of_tendsto hn ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have hD : 0 < E - c := by
    refine lt_of_le_of_lt ?_ h1
    obtain ⟨p₂, q₂, b1, b2, -, b4, -, b6⟩ := hb
    cases Option.some.inj (hp.symm.trans b1)
    cases Option.some.inj (hq.symm.trans b2)
    rw [ite_eq_left hs] at b6
    have := P143.leftNeBot b4
    have hL : Function.leftLim (sw p k) σ = sideOf p k σ - perimOf q := leftLim_eq_of_tendsto b6
    rw [← hL]
    by_contra hn
    exact hf σ σ 0 hσ ⟨k, k + 1, by fin_cases k <;> decide, .inr (.inl (.inr (not_le.1 hn).le))⟩
  have lE := end_len g hv hf ht0 ht hh hE
  set H : ℕ → ℕ := fun j => len y.primary ω a j (h j) k - n j with hHd
  have hnl : ∀ᶠ j in atTop, H j + n j = len y.primary ω a j (h j) k :=
    (P2217.nat_lt hP hn lE (by linarith) 0).mono fun j hj => by simp only [hHd]; omega
  have hH : Tendsto (fun j => (H j : ℝ) / y.primary.scale j) atTop (𝓝 (E - c)) := P2217.sub_lim lE hn hnl
  -- the chart
  obtain ⟨δ, hδ, hΦ⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (y.sphere ω).1).continuous) ε hε
  obtain ⟨s₁, hs₁, hcl⟩ := hcl (δ / 4) (by positivity)
  have hIh := lt_ev g tendsto_id ((at_next hg hI).tendsto g hv) hh.1 (NNReal.coe_lt_coe.2 hσt)
  obtain ⟨l, hl⟩ := mn_arg (p := y.primary) (ω := ω) (a := a) (fun j => I j + 1) h k
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  change ∀ᶠ j in (U : Filter ℕ), _
  have st := hU (state_ev g hv ht hh.1)
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (U : Filter ℕ)) fun j => lt_or_ge (H j) (mn y.primary ω a (fun j => I j + 1) h k j)) with h3 | h3
  · -- a slot of the ring itself
    filter_upwards [h3, st, hU hcl, hU hIh, hU hnl, hU (close_ev hP hH hs₁)] with j k1 ⟨z, e, hz, he⟩ ⟨ℓ', c1, w, c2, _, c3⟩ k2 k3 k4
    have k2 : I j + 1 < h j := k2
    obtain ⟨hpe, -, -⟩ := request_fair hz he
    have low : ∀ r, I j + 1 ≤ r → r ≤ h j → H j < ln (y.primary.finite j ω) a r k := fun r r1 r2 => k1.trans_le (mn_le (f := fun j => I j + 1) r1 r2)
    have hlen := side_len (i := k) hz
    have h4 := low (h j) k2.le le_rfl
    have k3 : H j + n j = ln (y.primary.finite j ω) a (h j) k := k3
    have h5 := List.getElem?_eq_getElem (l := z.frame.sideList (sg k)) (i := H j) (by rw [hlen]; exact h4)
    set ℓ := (z.frame.sideList (sg k))[H j]'(by rw [hlen]; exact h4)
    refine ⟨ℓ, ℓ', ⟨z, hz, P2217.label_at _ _ (by omega) (by omega) ?_⟩, (edg_some hpe.1 (side_slots h5)).image _, c1, ?_⟩
    · rw [hlen, show ln (y.primary.finite j ω) a (h j) k - n j = H j by omega]; exact h5
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
      exact hΦ ((c3 (H j) ℓ ((stay c2 k2.le hz low).symm.trans h5) k4 u hu u' hu').trans (by linarith))
  · -- a slot which was made at the end
    have hl' : ∀ᶠ j in (U : Filter ℕ), I j + 1 ≤ l j ∧ l j ≤ h j ∧ mn y.primary ω a (fun j => I j + 1) h k j = len y.primary ω a j (l j) k :=
      hU (hIh.mono fun j hj => hl j (le_of_lt hj))
    obtain ⟨rfl, hG, hlt⟩ := spot g hv hf hσt ht hg hI hh hE hc hup hU (hl'.mono fun j q => q.1) (hl'.mono fun j q => q.2.1) hH
      (by filter_upwards [h3, hl'] with j q1 q2; rw [← q2.2.2]; exact q1)
    have hEt : sw p k t = E := by
      have := P143.leftNeBot ht0
      rw [← flat hf ht hG k]; exact leftLim_eq_of_tendsto hE
    have ll := lim_flat g hv hf ht hG hU hlt k
    rw [hEt] at ll
    rw [sub_zero] at hD hcl
    have near : ∀ᶠ j in (U : Filter ℕ), |(len y.primary ω a j (l j) k : ℝ) - E * y.primary.scale j| ≤ s₁ / 2 * y.primary.scale j := by
      filter_upwards [Metric.tendsto_nhds.1 ll (s₁ / 2) (half_pos hs₁), hU (hP.eventually_gt_atTop 0)] with j q1 q2
      rw [Real.dist_eq] at q1
      have e : (len y.primary ω a j (l j) k : ℝ) - E * y.primary.scale j = ((len y.primary ω a j (l j) k : ℝ) / y.primary.scale j - E) * y.primary.scale j := by field_simp
      rw [e, abs_mul, abs_of_pos q2]
      exact mul_le_mul_of_nonneg_right q1.le q2.le
    obtain ⟨δ₁, hδ₁, hrun⟩ := run_small g hv S.sam.fine.sweep (show 0 < δ / 4 by positivity) t
    have hsm := hrun t (by simpa using hδ₁) U id h l (fun _ => 0) (tendsto_id.mono_left hU) (hh.1.mono_left hU) hlt (fun h => absurd hG h) (.of_forall fun _ h => absurd hG h)
    obtain ⟨nm, hnm⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests a
    filter_upwards [h3, st, hU hcl, hl', hU hnl, near, hsm, hU hnm, hU (S.sam.fine.flags (δ / 8) (by positivity)), hU (hP.eventually_gt_atTop (2 / s₁)), hU (hP.eventually_gt_atTop 0), ll.eventually_const_lt hD]
      with j k1 ⟨z, e, hz, he⟩ ⟨ℓ', c1, w, c2, _, c3⟩ ⟨l1, l2, l3⟩ k3 k4 k5 k6 k7 k8 k9 k10
    rw [l3] at k1
    have k1 : ln (y.primary.finite j ω) a (l j) k ≤ H j := k1
    have k3 : H j + n j = ln (y.primary.finite j ω) a (h j) k := k3
    have hl0 : 0 < ln (y.primary.finite j ω) a (l j) k := by
      rw [lt_div_iff₀ k9, zero_mul] at k10; exact_mod_cast k10
    -- the state of least length
    obtain ⟨zl, el, a1, a2⟩ : ∃ zl el, requestState (y.primary.finite j ω) a (l j) = some zl ∧ (requestTrace (y.primary.finite j ω) a)[l j]? = some el := by
      rcases l2.eq_or_lt with h4 | h4
      · exact ⟨z, e, by rw [h4]; exact hz, by rw [h4]; exact he⟩
      · obtain ⟨zl, el, a1, a2, -⟩ := step_ex h4 hz
        exact ⟨zl, el, a1, a2⟩
    obtain ⟨hpl, hxl, -⟩ := request_fair a1 a2
    obtain ⟨hpe, -, -⟩ := request_fair hz he
    have mos : ∀ {r w}, requestState (y.primary.finite j ω) a r = some w → mosaicState (y.primary.finite j ω) nm r = some w := fun h => by simpa only [mosaicState, requestState, k6] using h
    have hll := side_len (i := k) a1
    have h5 := List.getElem?_eq_getElem (l := zl.frame.sideList (sg k)) (i := ln (y.primary.finite j ω) a (l j) k - 1) (by rw [hll]; omega)
    set v := (zl.frame.sideList (sg k))[ln (y.primary.finite j ω) a (l j) k - 1]'(by rw [hll]; omega)
    have h6 := (stay c2 l1 a1 fun r r1 r2 => by
      have : mn y.primary ω a (fun j => I j + 1) h k j ≤ ln (y.primary.finite j ω) a r k := mn_le (f := fun j => I j + 1) r1 (r2.trans l2)
      rw [l3] at this
      have this : ln (y.primary.finite j ω) a (l j) k ≤ ln (y.primary.finite j ω) a r k := this
      omega).symm.trans h5
    have h7 : |((ln (y.primary.finite j ω) a (l j) k - 1 : ℕ) : ℝ) - E * y.primary.scale j| ≤ s₁ * y.primary.scale j := by
      rw [div_lt_iff₀ hs₁] at k8
      rw [Nat.cast_sub hl0, Nat.cast_one]
      rw [abs_le] at k4 ⊢
      constructor <;> linarith [k4.1, k4.2]
    obtain ⟨x₀, ⟨s1, s2, s3⟩, s4, s5, s6⟩ := top_meets (i := k) a1 (P1376.vert_state (mos a1)) hxl hpl.1 hl0 h5
    have hx₀ : x₀ ∈ activeEdgeTrace zl := P1376.active_of hpl.1 s5 s6
    have near' := c3 _ v h6 h7 x₀ (mem_iUnion₂.2 ⟨s1, s2, s3⟩)
    -- the window
    have small : l j < h j → ∀ u ∈ exploredCell (y.primary.finite j ω) a (l j) (h j), dist (y.primary.placement ω j u) (y.primary.placement ω j x₀) < δ / 4 := fun h8 u hu => by
      have wide : exploredCell (y.primary.finite j ω) a (l j) (h j) ⊆ exploredCell (y.primary.finite (id j) ω) a (min (h j) (l j)) (max (h j) (l j) + 1) := by
        rintro b ⟨r, e', t1, t2, t3⟩
        exact ⟨r, e', (min_le_right _ _).trans t1, by have := le_max_left (h j) (l j); omega, t3⟩
      refine k5 _ (mem_image_of_mem _ (wide hu)) _ (mem_image_of_mem _ (wide ⟨l j, el, le_rfl, h8, a2, .inr ⟨zl, a1, ?_⟩⟩))
      unfold exposedOperation
      split
      · exact hx₀
      · exact .inr hx₀
    have act := fun (z : PeelState (ST1.representative (y.primary.finite j ω).2.1.1.1)) => P873.active_small (y.primary.placement ω j) (show 2 * (δ / 8) ≤ δ / 4 by linarith) k7 z
    obtain ⟨ℓ, t1, t2, t3⟩ : ∃ ℓ, SlotAt y ω j a (h j) k (n j) ℓ ∧ (edg (y.primary.finite j ω) ℓ).Nonempty ∧
        ∀ u ∈ edg (y.primary.finite j ω) ℓ, dist (y.primary.placement ω j u) (y.primary.placement ω j x₀) < δ / 2 := by
      rcases Nat.eq_zero_or_pos (n j) with h8 | h8
      · refine ⟨z.frame.active, ⟨z, hz, by rw [h8]; simp [sideLabels]⟩, edg_some hpe.1 (by simp [SlotFrame.slots]), fun u hu => ?_⟩
        have hu' : u ∈ activeEdgeTrace z := lies_edg (fun b hb => P1376.active_of hpe.1 hb) hu
        rcases l2.eq_or_lt with h9 | h9
        · rw [h9] at a1
          cases a1.symm.trans hz
          linarith [act _ _ (mem_image_of_mem _ hu') _ (mem_image_of_mem _ hx₀)]
        · obtain ⟨b, b1, b2⟩ := P1376.touch_run k6 h9 (mos hz)
          linarith [act _ _ (mem_image_of_mem _ hu') _ (mem_image_of_mem _ b1), small h9 b b2, dist_triangle (y.primary.placement ω j u) (y.primary.placement ω j b) (y.primary.placement ω j x₀)]
      · have h9 : l j < h j := l2.lt_of_ne fun h9 => by rw [h9] at k1; omega
        have hlen := side_len (i := k) hz
        have h10 := List.getElem?_eq_getElem (l := z.frame.sideList (sg k)) (i := H j) (by rw [hlen]; omega)
        refine ⟨_, ⟨z, hz, P2217.label_at _ _ h8 (by omega) ?_⟩, edg_some hpe.1 (side_slots h10), fun u hu => ?_⟩
        · rw [show (z.frame.sideList (sg k)).length - n j = H j by omega]; exact h10
        · linarith [small h9 u (lies_edg (made h9 hz k1 h10) hu)]
    refine ⟨ℓ, ℓ', t1, t2.image _, c1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    exact hΦ (by linarith [t3 u hu, near' u' hu', dist_triangle (y.primary.placement ω j u) (y.primary.placement ω j x₀) (y.primary.placement ω j u')])

/-- **`P2178.Gap4`**, the two sides of a ring. -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap4 := by
  refine ⟨dir, fun Ω _ _ y hy => ?_⟩
  obtain ⟨hp, hm⟩ := P590.extraction_of hy
  have hQ : P1644.FanAe NodeTyp := fun _ _ _ _ _ _ h => fan_typ h
  have h2 : ∀ᵐ ω ∂y.primary.law, ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [P1644.raw_has hQ (fun μ _ => nodeTyp_null μ) hT hF ⟨h, hm⟩, P1644.exact_has hQ (fun μ _ => nodeTyp_null μ) hT hF h]
  filter_upwards [P1860.fit_ae hT hF hy, h2] with ω a1 a2
  refine opposite_at a1.1 a1.2 fun b v hv => ?_
  have := (a2 b).1
  unfold P1160.val at this
  rwa [hv] at this

end CriticalFK.P2220
#print axioms CriticalFK.P2220.Gap4_of
