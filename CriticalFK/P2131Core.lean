import CriticalFK.P2131Ring
import CriticalFK.P1992Found
import CriticalFK.P1761Final

/-! P2131: one sample. On loops which stay visible, two flags which are drawn near each other are near along the loop (`core`).
Different visible loops have different partners in the limit, and these are disjoint compact sets (`loops_apart`). One visible loop is the marked loop or the ring at one of
finitely many addresses (`P1761.found`, along an ultrafilter), and there `RingsApart` applies. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2131
open I01 S03 ST1 P1160 P1761

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

abbrev Fl (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) := ST1.Flag (ST4.size (x.primary.finite j ω).1)
abbrev dec (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) := representative (x.primary.finite j ω).2.1.1.1

/-- A point of the drawn flag. -/
def spot (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (t : Fl x ω j) (p : Triangle) : ST1.Sphere :=
  x.primary.placement ω j (flagInclusion (dec x ω j).1.val t p)

/-- The loop of the flag is visible at the level d. -/
def Shows (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (d : ℝ) (t : Fl x ω j) : Prop := ¬ Small d (shown x.primary ω j (lp (dec x ω j) t))

theorem mesh (h : x.SpatialComparison ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (t : Fl x ω j) p q, dist (spot x ω j t p) (spot x ω j t q) < ε :=
  h.2.1 ε hε

theorem own_point (j : ℕ) (t : Fl x ω j) : ∃ p, spot x ω j t p ∈ shown x.primary ω j (lp (dec x ω j) t) :=
  ⟨segmentPoint (dec x ω j).2 t 0, mem_image_of_mem _ ⟨t, rfl, 0, rfl⟩⟩

/-- The occurrences above a level have disjoint traces, with a common distance. -/
theorem separation {Γ : ST3.LoopCollection} (hΓ : Γ.IsSimpleDisjoint) {d : ℝ} (hd : 0 < d) : ∃ σ : ℝ, 0 < σ ∧
    ∀ o o' : ST3.Occurrence Γ, d < (ST3.occurrenceLoop o).diameter → d < (ST3.occurrenceLoop o').diameter → o ≠ o' →
      ∀ a ∈ (ST3.occurrenceLoop o).trace, ∀ b ∈ (ST3.occurrenceLoop o').trace, σ ≤ dist a b := by
  have hF := ST3.finite_large_occurrences Γ d hd
  have hc (o : ST3.Occurrence Γ) : IsCompact (ST3.occurrenceLoop o).trace := isCompact_range (Quot.out (ST3.occurrenceLoop o)).continuous
  have : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ o ∈ {o : ST3.Occurrence Γ | d < (ST3.occurrenceLoop o).diameter}, ∀ o' ∈ {o : ST3.Occurrence Γ | d < (ST3.occurrenceLoop o).diameter},
      o ≠ o' → ∀ a ∈ (ST3.occurrenceLoop o).trace, ∀ b ∈ (ST3.occurrenceLoop o').trace, σ ≤ dist a b := by
    refine (hF.eventually_all).2 fun o _ => (hF.eventually_all).2 fun o' _ => ?_
    by_cases h : o = o'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · obtain ⟨r, hr, h1⟩ := Metric.exists_pos_forall_lt_edist (hc o) (hc o').isClosed (hΓ.2 o o' h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (NNReal.coe_pos.2 hr))] with σ hσ _ a ha b hb
      have h2 := h1 a ha b hb
      rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at h2
      exact (le_of_lt hσ).trans h2.le
  obtain ⟨σ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨σ, h2, fun o o' h h' => h1 o h o' h'⟩

/-- **Different visible loops are apart.** -/
theorem loops_apart (h : x.SpatialComparison ω) (hd' : (x.sphere ω).1.1.2.IsSimpleDisjoint) {d : ℝ} (hd : 0 < d) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop,
    ∀ t u : Fl x ω j, Shows x ω j d t → Shows x ω j d u → lp (dec x ω j) t ≠ lp (dec x ω j) u → ∀ p q, ρ ≤ dist (spot x ω j t p) (spot x ω j u q) := by
  obtain ⟨σ, hσ, hs⟩ := separation hd' (show 0 < d / 4 by positivity)
  obtain ⟨-, -, -, ⟨η, hη, hc⟩, -⟩ := id h
  set ε := min (σ / 8) (d / 8) with hεd
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have e1 : ε ≤ σ / 8 := min_le_left _ _
  have e2 : ε ≤ d / 8 := min_le_right _ _
  refine ⟨σ / 4, by positivity, ?_⟩
  filter_upwards [hc ε hε, mesh h hε] with j ⟨A', B', e, h1, h2, _⟩ hm t u ht hu hne p q
  have big : ∀ v : Fl x ω j, Shows x ω j d v → d / 2 < (ST3.loopOf (η j (lp (dec x ω j) v))).diameter := by
    intro v hv
    by_contra hc
    refine hv fun a ha b hb => ?_
    have h3 : (ST3.loopOf (η j (lp (dec x ω j) v))).trace = shown x.primary ω j (lp (dec x ω j) v) := (ST3.trace_loopOf _).trans (hη j _).2
    have h4 : dist a b ≤ (ST3.loopOf (η j (lp (dec x ω j) v))).diameter :=
      Metric.dist_le_diam_of_mem (isCompact_range (Quot.out (ST3.loopOf (η j (lp (dec x ω j) v)))).continuous).isBounded (h3 ▸ ha) (h3 ▸ hb)
    linarith [not_lt.1 hc]
  have hit : ∀ v : Fl x ω j, Shows x ω j d v → ∃ hv : lp (dec x ω j) v ∈ A', d / 4 < (ST3.occurrenceLoop (e ⟨_, hv⟩).val).diameter ∧
      ∀ p, ∃ a ∈ (ST3.occurrenceLoop (e ⟨_, hv⟩).val).trace, dist a (spot x ω j v p) < 2 * ε := by
    intro v hv
    have b1 := big v hv
    have hA : lp (dec x ω j) v ∈ A' := by
      by_contra hn
      have := h2 _ hn
      linarith
    have b2 := (h1 ⟨_, hA⟩).1
    refine ⟨hA, ?_, fun p => ?_⟩
    · have := (abs_le.1 (ST3.diameter_lipschitz (ST3.loopOf (η j (lp (dec x ω j) v))) (ST3.occurrenceLoop (e ⟨_, hA⟩).val))).2
      linarith
    · obtain ⟨p', hp'⟩ := own_point j v
      have h3 : spot x ω j v p' ∈ (ST3.loopOf (η j (lp (dec x ω j) v))).trace :=
        ((ST3.trace_loopOf _).trans (hη j (lp (dec x ω j) v)).2).ge hp'
      have b3 : ST3.dLoop (ST3.occurrenceLoop (e ⟨_, hA⟩).val) (ST3.loopOf (η j (lp (dec x ω j) v))) < ε := by
        have := dist_comm (ST3.occurrenceLoop (e ⟨_, hA⟩).val) (ST3.loopOf (η j (lp (dec x ω j) v)))
        exact lt_of_eq_of_lt this b2
      obtain ⟨a, ha, h4⟩ := near_trace b3 h3
      refine ⟨a, ha, ?_⟩
      have := dist_triangle a (spot x ω j v p') (spot x ω j v p)
      have := hm v p' p
      linarith
  obtain ⟨a1, a2, a3⟩ := hit t ht
  obtain ⟨b1, b2, b3⟩ := hit u hu
  have hoo : (e ⟨_, a1⟩).val ≠ (e ⟨_, b1⟩).val := fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨a, a4, a5⟩ := a3 p
  obtain ⟨b, b4, b5⟩ := b3 q
  have h3 := hs _ _ a2 b2 hoo a a4 b b4
  have h4 := dist_triangle4 a (spot x ω j t p) (spot x ω j u q) b
  rw [dist_comm (spot x ω j u q) b] at h4
  linarith

/-- The two flags of one triangle have a common point. -/
theorem seam_point (j : ℕ) (t : Fl x ω j) : ∃ p, spot x ω j (seam (dec x ω j) t) p = spot x ω j t p := by
  have h : ∀ i : Fin 3, ∃ p, barycentric p i = 0 := fun i => by
    fin_cases i
    · exact ⟨triangleCorner 1, by simp [barycentric, triangleCorner]⟩
    · exact ⟨triangleCorner 0, by simp [barycentric, triangleCorner]⟩
    · exact ⟨triangleCorner 0, by simp [barycentric, triangleCorner]⟩
  obtain ⟨p, hp⟩ := h (if t.1.1 ∈ (dec x ω j).2 then 0 else 2)
  exact ⟨p, congrArg (x.primary.placement ω j) (P84.inclusion_side _ t _ p hp)⟩

theorem half_near {j : ℕ} {ε : ℝ} (hm : ∀ (t : Fl x ω j) p q, dist (spot x ω j t p) (spot x ω j t q) < ε) {t t' : Fl x ω j}
    (h : t = t' ∨ t = seam (dec x ω j) t') (p) : ∃ p', dist (spot x ω j t p) (spot x ω j t' p') < ε := by
  rcases h with rfl | rfl
  · exact ⟨p, hm _ _ _⟩
  · obtain ⟨q, hq⟩ := seam_point j t'
    exact ⟨q, hq ▸ hm _ p q⟩

/-- **One visible loop.** -/
theorem loop_near (H : P1992.Common x ω) (hP : Tendsto x.primary.scale atTop atTop) (hR : P1856.RingsApart x.primary ω) {d β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {t u : ∀ N, Fl x ω (J N)} (ht : ∀ᶠ N in (V : Filter ℕ), Shows x ω (J N) d (t N))
    (he : ∀ᶠ N in (V : Filter ℕ), lp (dec x ω (J N)) (t N) = lp (dec x ω (J N)) (u N))
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in (V : Filter ℕ), ∃ p q, dist (spot x ω (J N) (t N) p) (spot x ω (J N) (u N) q) < ε) :
    ∀ᶠ N in (V : Filter ℕ), ∃ K : ℕ, (K : ℝ) ≤ β * x.primary.scale (J N) ∧ Joined (dec x ω (J N)) (t N) (u N) K := by
  obtain ⟨hR1, hR2⟩ := hR (β / 6) (by positivity)
  -- one ring with its panel
  have key : ∀ {ρ : ℝ}, 0 < ρ → (∀ᶠ N in (V : Filter ℕ), ∃ (r : RingPanel (dec x ω (J N))) (v : _), Reads r (lp (dec x ω (J N)) (t N)) v ∧
      P1856.PanelApart (x.primary.placement ω (J N)) r (β / 6 * x.primary.scale (J N)) ρ) →
      ∀ᶠ N in (V : Filter ℕ), ∃ K : ℕ, (K : ℝ) ≤ β * x.primary.scale (J N) ∧ Joined (dec x ω (J N)) (t N) (u N) K := by
    intro ρ hρ hr
    filter_upwards [hr, he, hn (ρ / 3) (by positivity), hJ.eventually (mesh H.spatial (show 0 < ρ / 3 by positivity)),
      hJ.eventually (hP.eventually_ge_atTop (4 / β))] with N ⟨r, v, a1, a2⟩ a3 ⟨p, q, a4⟩ a5 a6
    obtain ⟨K, b1, b2⟩ := a1.near a2 rfl a3.symm fun t' u' h1 h2 => by
      obtain ⟨p', hp'⟩ := half_near a5 h1 p
      obtain ⟨q', hq'⟩ := half_near a5 h2 q
      refine ⟨p', q', ?_⟩
      change dist (spot x ω (J N) t' p') (spot x ω (J N) u' q') < ρ
      have := dist_triangle4 (spot x ω (J N) t' p') (spot x ω (J N) (t N) p) (spot x ω (J N) (u N) q) (spot x ω (J N) u' q')
      rw [dist_comm (spot x ω (J N) t' p') (spot x ω (J N) (t N) p)] at this
      linarith
    refine ⟨K, b1.trans ?_, b2⟩
    have : 4 ≤ β * x.primary.scale (J N) := by rwa [div_le_iff₀' hβ] at a6
    linarith
  rcases Ultrafilter.eventually_or.1 (show ∀ᶠ N in (V : Filter ℕ), lp (dec x ω (J N)) (t N) = (markedLoop (x.primary.finite (J N) ω)).loop ∨
    lp (dec x ω (J N)) (t N) ≠ (markedLoop (x.primary.finite (J N) ω)).loop from Eventually.of_forall fun _ => em _) with hc | hc
  · obtain ⟨ρ, hρ, h1⟩ := hR1
    refine key hρ ?_
    filter_upwards [hc, hJ.eventually h1, hJ.eventually (H.fine.full [])] with N a1 a2 ⟨c, a3, _⟩
    unfold finiteCaller at a3
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.1 a3
    obtain ⟨v, hv⟩ := central_reads hp
    exact ⟨_, v, a1 ▸ hv, a2⟩
  · obtain ⟨a, h1, h2, h3⟩ := found H.fine H.mesh H.close hd hJ (c := fun N => lp (dec x ω (J N)) (t N)) ht hc
    obtain ⟨b, i, rfl⟩ := P1587.child_name h1 h2
    obtain ⟨ρ, hρ, h4⟩ := hR2 b
    refine key hρ ?_
    filter_upwards [h3, hJ.eventually h4] with N ⟨c, a1, a2, a3, a4⟩ a5
    rw [P873.finiteCaller_child] at a1
    obtain ⟨c', b1, b2⟩ := Option.bind_eq_some_iff.1 a1
    have hm := List.mem_of_getElem? b2
    rw [callerChildren, List.mem_mergeSort, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      obtain ⟨l, hl, hle⟩ := List.getElem_of_mem he
      have he' : (requestTrace (x.primary.finite (J N) ω) b)[l]? = some e := by
        simp only [requestTrace, b1, Option.map_some, Option.getD_some]
        rw [List.getElem?_eq_getElem hl, hle]
      obtain ⟨z, hz⟩ : ∃ z, requestState (x.primary.finite (J N) ω) b l = some z := by
        cases l with
        | zero => exact ⟨_, by simp only [requestState, b1]; rfl⟩
        | succ l =>
          refine ⟨((callerTrace (x.primary.finite (J N) ω).2.1 c')[l]'(by omega)).after, ?_⟩
          simp [requestState, b1, List.getElem?_eq_getElem (show l < (callerTrace (x.primary.finite (J N) ω).2.1 c').length by omega)]
      obtain ⟨hev, hzd⟩ := P872.request_step hz he'
      cases hst : e.step with
      | bridge s j =>
        unfold detachedCaller at a2
        rw [hst] at a2
        dsimp only at a2
        split_ifs at a2 <;> cases a2
      | face s runs =>
        rw [P505.detachedCaller_disk] at a3 a4
        obtain ⟨v, hv⟩ := face_reads hzd hev hst a3
        exact ⟨_, v, (show _ = _ from a4) ▸ hv, a5 l z e hz he'⟩
    · rw [Option.mem_toList] at hm
      rw [P659.terminal_negative hm] at a2; cases a2

/-- All flags on visible loops which are drawn near each other are near along the loop. -/
def Tight (x : RawSurfaceData Ω) (ω : Ω) (d β κ : ℝ) (j : ℕ) : Prop := ∀ t u : Fl x ω j, Shows x ω j d t → Shows x ω j d u →
  (∃ p q, dist (spot x ω j t p) (spot x ω j u q) < κ) → ∃ K : ℕ, (K : ℝ) ≤ β * x.primary.scale j ∧ Joined (dec x ω j) t u K

/-- **One sample.** -/
theorem core (H : P1992.Common x ω) (hP : Tendsto x.primary.scale atTop atTop) (hR : P1856.RingsApart x.primary ω)
    (hD : (x.sphere ω).1.1.2.IsSimpleDisjoint) {d β : ℝ} (hd : 0 < d) (hβ : 0 < β) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, Tight x ω d β κ j := by
  by_contra hc
  push Not at hc
  have h1 (n : ℕ) : ∃ j ≥ n, ¬ Tight x ω d β (1 / ((n : ℝ) + 1)) j := by
    have := frequently_atTop.1 (hc (1 / ((n : ℝ) + 1)) (by positivity)) n
    exact this
  choose J hJ hbad using h1
  unfold Tight at hbad
  push Not at hbad
  choose t u h1 h2 h3 h4 using hbad
  choose p q h3 using h3
  have hJ' : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in (V : Filter ℕ), dist (spot x ω (J N) (t N) (p N)) (spot x ω (J N) (u N) (q N)) < ε := fun ε hε => by
    filter_upwards [hV (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))] with N hN using (h3 N).trans hN
  obtain ⟨ρ, hρ, h5⟩ := loops_apart H.spatial hD hd
  have he : ∀ᶠ N in (V : Filter ℕ), lp (dec x ω (J N)) (t N) = lp (dec x ω (J N)) (u N) := by
    filter_upwards [hV (hJ'.eventually h5), hn ρ hρ] with N a1 a2
    by_contra hne
    exact absurd (a1 _ _ (h1 N) (h2 N) hne _ _) (not_le.2 a2)
  obtain ⟨N, K, b1, b2⟩ := (loop_near H hP hR hd hβ (hJ'.mono_left hV) (Eventually.of_forall h1) he fun ε hε => (hn ε hε).mono fun N h => ⟨_, _, h⟩).exists
  exact h4 N K b1 b2

end CriticalFK.P2131
