import CriticalFK.P1696Tree

/-! P1696: each child of a named caller is given by the cut or by the trees of the named callers below it. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- Few disks of each sweep are large. -/
theorem sweeps_count (h : Run c P x m t C) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ᶠ j in atTop, ∀ i n s u,
    (reqs c)[i]? = some (.sweep n s u) → (piece c (x j) (P j) (m j) i (.sweep n s u)).events.countP
      (fun e => decide (η * P j ≤ (e.child.filling.1 : ℝ))) ≤ N := by
  obtain ⟨H, g, -⟩ := h.base
  have key : ∀ i, ∃ N : ℕ, ∀ᶠ j in atTop, ∀ n s u, (reqs c)[i]? = some (.sweep n s u) →
      (piece c (x j) (P j) (m j) i (.sweep n s u)).events.countP (fun e => decide (η * P j ≤ (e.child.filling.1 : ℝ))) ≤ N := by
    intro i
    by_cases hi : ∃ n s u, (reqs c)[i]? = some (.sweep n s u)
    · obtain ⟨n, s, u, hr⟩ := hi
      obtain ⟨a, v, hv, hf⟩ := follow_at g h.real hr
      obtain ⟨N, hN⟩ := count_bounded g hv hη
      refine ⟨N, ?_⟩
      filter_upwards [hf, hN] with j hj hN n' s' u' hr'
      cases hr.symm.trans hr'
      obtain ⟨ca, hc⟩ := caller_at h.real hr j
      have hc : mosaicCaller (x j) n = some ca := hc
      rw [sweep_events hc]
      exact (((List.take_sublist _ _).trans (List.drop_sublist _ _)).countP_le).trans (hN ca (hj ▸ hc))
    · exact ⟨0, .of_forall fun j n s u hr => (hi ⟨n, s, u, hr⟩).elim⟩
  choose N hN using key
  refine ⟨(Finset.range (reqs c).length).sup N, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range (reqs c).length)).2 fun i _ => hN i] with j hj i n s u hr
  have hi := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1
  exact (hj i hi n s u hr).trans (Finset.le_sup hi)

/-- **Each child of a named caller is given.** -/
theorem give (h : Run c P x m t C) (h1 : Tiling) {e : S12.Address} (he : e ∈ names c) {f : S12.Address → S12.Address}
    (hf : ∀ g ∈ names c, ∀ᶠ n in atTop, mosaicCaller (x n) g = finiteCaller (x n) (f g)) (k : ℕ) :
    Given c C e (fun g => subtree (f g) t) (subtree (P873.child (f e) k) t) := by
  obtain ⟨H, g, hF⟩ := h.base
  set a := f e with ha
  obtain ⟨v, hv, -⟩ := h.fine.good.node a
  obtain ⟨w, hw, -, hs, -⟩ := h.fine.good.node (P873.child a k)
  obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step g hF hv k
  have hk : Cuts x a k I := hk
  -- the child is large
  set s := tot (path w) 0
  have hper : Tendsto (fun j => (P594.diskPerimeter (P873.child a k) (x j) : ℝ) / P j) atTop (𝓝 s) := by
    have h0 : (limitOf t).perimeter (P873.child a k) = s := by
      rw [P594.perimeter_eq]; change P594.perimOf (t _) = _; rw [hw]; rfl
    rw [← h0]
    exact P874.length_limit (p := seqData P x t H) (ω := ()) g.scale hw (g.node _) (.of_forall fun j d hd => by
      have hd : finiteCaller (x j) (P873.child a k) = some d := hd
      change (P594.diskPerimeter (P873.child a k) (x j) : ℝ) / P j = _
      simp only [P594.diskPerimeter, hd]; rfl)
  have hη : 0 < s / 2 := half_pos hs
  have data : ∀ᶠ j in atTop, ∃ ev ca, mosaicCaller (x j) e = some ca ∧ finiteCaller (x j) a = some ca ∧
      (mosaicTrace (x j) e)[I j]? = some ev ∧ (callerTrace (x j).2.1 ca)[I j]? = some ev ∧
      finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 ca ev) ∧ s / 2 * P j ≤ (ev.child.filling.1 : ℝ) ∧
      8 * (reqs c).length < S03.diskVolume ev.child.filling.2 := by
    filter_upwards [hk, hf e he, hper.eventually_const_lt (half_lt_self hs), volume_big g h.fine (P873.child a k) (8 * (reqs c).length)]
      with j ⟨ev, ca, q1, q2, q3⟩ hj hp hvol
    have hc : mosaicCaller (x j) e = some ca := hj.trans q2
    have hvol := hvol _ q3
    rw [P505.detachedCaller_disk] at hvol
    have hP0 : 0 < P j := one_pos.trans (h.big j)
    have h5 : (P594.diskPerimeter (P873.child a k) (x j) : ℝ) = ev.child.filling.1 := by
      simp [P594.diskPerimeter, q3, P505.detachedCaller_disk]
    rw [h5, lt_div_iff₀ hP0] at hp
    refine ⟨ev, ca, hc, q2, ?_, ?_, q3, hp.le, hvol⟩
    · rw [P1374.trace_same hj]; exact q1
    · rw [← trace_mosaic hj hc]; exact q1
  -- the three kinds of steps
  have three : ∀ᶠ j in (V : Filter ℕ), (∃ i ∈ Iio (reqs c).length, ∃ s u, (reqs c)[i]? = some (.sweep e s u) ∧
        (piece c (x j) (P j) (m j) i (.sweep e s u)).first ≤ I j ∧ I j < (piece c (x j) (P j) (m j) i (.sweep e s u)).last) ∨
      (∃ i ∈ Iio (reqs c).length, ∃ s, (reqs c)[i]? = some (.terminal e s) ∧
        (piece c (x j) (P j) (m j) i (.terminal e s)).first ≤ I j) ∨
      ∃ g ∈ (names c : Set S12.Address), P594.Above e g ∧ mosaicCaller (x j) g = finiteCaller (x j) (P873.child a k) := by
    filter_upwards [holds_ev h he, along data] with j hh ⟨ev, ca, hc, _, q1, _, q3, _, hvol⟩
    obtain ⟨d, hd, hall⟩ := h1 c (x j) (P j) (m j) (h.big j) (h.weight j) (h.real j) e he hh
    cases hc.symm.trans hd
    have find : ∀ {p}, p ∈ finiteMosaicPieces (x j) (P j) c.key.requests (m j) → ∃ i r, (reqs c)[i]? = some r ∧
        i ∈ Iio (reqs c).length ∧ p = piece c (x j) (P j) (m j) i r ∧ p.request = r := by
      intro p hp
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
      obtain ⟨r, hr, hq⟩ := piece_request hi
      exact ⟨i, r, hr, (List.getElem?_eq_some_iff.1 hr).1, hq, by rw [hq, P562.readMosaicPiece_request]⟩
    rcases hall (I j) ev q1 with ⟨p, hp, s, u, hr, w1, w2⟩ | ⟨p, hp, s, hr, w1⟩ | ⟨-, hsmall | ⟨g, hg, hab, -, hgc⟩⟩
    · obtain ⟨i, r, hi, hi', rfl, hr'⟩ := find hp
      cases hr'.symm.trans hr
      exact .inl ⟨i, hi', s, u, hi, w1, w2⟩
    · obtain ⟨i, r, hi, hi', rfl, hr'⟩ := find hp
      cases hr'.symm.trans hr
      exact .inr (.inl ⟨i, hi', s, hi, w1⟩)
    · exact absurd hsmall (not_le.2 hvol)
    · exact .inr (.inr ⟨g, hg, hab, hgc.trans q3.symm⟩)
  rcases Ultrafilter.eventually_or.1 three with hA | hB
  · -- a sweep
    obtain ⟨i, -, hA⟩ := pick (finite_Iio _) hA
    obtain ⟨-, s', u', hr, -⟩ := hA.exists
    obtain ⟨N, hN⟩ := sweeps_count h hη
    obtain ⟨⟨b, ι⟩, -, hq⟩ := pick (spots_finite c N) (q := fun q j => ¬ TermIndex c q.1 q.2 ∧ ∃ d,
        finiteCaller (x j) (P873.child a k) = some d ∧ cutEntry c (x j) (P j) (m j) q.1 q.2 = some d) (by
      filter_upwards [hA, along data, along hN] with j ⟨s'', u'', hr', w1, w2⟩ ⟨ev, ca, hc, _, _, q2, q3, q4, _⟩ hN
      obtain ⟨q, hq, n1, n2⟩ := sweep_spot (h.real j) hr' hc q2 w1 w2 q4 (hN · · · ·)
      exact ⟨q, hq, n1, _, q3, n2⟩)
    obtain ⟨-, hb, -⟩ := hq.exists
    refine .inl ⟨b, ι, hb, (lim_sub g ?_ (entry_lim h b ι)).symm⟩
    filter_upwards [hq] with j ⟨_, d, hd, hd'⟩
    exact ⟨d, hd, by rw [hd']; rfl⟩
  rcases Ultrafilter.eventually_or.1 hB with hB | hD
  · -- after a terminal
    obtain ⟨i, -, hB⟩ := pick (finite_Iio _) hB
    obtain ⟨-, s', hr, -⟩ := hB.exists
    obtain ⟨b, ι, hb, hent⟩ := term_spot (h.real 0) hr
    obtain ⟨δ, hδ, hlong⟩ := h.long
    obtain ⟨N, hN⟩ := count_bounded g hv hη
    obtain ⟨r, -, hq⟩ := pick_le (N := N + 1) (q := fun r j => ∃ d d', cutEntry c (x j) (P j) (m j) b ι = some d ∧
        finiteCaller (x j) (P873.child a k) = some d' ∧ (callerChildren (x j).2.1 d)[r]? = some d') (by
      filter_upwards [hB, along data, along hN, along hlong] with j ⟨s'', hr', w1⟩ ⟨ev, ca, hc, hca, _, q2, q3, q4, _⟩ hN hl
      cases hr.symm.trans hr'
      obtain ⟨d, h3, hlen⟩ := entry_long (h.big j) hδ (hl.2 b ι hb)
      have h3' := h3
      rw [hent] at h3
      have hne : callerTrace (x j).2.1 d ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen; linarith
      obtain ⟨ca', hc', hl', htr, hsame, -⟩ := entry_tail (Run.bit h j) h3 hne
      cases hc.symm.trans hc'
      have w1 : requestStep (x j) (P j) (reqs c) (m j) e s' ≤ I j := w1
      have hev : ev ∈ callerTrace (x j).2.1 d := by
        rw [htr]
        refine List.mem_of_getElem? (i := I j - requestStep (x j) (P j) (reqs c) (m j) e s') ?_
        rw [List.getElem?_drop, Nat.add_sub_cancel' w1]; exact q2
      have hcount : (callerTrace (x j).2.1 d).countP (fun e => decide (s / 2 * P j ≤ (e.child.filling.1 : ℝ))) ≤ N := by
        rw [htr]; exact ((List.drop_sublist _ _).countP_le).trans (hN ca hca)
      obtain ⟨r, hr1, hr2⟩ := rank_lt (fun d : FanCaller (ST1.representative (x j).2.1.1.1) => d.disk.filling.1)
        ((callerTrace (x j).2.1 d).map (detachedCaller (x j).2.1 d) ++ (terminalCaller (x j).2.1 d).toList) (δ := s / 2 * P j) (N := N + 1) (by
          rw [List.countP_append, List.countP_map]
          have h2 : ((terminalCaller (x j).2.1 d).toList).length ≤ 1 := by cases terminalCaller (x j).2.1 d <;> simp
          refine Nat.add_le_add ((le_of_eq ?_).trans hcount) (List.countP_le_length.trans h2)
          refine List.countP_congr fun e _ => ?_
          simp only [Function.comp, P505.detachedCaller_disk])
        (List.mem_append_left _ (List.mem_map_of_mem hev)) (by rw [P505.detachedCaller_disk]; exact q4)
      exact ⟨r, hr1.le, d, _, h3', q3, by rw [← hsame ev hev]; exact hr2⟩)
    refine .inr (.inr ⟨b, ι, r, hb, (lim_sub g ?_ (((continuous_subtree [r]).tendsto _).comp (entry_lim h b ι))).symm⟩)
    filter_upwards [hq] with j ⟨d, d', q1, q2, q3⟩
    refine ⟨d', q2, ?_⟩
    simp only [Function.comp, q1, Option.map_some, Option.getD_some]
    exact child_tree q3 _ _
  · -- a named caller
    obtain ⟨b, hb, hD⟩ := pick (names c).finite_toSet hD
    obtain ⟨-, hab, -⟩ := hD.exists
    refine .inr (.inl ⟨b, hb, hab, ?_⟩)
    refine lim_sub g (Y := fun j => subtree (P873.child a k) (finitePrimary (x j) (P j) (pairAreaUnit (P j)))) ?_
      (((continuous_subtree _).tendsto _).comp ((tendsto_pi_nhds.2 g.node).mono_left V_le))
    filter_upwards [hD, along data, along (hf b hb)] with j ⟨_, h2⟩ ⟨ev, ca, _, _, _, _, q3, _⟩ h4
    exact ⟨_, h4.symm.trans (h2.trans q3), subtree_finitePrimary _ _ _ q3 _ _⟩

end CriticalFK.P1696
