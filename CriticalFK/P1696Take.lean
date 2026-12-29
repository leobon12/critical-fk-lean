import CriticalFK.P1696Tree

/-! P1696: each given tree with positive perimeter is a subtree of the limit tree of the run. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- Large children of the caller of one request stand at a fixed address. -/
theorem settle (h : Run c P x m t C) {i : ℕ} {r} (hr : (reqs c)[i]? = some r) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → S12.PrimaryInput} {X : S12.PrimaryInput} (hY : Tendsto Y V (𝓝 X))
    (hd : ∀ᶠ j in (V : Filter ℕ), ∃ ca d, mosaicCaller (x j) r.address = some ca ∧ d ∈ callerChildren (x j).2.1 ca ∧
      η * P j ≤ d.disk.filling.1 ∧ Y j = callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))) : ∃ l, X = subtree l t := by
  obtain ⟨H, g, -⟩ := h.base
  obtain ⟨a, v, hv, hf⟩ := follow_at g h.real hr
  obtain ⟨B, hB⟩ := kids_bounded g hv hη
  obtain ⟨k, -, hk⟩ := pick_le (N := B) (q := fun k j => ∃ d, finiteCaller (x j) (P873.child a k) = some d ∧
      Y j = callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))) (by
    filter_upwards [hd, along hf, along hB] with j ⟨ca, d, h1, h2, h3, h4⟩ hj hB
    obtain ⟨k, hk, h5⟩ := hB ca d (hj ▸ h1) h2 h3
    exact ⟨k, hk, d, h5, h4⟩)
  exact ⟨_, lim_sub g hk hY⟩

/-- **Each given tree is a subtree of the limit tree.** -/
theorem take (h : Run c P x m t C) {e : S12.Address} {T : S12.Address → S12.PrimaryInput} (hT : ∀ g ∈ names c, P594.Above e g → ∃ l, T g = subtree l t)
    {X : S12.PrimaryInput} (hX : Given c C e T X) (hs : 0 < P594.perimOf (X [])) : ∃ l, X = subtree l t := by
  rcases hX with ⟨b, ι, hb, rfl⟩ | ⟨g, hg, hab, rfl⟩ | ⟨b, ι, r, hb, rfl⟩
  · have hY := entry_lim h b ι
    obtain ⟨η, hη, hbig⟩ := root_big h.big hY hs
    obtain ⟨i, hi, hd⟩ := pick (finite_Iio (reqs c).length) (q := fun i j => ∃ (n : S12.Address) (s u : MosaicTime) (ca : _) (d : _),
        (reqs c)[i]? = some (.sweep n s u) ∧ mosaicCaller (x j) n = some ca ∧ d ∈ callerChildren (x j).2.1 ca ∧
        cutEntry c (x j) (P j) (m j) b ι = some d ∧ η * P j ≤ d.disk.filling.1) (by
      filter_upwards [hbig] with j ⟨d, h1, h2⟩
      obtain ⟨i, n, s, u, ca, hr, hc, hm⟩ := sweep_read hb h1
      exact ⟨i, (List.getElem?_eq_some_iff.1 hr).1, n, s, u, ca, d, hr, hc, hm, h1, h2⟩)
    obtain ⟨j₀, n, s, u, -, -, hr, -⟩ := hd.exists
    refine settle h hr hη hY ?_
    filter_upwards [hd] with j ⟨n', s', u', ca, d, hr', hc, hm, h1, h2⟩
    cases hr.symm.trans hr'
    exact ⟨ca, d, hc, hm, h2, by rw [h1]; rfl⟩
  · exact hT g hg hab
  · have hY := ((continuous_subtree [r]).tendsto _).comp (entry_lim h b ι)
    obtain ⟨i, n, s, hr, hent⟩ := term_read (h.real 0) hb
    have hY' : Tendsto (fun j => ((((cutEntry c (x j) (P j) (m j) b ι).bind fun d => (callerChildren (x j).2.1 d)[r]?)).map
        fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) V (𝓝 (subtree [r] (C.2.2 b ι))) := by
      refine hY.congr fun j => ?_
      simp only [Function.comp]
      cases cutEntry c (x j) (P j) (m j) b ι with
      | none => exact subtree_empty r
      | some d =>
        simp only [Option.map_some, Option.getD_some, Option.bind_some]
        cases hk : (callerChildren (x j).2.1 d)[r]? with
        | some b => exact child_tree hk _ _
        | none =>
          funext l
          have h1 : descendCaller (x j).2.1 d ([r] ++ l) = none := by
            simp only [List.singleton_append, descendCaller, hk, Option.bind_none]
          simp only [subtree, below, List.cons_ne_nil, ite_false, callerTree, h1]
          rfl
    obtain ⟨η, hη, hbig⟩ := root_big h.big hY' hs
    obtain ⟨δ, hδ, hlong⟩ := h.long
    refine settle h hr hη hY' ?_
    filter_upwards [hbig, along hlong] with j ⟨d', h1, h2⟩ hl
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨d₁, h5, hlen⟩ := entry_long (h.big j) hδ (hl.2 b ι hb)
    cases h3.symm.trans h5
    rw [hent] at h3
    have hne : callerTrace (x j).2.1 d ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen; linarith
    obtain ⟨ca, hc, -, -, -, hsub⟩ := entry_tail (Run.bit h j) h3 hne
    exact ⟨ca, d', hc, hsub d' (List.mem_of_getElem? h4), h2, by rw [h1]; rfl⟩

end CriticalFK.P1696
