import CriticalFK.P1694Side

/-! P1694: the limiting time of the stop, before the lifetime; it is the same in two runs with the same tree and the same axes. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode}

/-- After the stop the caller still goes on for a time of order one. -/
theorem tail_ev (K : Ctx c P x m t C i e s a v) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) a = some d ∧
    mosaicCaller (x j) e = some d ∧
    (stp c P x m e s j : ℝ) / F05.peelingTime (P j) + δ ≤ (callerTrace (x j).2.1 d).length / F05.peelingTime (P j) := by
  obtain ⟨δ, hδ, hlong⟩ := K.run.long
  obtain ⟨b, ι, hb, hent⟩ := term_spot (K.run.real 0) K.req
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hlong, K.spot] with j hl hj
  obtain ⟨d, hd, hlen⟩ := entry_long (K.run.big j) hδ (hl.2 b ι hb)
  rw [hent] at hd
  have hne : callerTrace (x j).2.1 d ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; linarith
  obtain ⟨ca, hc, h1, h2, -⟩ := entry_tail (Run.bit K.run j) hd hne
  refine ⟨ca, hj.symm.trans hc, hc, ?_⟩
  rw [h2, List.length_drop, Nat.cast_sub h1.le, sub_div] at hlen
  change (requestStep (x j) (P j) (reqs c) (m j) e s : ℝ) / _ + δ ≤ _
  linarith

theorem Ctx.good (K : Ctx c P x m t C i e s a v) : P1160.Good (P1311.start (t []), P1160.part v) := by
  have h := (K.run.fine.nice a).good
  have hpart : niceVal t a = (P1311.start (t []), P1160.part v) := by unfold niceVal; rw [K.node]; rfl
  rwa [hpart] at h

/-- **The limiting time of the stop.** -/
theorem stop_time (K : Ctx c P x m t C i e s a v) : ∃ θ : ℝ≥0, (θ : ℝ) < (life v).toReal ∧
    Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 θ) := by
  obtain ⟨H, g, -⟩ := K.run.base
  obtain ⟨δ, hδ, ht⟩ := tail_ev K
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  obtain ⟨-, hlen, -⟩ := node_parts (p := seqData P x t H) (ω := ()) g.scale K.node (g.node a) (g.life a v K.node)
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) := hlen
  have hle : ∀ᶠ j in atTop, (stp c P x m e s j : ℝ) / F05.peelingTime (P j) + δ ≤ ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j) := by
    filter_upwards [ht] with j ⟨d, h1, _, h2⟩
    rwa [show requestTrace (x j) a = callerTrace (x j).2.1 d by simp [requestTrace, h1]]
  have hin : ∀ᶠ j in (V : Filter ℕ), (stp c P x m e s j : ℝ) / F05.peelingTime (P j) ∈ Icc (0 : ℝ) ((life v).toReal + 1) := by
    filter_upwards [along hle, along (hT.eventually_gt_atTop 0), along (hlen.eventually_lt_const (lt_add_one _))] with j h1 h3 h4
    exact ⟨by positivity, by linarith⟩
  obtain ⟨σ, ⟨hσ0, -⟩, hσ⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) hin
  have hσ : Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 σ) := hσ
  have h5 : σ + δ ≤ (life v).toReal := le_of_tendsto_of_tendsto (hσ.add_const δ) (hlen.mono_left V_le) (along hle)
  exact ⟨⟨σ, hσ0⟩, show σ < _ by linarith, hσ⟩

theorem top_of {v : S12.PrimaryNode} {τ : ℝ≥0} (h : (τ : ℝ) < (life v).toReal) : τ ≤ P1374.top v := by
  rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]; linarith

/-- The child at a jump before or after the time of the stop. -/
theorem after_time (K : Ctx c P x m t C i e s a v) {θ : ℝ≥0}
    (hθ : Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 θ)) {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) {k : ℕ}
    (hk : P594.perimOf (t (P873.child a k)) = |G (path v) τ|) :
    (After c P x m e s a k → θ ≤ τ) ∧ (¬ After c P x m e s a k → τ ≤ θ) := by
  obtain ⟨H, g, hF⟩ := K.run.base
  obtain ⟨I, σ, h1, hA, hI⟩ := P1483.kid_step g hF K.node k
  have hI : Cuts x a k I := hI
  obtain rfl : σ = τ := K.run.fine.good.ties a v K.node σ τ h1 ((cuts_size g K.run.fine K.node hA hI).symm.trans hk)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  have hs : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) V (𝓝 σ) := (P1374.at_tendsto g K.node hA).mono_left V_le
  rcases after_or K k hI with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine ⟨fun _ => NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hθ hs ?_), fun h => absurd h2 h⟩
    filter_upwards [h3, along (hT.eventually_gt_atTop 0)] with j h4 h5
    exact div_le_div_of_nonneg_right (by exact_mod_cast h4) h5.le
  · refine ⟨fun h => absurd h h2, fun _ => NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hs hθ ?_)⟩
    filter_upwards [h3, along (hT.eventually_gt_atTop 0)] with j h4 h5
    exact div_le_div_of_nonneg_right (by exact_mod_cast h4.le) h5.le

/-- Each jump before the lifetime belongs to a child. -/
theorem kid_of (K : Ctx c P x m t C i e s a v) {τ : ℝ≥0} (h : (τ : ℝ) < (life v).toReal) (h0 : G (path v) τ ≠ 0) :
    ∃ k I, Cuts x a k I ∧ (∃ H : ∀ j, Placement (x j), P1374.At (seqData P x t H) () a v I τ) ∧ P594.perimOf (t (P873.child a k)) = |G (path v) τ| := by
  obtain ⟨H, g, hF⟩ := K.run.base
  obtain ⟨I, k, hA, hI⟩ := P1374.jump_kid g K.node (top_of h) h0
  exact ⟨k, I, hI, ⟨H, hA⟩, cuts_size g K.run.fine K.node hA hI⟩

end

section two
variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {θ θ' : ℝ≥0}

theorem time_le (K : Ctx c P x m t C i e s a v) (K' : Ctx c P' x' m' t C' i e s a v) (hC : C.1 = C'.1)
    (h : (θ : ℝ) < (life v).toReal) (hθ : Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 θ))
    (hθ' : Tendsto (fun j => (stp c P' x' m' e s j : ℝ) / F05.peelingTime (P' j)) V (𝓝 θ')) : θ ≤ θ' := by
  by_contra hlt
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := K.good.jumps (not_le.1 hlt) h.le
  obtain ⟨k, -, -, -, h4⟩ := kid_of K ((NNReal.coe_lt_coe.2 h2).trans h) h3
  by_cases hk : After c P x m e s a k
  · exact absurd ((after_time K hθ h3 h4).1 hk) (not_le.2 h2)
  · exact absurd ((after_time K' hθ' h3 h4).2 fun h => hk ((after_iff K K' hC k).2 h)) (not_le.2 h1)

/-- **The time of the stop is the same.** -/
theorem time_eq (K : Ctx c P x m t C i e s a v) (K' : Ctx c P' x' m' t C' i e s a v) (hC : C.1 = C'.1)
    (h : (θ : ℝ) < (life v).toReal) (h' : (θ' : ℝ) < (life v).toReal)
    (hθ : Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 θ))
    (hθ' : Tendsto (fun j => (stp c P' x' m' e s j : ℝ) / F05.peelingTime (P' j)) V (𝓝 θ')) : θ = θ' :=
  le_antisymm (time_le K K' hC h hθ hθ') (time_le K' K hC.symm h' hθ' hθ)

end two
end CriticalFK.P1694
#print axioms CriticalFK.P1694.time_eq
