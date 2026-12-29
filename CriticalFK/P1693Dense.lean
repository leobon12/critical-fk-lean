import CriticalFK.P1693Own

/-! P1693: a sweep of positive limiting duration owns infinitely many disks of the limit tree. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159 P594

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

theorem sweepRank_lt {q : MosaicRequests} {i : ℕ} {r} (hr : q[i]? = some r) (h : r.isSweep = true) :
    sweepRank q i < (q.filter MosaicRequest.isSweep).length :=
  (List.getElem?_eq_some_iff.1 (filter_rank MosaicRequest.isSweep q i hr h)).1

theorem state_le {x : PalmSample} {n : S12.Address} {j : ℕ} (h : (mosaicState x n j).isSome) : j ≤ (mosaicTrace x n).length := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.1 hz
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)] at h1
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 h1
    have h2 := (List.getElem?_eq_some_iff.1 he).1
    have h3 : mosaicTrace x n = callerTrace x.2.1 c := by simp only [mosaicTrace, hc, Option.map_some, Option.getD_some]
    rw [h3]; omega

section sweep
variable {i : ℕ} {n a : S12.Address} {y z : MosaicTime} {v : S12.PrimaryNode} {w : S12.SidePath}

/-- The duration of the sweep at one sample. -/
theorem elapsed_eq (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z)) (j : ℕ) :
    (finiteScales c (x j) (P j) (m j)).2.1 (sweepRank (mosaicRequests c.key.requests) i) =
      ((lo c P x m n z j - lo c P x m n y j : ℕ) : ℝ) / F05.peelingTime (P j) := by
  have hs : sweepRank (mosaicRequests c.key.requests) i < c.key.schema.sweeps := sweepRank_lt hr rfl
  have h1 : (finiteScales c (x j) (P j) (m j)).2.1 (sweepRank (mosaicRequests c.key.requests) i) =
      (((((pieceWithSweep (finiteMosaicPieces (x j) (P j) c.key.requests (m j)) (sweepRank (mosaicRequests c.key.requests) i)).map
        (fun p => p.last - p.first)).getD 0 : ℕ)) : ℝ) / F05.peelingTime (P j) := by
    simp only [finiteScales, dif_pos hs]; rfl
  rw [h1, sweep_piece hr rfl]
  rfl

theorem dense_infinite {v : S12.PrimaryNode} {r : ℝ} (hN : P1160.Good (r, P1160.part v)) {σ₁ σ₂ : ℝ≥0} (h : σ₁ < σ₂)
    (h2 : (σ₂ : ℝ) ≤ (life v).toReal) : {τ | (σ₁ < τ ∧ τ < σ₂) ∧ G (path v) τ ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨τ, ⟨h3, h4⟩, h5⟩ := hN.jumps h h2
  obtain ⟨μ, hμ, hmin⟩ := Set.exists_min_image _ id hfin ⟨τ, ⟨h3, h4⟩, h5⟩
  obtain ⟨σ, ⟨h6, h7⟩, h8⟩ := hN.jumps hμ.1.1 ((NNReal.coe_le_coe.2 hμ.1.2.le).trans h2)
  exact absurd (hmin σ ⟨⟨h6, h7.trans hμ.1.2⟩, h8⟩) (not_le.2 h7)

/-- **A sweep owns infinitely many disks.** -/
theorem own_infinite (hT : TreeGood t) (hN : P1159.Nice (P560.niceVal t a)) (hS : Seq P x t) (g : P1374.Base (seqData P x t H) ())
    (hR : ∀ j, c.Realized (x j) (P j) (m j)) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z))
    (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a)
    (hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 w))
    {δ : ℝ} (hδ : 0 < δ) (hL : ∀ᶠ j in atTop, δ ≤ (finiteScales c (x j) (P j) (m j)).2.1 (sweepRank (mosaicRequests c.key.requests) i)) :
    (Own t w).Infinite := by
  have hG : P1160.Good (P1311.start (t []), P1160.part v) := by
    have h1 := hN.good
    unfold P560.niceVal at h1
    rw [ha] at h1
    exact h1
  have hTT := P1153.T_atTop (p := seqData P x t H) g.scale
  change Tendsto (fun j => F05.peelingTime (P j)) atTop atTop at hTT
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) :=
    (node_parts (p := seqData P x t H) (ω := ()) g.scale ha (hS.node a) (g.life a v ha)).2.1
  have hz : ∀ᶠ j in atTop, lo c P x m n z j ≤ (requestTrace (x j) a).length := by
    filter_upwards [hf] with j hj
    rw [← P1374.trace_same hj]
    exact state_le (valid_at hR hr j).2.2.1
  -- a limit of the beginnings
  obtain ⟨σ₁, hσ₁, φ, hφ, hlim⟩ : ∃ σ₁ ∈ Icc (0 : ℝ) ((life v).toReal + 1), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((fun j => (lo c P x m n y j : ℝ) / F05.peelingTime (P j)) ∘ φ) atTop (𝓝 σ₁) := by
    refine isCompact_Icc.tendsto_subseq' (Eventually.frequently ?_)
    filter_upwards [hz, hL, hTT.eventually_gt_atTop 0, hlen.eventually_le_const (show (life v).toReal < (life v).toReal + 1 by linarith)]
      with j h1 h2 h3 h4
    rw [elapsed_eq hr] at h2
    have h5 : 0 < lo c P x m n z j - lo c P x m n y j := by
      by_contra h5
      rw [Nat.eq_zero_of_not_pos h5] at h2; simp at h2; linarith
    refine ⟨by positivity, le_trans ?_ h4⟩
    gcongr
    omega
  have hz' : ∀ᶠ j in atTop, (lo c P x m n y j : ℝ) / F05.peelingTime (P j) + δ ≤ (lo c P x m n z j : ℝ) / F05.peelingTime (P j) := by
    filter_upwards [hL, hTT.eventually_gt_atTop 0] with j h2 h3
    rw [elapsed_eq hr] at h2
    have h5 : lo c P x m n y j ≤ lo c P x m n z j := by
      by_contra h5
      rw [Nat.sub_eq_zero_of_le (by omega)] at h2; simp at h2; linarith
    rw [Nat.cast_sub h5, sub_div] at h2
    linarith
  have hend : σ₁ + δ ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (hlim.add_const δ) (hlen.comp hφ.tendsto_atTop) ?_
    filter_upwards [hφ.tendsto_atTop.eventually hz', hφ.tendsto_atTop.eventually hz, hφ.tendsto_atTop.eventually (hTT.eventually_gt_atTop 0)]
      with j h1 h2 h3
    refine h1.trans ?_
    simp only [Function.comp]
    gcongr
  set τ₁ : ℝ≥0 := ⟨σ₁, hσ₁.1⟩
  set τ₂ : ℝ≥0 := ⟨σ₁ + δ, by linarith [hσ₁.1]⟩
  have hinf := dense_infinite hG (σ₁ := τ₁) (σ₂ := τ₂) (NNReal.coe_lt_coe.1 (by change σ₁ < σ₁ + δ; linarith)) hend
  -- the child at each jump
  have hkid : ∀ τ, ∃ k : ℕ, (τ₁ < τ ∧ τ < τ₂) ∧ G (path v) τ ≠ 0 → perimOf (t (P873.child a k)) = |G (path v) τ| ∧
      ∃ θ, |G w θ| = |G (path v) τ| := by
    intro τ
    by_cases h : (τ₁ < τ ∧ τ < τ₂) ∧ G (path v) τ ≠ 0
    swap
    · exact ⟨0, fun h' => absurd h' h⟩
    obtain ⟨⟨h1, h2⟩, h0⟩ := h
    have h1' : σ₁ < τ := h1
    have h2' : (τ : ℝ) < σ₁ + δ := h2
    have htop : τ ≤ P1374.top v := by
      rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]
      linarith
    obtain ⟨I, k, q1, q2, q3⟩ := kid_at hT hS g ha htop h0
    refine ⟨k, fun _ => ⟨q3, ?_⟩⟩
    rcases window_iff hT g hr ha hf hW h0 q1 (q2.mono fun j ⟨e, _, h, _⟩ => ⟨e, h⟩) with h3 | ⟨-, h3⟩
    · exact h3.1
    have h4 : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (τ : ℝ)) := P1374.at_tendsto g ha q1
    obtain ⟨μ, hμ1, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < τ - σ₁ ∧ μ < σ₁ + δ - τ :=
      ⟨min (τ - σ₁) (σ₁ + δ - τ) / 2, by have : 0 < min ((τ : ℝ) - σ₁) (σ₁ + δ - τ) := lt_min (by linarith) (by linarith)
                                         linarith,
        by have := min_le_left ((τ : ℝ) - σ₁) (σ₁ + δ - τ); linarith,
        by have := min_le_right ((τ : ℝ) - σ₁) (σ₁ + δ - τ); linarith⟩
    obtain ⟨j, r1, r2, r3, r4, r5⟩ := ((hφ.tendsto_atTop.eventually h3).and ((hφ.tendsto_atTop.eventually hz').and
      ((hφ.tendsto_atTop.eventually (hTT.eventually_gt_atTop 0)).and
        ((Tendsto.eventually_lt hlim (h4.comp hφ.tendsto_atTop) h1').and
          ((Tendsto.eventually_lt (h4.comp hφ.tendsto_atTop) (hlim.add_const δ) h2')))))).exists
    refine absurd ⟨?_, ?_⟩ r1
    · have := (div_lt_div_iff_of_pos_right r3).1 r4
      exact_mod_cast this.le
    · have := (div_lt_div_iff_of_pos_right r3).1 (r5.trans_le r2)
      exact_mod_cast this
  choose k hk using hkid
  refine Set.infinite_of_injOn_mapsTo (f := fun τ => P873.child a (k τ)) (fun τ hτ τ' hτ' h => ?_) (fun τ hτ => ?_) hinf
  · refine hT.ties a v ha τ τ' hτ.2 ?_
    rw [← (hk τ hτ).1, ← (hk τ' hτ').1]
    exact congrArg (fun l => perimOf (t l)) h
  · obtain ⟨h1, θ, h2⟩ := hk τ hτ
    exact ⟨⟨a, _, rfl⟩, θ, h2.trans h1.symm⟩

end sweep
end CriticalFK.P1693
#print axioms CriticalFK.P1693.own_infinite
