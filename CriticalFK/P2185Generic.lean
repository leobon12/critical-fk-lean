import CriticalFK.P2185Law

/-! P2185, probability, part 2: `GenericAe` from `JumpLaw`, `NewLaw`, `Covered` (`generic_ae`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open S08 S07 I01 P598 P1645 P143 P1644 P2114 P2069
open P1153 (path tot)
open P2036 (nd)

/-- The target as a way. -/
theorem aim_way {p : S12.PrimaryNode} (hP : 0 < perimOf p) : ∃ m : ℤ, aimOf p = sourceOf p * perimOf p + sideVal (path p) .left 0 + m * perimOf p := by
  refine ⟨-⌊sourceOf p + sideOf p 0 0 / perimOf p⌋, ?_⟩
  unfold aimOf Int.fract
  have : sideOf p 0 0 / perimOf p * perimOf p = sideVal (path p) .left 0 := div_mul_cancel₀ _ hP.ne'
  push_cast
  rw [sub_mul, add_mul, this]; ring

/-- A landing below the start as a way. -/
theorem land_way {p : S12.PrimaryNode} (hP : 0 < perimOf p) {s : F14.Side} {H r : ℝ} (h : fall s (perimOf p) (aimOf p) r = H) :
    ∃ (m : ℤ) (f : Bool), r = sourceOf p * perimOf p + (if f then H - sideVal (path p) s 0 else -(H - sideVal (path p) s 0)) + m * perimOf p := by
  obtain ⟨m, hm⟩ := aim_way hP
  have h0 : perimOf p = sideVal (path p) .left 0 + sideVal (path p) .right 0 := rfl
  cases s
  · simp only [fall, fallLeft] at h
    split_ifs at h
    · exact ⟨m, false, by simp only [Bool.false_eq_true, ite_false]; linarith⟩
    · exact ⟨m + 1, false, by simp only [Bool.false_eq_true, ite_false]; push_cast; linarith⟩
  · simp only [fall, fallRight] at h
    split_ifs at h
    · exact ⟨m + 1, true, by simp only [ite_true]; push_cast; linarith⟩
    · exact ⟨m, true, by simp only [ite_true]; linarith⟩

theorem mem_ways {a : List ℕ} {N : Set (Up a × ℝ)} {u : Up a} {S S' L d r : ℝ} {m : ℤ} {f : Bool} (hL : u.2.2 = L) (hS : S' = 0 ∨ S' = S) (h : (u, r) ∈ N) (hr : r = S' * L + (if f then d else -d) + m * L) :
    ((u, S), d) ∈ Ways N := by
  subst hL
  rcases hS with rfl | rfl
  · exact ⟨m, false, f, by simpa [hr] using h⟩
  · exact ⟨m, true, f, by simpa [hr] using h⟩

/-- **No accidents**, from the three statements. -/
theorem generic_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : JumpLaw) (h2 : NewLaw) (h3 : Covered) : GenericAe := by
  intro κ Ω _ x hx he
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hprob : IsProbabilityMeasure x.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have hfit := P1860.fit_ae hT hF hx
  have hside := P2186.Gap3_of hT hF κ Ω x hx he
  have base : ∀ᵐ ω ∂x.primary.law, P2066.Facts (surfaceInput x ω) ∧ P1697.Typ x.primary ω ∧ (∀ b (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) b) → 0 < tot (path (nd (surfaceInput x ω) b)) t) ∧
      ∀ b, 0 < perimOf (nd (surfaceInput x ω) b) := by
    filter_upwards [hfit, hside] with ω a1 a2
    have F := P2066.facts_of a1.1
    have a3 : ∀ b (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) b) → 0 < tot (path (nd (surfaceInput x ω) b)) t := fun b t ht =>
      add_pos (a2.pos b _ .left t (F.node_at b) ht) (a2.pos b _ .right t (F.node_at b) ht)
    refine ⟨F, a1.2.typ, a3, fun b => ?_⟩
    obtain ⟨τ, h1, -⟩ := F.tree.kid b 0
    exact a3 b 0 (zero_le.trans_lt (F.tree.last b τ h1))
  -- one address
  have key : ∀ b : S12.Address, ∀ᵐ ω ∂x.primary.law, ∀ p, nodeAt (surfaceInput x ω) b = some p →
      (∀ s (τ u : ℝ≥0), (τ : ℝ≥0∞) < lifeOf p → J (sideVal (path p) s) τ → u < τ → ¬ Val (sideVal (path p) s) u (sideVal (path p) s τ)) ∧
      (∀ s (τ : ℝ≥0) r, (τ : ℝ≥0∞) < lifeOf p → J (sideVal (path p) s) τ → fall s (perimOf p) (aimOf p) r = sideVal (path p) s τ → ¬ Bad (surfaceInput x ω) b r) ∧
      ¬ Bad (surfaceInput x ω) b (aimOf p) ∧ (sourceOf p ≠ 0 → sourceOf p ∈ Ioo (0:ℝ) 1 ∧ ¬ Bad (surfaceInput x ω) b (srcOf p)) := by
    intro b
    obtain ⟨s, a, rfl⟩ : ∃ s a, S48.sideAddress s a = b := ⟨_, _, P661.sideAddress_sideOf b⟩
    obtain ⟨N, n1, n2, n3⟩ := h3 κ Ω x hx he s a
    obtain ⟨a1, a2, a3, a4, -⟩ := hC Ω x.primary hp hm s a
    -- what is above
    have u1 : ∀ᵐ u ∂x.primary.law.map (fun ω => above (x.primary.limit ω) s a), 0 < u.2.2 := by
      refine (ae_map_iff a1 (measurableSet_lt measurable_const measurable_snd.snd)).2 ?_
      filter_upwards [base] with ω ⟨F, _, _, h⟩
      change 0 < (x.primary.limit ω).perimeter _
      rw [P594.perimeter_eq]
      exact (h _).trans_eq (F.perim _)
    have u2 : ∀ᵐ u ∂x.primary.law.map (fun ω => above (x.primary.limit ω) s a), volume {t | (u, t) ∈ N} = 0 := by
      rw [Measure.prod_apply n1, lintegral_eq_zero_iff (measurable_measure_prodMk_left n1)] at n2
      exact n2
    have tr : ∀ {P : Up a → Prop}, (∀ᵐ u ∂x.primary.law.map (fun ω => above (x.primary.limit ω) s a), P u) →
        ∀ᵐ r ∂x.primary.law.map (fun ω => (above (x.primary.limit ω) s a, (x.primary.limit ω).sources (Encodable.encode (S48.sideAddress s a)))), P r.1 := fun {P} h => by
      refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (a1.prodMk a2)]
      exact h
    have b1 := lift hC hp hm s a (B := {y | y.2 ∈ {w : S12.SidePath | ∃ q : ℝ≥0 × ℝ≥0, ∃ s, 0 < tot w q.1 ∧ J (sideVal w s) q.1 ∧ q.2 < q.1 ∧ Val (sideVal w s) q.2 (sideVal w s q.1)}})
      (fun μ _ => (new_null (μ.map Prod.snd)).preimage ⟨measurable_snd, Measure.AbsolutelyContinuous.rfl⟩) (by
        filter_upwards [tr u1] with r hr
        filter_upwards [h2 _ hr] with v hv
        rintro ⟨q, s, k1, k2, k3, k4⟩
        exact hv s _ _ k1 k2 k3 k4)
    have b2 := lift hC hp hm s a (B := {y | ∃ τ : ℝ≥0, ∃ s, (y.1, sideVal y.2 s 0) ∈ Ways N ∨ (0 < tot y.2 τ ∧ J (sideVal y.2 s) τ ∧ (y.1, sideVal y.2 s τ - sideVal y.2 s 0) ∈ Ways N)})
      (fun μ _ => land_null (ways_meas n1) μ) (by
        filter_upwards [tr u1, tr u2] with r hr hr'
        filter_upwards [h1 _ hr {d | (r, d) ∈ Ways N} (measurable_prodMk_left (ways_meas n1)) (ways_zero hr')] with v hv
        rintro ⟨τ, s, k | ⟨k1, k2, k3⟩⟩
        · exact (hv s).1 k
        · exact (hv s).2 τ k1 k2 k3)
    have b3 : ∀ᵐ ω ∂x.primary.law, (above (x.primary.limit ω) s a, (x.primary.limit ω).sources (Encodable.encode (S48.sideAddress s a)) * (above (x.primary.limit ω) s a).2.2) ∉ N := by
      have m : MeasurableSet {q : Up a × ℝ | (q.1, q.2 * q.1.2.2) ∈ N} := (measurable_fst.prodMk (measurable_snd.mul measurable_fst.snd.snd)) n1
      have hs : IsFiniteMeasure seedLaw := by unfold seedLaw; infer_instance
      refine ae_of_ae_map (a1.prodMk a2) (p := fun q : Up a × ℝ => (q.1, q.2 * q.1.2.2) ∉ N) (a4.ae_le (ae_swap m.nullMeasurableSet ?_))
      filter_upwards [u1, u2] with u h4 h5
      refine ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ?_)
      have h6 : Measure.QuasiMeasurePreserving (fun t : ℝ => t * u.2.2) volume volume := by
        refine ⟨by fun_prop, ?_⟩
        rw [Real.map_volume_mul_right h4.ne']
        exact Measure.smul_absolutelyContinuous
      exact h6.preimage_null h5
    filter_upwards [base, n3, b1, b2, b3] with ω ⟨F, T, pos, per⟩ c0 c1 c2 c3 p hpn
    cases Option.some.inj ((F.node_at _).symm.trans hpn)
    set v := surfaceInput x ω with hv
    set b := S48.sideAddress s a with hb
    have hP := per b
    have hL : (above (x.primary.limit ω) s a).2.2 = perimOf (nd v b) := by
      change (x.primary.limit ω).perimeter _ = _
      rw [P594.perimeter_eq]; exact (F.perim _).symm
    have hS : sourceOf (nd v b) = 0 ∨ sourceOf (nd v b) = (x.primary.limit ω).sources (Encodable.encode b) := source_or T b
    refine ⟨fun s' τ u h4 h5 h6 h7 => c1 ⟨(τ,u), s', pos b τ h4, h5, h6, h7⟩, fun s' τ r h4 h5 h6 h7 => ?_, fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨m, f, e⟩ := land_way hP h6
      exact c2 ⟨τ, s', .inr ⟨pos b τ h4, h5, mem_ways hL hS (c0 r h7) e⟩⟩
    · obtain ⟨m, e⟩ := aim_way hP
      exact c2 ⟨0, .left, .inl (mem_ways (f := true) hL hS (c0 _ h4) e)⟩
    · have h5 := hS.resolve_left h4
      refine ⟨h5 ▸ (T.keyed b).seed, fun h6 => c3 ?_⟩
      rw [hL, ← h5]; exact c0 _ h6
  filter_upwards [ae_all_iff.2 key] with ω h
  exact ⟨fun b p s τ u h4 h5 h6 h7 => (h b p h4).1 s τ u h5 h6.ne' h7, fun b p s τ r h4 h5 h6 _ _ h7 => (h b p h4).2.1 s τ r h5 h6.ne' h7, fun b p h4 => (h b p h4).2.2.1, fun b p h4 => (h b p h4).2.2.2⟩

end CriticalFK.P2185
