import CriticalFK.P2185Plan
import CriticalFK.P1674Limit
import CriticalFK.P2233Place

/-! P2233: **`P2185.Gap5`** (`Olds`: old slots stay). One sample: a slot of the side s at the state I j, which stands below the least length of the side since the start, is a slot of the first frame at the same height (`P1649.On.old`); the least length divided by the
scale converges to `lowLim` (`P1674.win_limit`). Its place on the rim is near r by `place_of`, `land_sign`, `near_place` (P2233Place). Samples: `P1860.fit_ae`, `P1644.set3_ae`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2233
open I01 S08 P598 P2067 P1645 P2114 P2069 P965 P1649
open P1153 (path tot G)
open P2036 (nd)
open P1644 (num)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **`Olds` at one sample.** -/
theorem olds_of (S : P1860.Fit x ω) (T : P1697.Typ x.primary ω) (hF : ∀ a v, (x.primary.limit ω).tree a = .inr v → P1644.Fine (P1644.side (path v), P1153.life v)) : P2185.Olds x ω := by
  intro b p n s τ L r q hp hn hq hr hra hH I hI ε hε
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  obtain rfl : nd (surfaceInput x ω) b = p := Option.some.inj ((F.node_at b).symm.trans hp)
  set p := nd (surfaceInput x ω) b with hpd
  have hv : (x.primary.limit ω).tree b = .inr p := F.tree.node b
  have hP : 0 < perimOf p := hr.1.trans hr.2
  obtain ⟨h1, h2, -⟩ := P2185.alive_of hp hn
  have h0 := (F.jump_of hn.1).1
  obtain ⟨δ₀, hδ₀, hq⟩ := hq ε hε
  obtain ⟨A, hA⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests b
  set H := fall s (perimOf p) (aimOf p) r with hHd
  obtain ⟨m, hm⟩ := land_sign hP s r
  have hσ : |((sg s : ℤ) : ℝ)| = 1 := by cases s <;> simp [sg]
  obtain ⟨η, hη, near⟩ := near_place hσ hm hr.1 hr.2 hδ₀
  -- the window from the start to the jump
  have f0 : P1674.Fit x.primary ω b p (fun _ => 0) origin :=
    ⟨⟨.inl ⟨P1153.G_zero _, fun j => by simp [origin]⟩, zero_le.trans_lt h2, fun _ h => absurd h (lt_irrefl _)⟩, fun _ => rfl, fun h => absurd (P1153.G_zero _) h⟩
  have f1 : P1674.Fit x.primary ω b p I (τ,false) :=
    ⟨⟨P1644.at_here h0 hI, h2, fun h => absurd h h0⟩, fun h => absurd h h0, fun _ => ⟨I, hI, .of_forall fun j => by simp⟩⟩
  have low := P1674.win_limit g hv (hF b p hv) f0 f1 (.of_forall fun _ => Nat.zero_le _) s
  set c := lowLim (path p) s origin (τ,false) with hc
  -- limits at the start
  have lside : Tendsto (fun j => (P1644.len x.primary ω b j 0 (num s) : ℝ) / x.primary.scale j) atTop (𝓝 (sideVal (path p) s 0)) := by
    rw [P1674.side_eq]
    exact P1644.lim_flat g hv (hF b p hv) (zero_le.trans_lt h2) (P1153.G_zero _) le_rfl (i := fun _ => 0) (by simp) (num s)
  have lrim : Tendsto (fun j => (P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j) atTop (𝓝 (perimOf p)) := by
    have : perimOf p = (x.primary.limit ω).perimeter b := by rw [P594.perimeter_eq, hv]; rfl
    rw [this]
    exact P874.length_limit g.scale hv (g.node b) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  have lsrc : Tendsto (fun j => P560.sourceOf (P1697.tr x.primary ω j b)) atTop (𝓝 (sourceOf p)) := by
    have := P1697.source_lim' T b
    rw [hv] at this; exact this
  have lsrc' := lsrc.mul lrim
  refine ⟨min η ((c - H) / 2), lt_min hη (by linarith), ?_⟩
  filter_upwards [hq, hA, P1697.data_ev T b, (P872.present_ae (g.node b)).2 _ hv (P1160.node_good S.sam.fine.good hv).life_pos, g.scale.eventually_gt_atTop 0,
    low.eventually_const_lt (show (H + c) / 2 < c by linarith), lside.eventually (Metric.ball_mem_nhds _ hη), lrim.eventually (Metric.ball_mem_nhds _ hη),
    lsrc'.eventually (Metric.ball_mem_nhds _ (half_pos hη)), g.scale.eventually_gt_atTop (2 / η)]
    with j q1 q2 ⟨d, d1, d2, d3, _, d5, d6⟩ ⟨d', d1', q3⟩ hs q4 q5 q6 q7 q8 z hz g₀ v hgv hg
  cases d1.symm.trans d1'
  have hc' : mosaicCaller (x.primary.finite j ω) A = some d := q2.trans d1
  have hz' : mosaicState (x.primary.finite j ω) A (I j) = some z := (P873.state_same q2 _).trans hz
  have al : Alive (x.primary.finite j ω) A := ⟨⟨d, hc'⟩, by rw [P1374.trace_same q2]; simpa [requestTrace, d1] using q3⟩
  obtain ⟨R, T', S', F'⟩ := start_of al caller_valid
  -- the slot is there from the start
  have a1 : (g₀ : ℝ) / x.primary.scale j < (H + c) / 2 := by have := (abs_lt.1 (hg.trans_le (min_le_right _ _))).2; linarith
  have a2 : g₀ < P965.low (x.primary.finite j ω) A 0 (I j) s := by
    rw [P1644.low_mn (f := fun _ => 0) (f' := I) hc' q2 (P1374.state_length (by rw [hz']; rfl)) s]
    have := (div_lt_div_iff_of_pos_right hs).1 (a1.trans q4)
    exact_mod_cast this
  have a3 : On (x.primary.finite j ω) A 0 s g₀ v := ((On.old al (Nat.zero_le _) (state_some al (Nat.zero_le _)) ⟨z, hz', hgv⟩).2 a2)
  -- its place on the rim
  obtain ⟨i, k, b1, b2, b3⟩ := place_of F' a3
  obtain ⟨d'', b4, b5⟩ := b1
  cases hc'.symm.trans b4
  refine q1 d d1 i v b5 ?_
  have eR : (R : ℝ) = P594.diskPerimeter b (x.primary.finite j ω) := by
    have : (R : ℤ) = d.disk.filling.1 := F'.rim_eq.symm.trans (P1645.rimLen_eq hc')
    have h : R = d.disk.filling.1 := by exact_mod_cast this
    rw [h]; simp [P594.diskPerimeter, d1]
  have eF : (P594.diskPerimeter b (x.primary.finite j ω) : ℝ) = d.disk.filling.1 := by simp [P594.diskPerimeter, d1]
  have eS : S' = d.sourceIndex := by exact_mod_cast F'.src_eq.symm.trans (P1645.sourceAt_eq hc')
  have el : sideLen (x.primary.finite j ω) A 0 s = P1644.len x.primary ω b j 0 (num s) := P1644.sideLen_eq hc' q2 (Nat.zero_le _) s
  rw [Real.dist_eq] at q5 q6 q7
  have b6 : (i : ℝ) = S' + (sg s : ℝ) * ((g₀ : ℝ) - P1644.len x.primary ω b j 0 (num s)) + k * R := by rw [← el]; exact_mod_cast b3
  refine near (S' / x.primary.scale j) _ _ (g₀ / x.primary.scale j) (i / x.primary.scale j) k ?_ q5 q6 (hg.trans_le (min_le_left _ _)) ?_ (by positivity) ?_
  · have c1 : |(S' : ℝ) / x.primary.scale j - P560.sourceOf (P1697.tr x.primary ω j b) * ((P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j)| < η / 2 := by
      rw [eF, eS, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
      rw [div_lt_iff₀ hη] at q8
      linarith
    have := abs_sub_le ((S' : ℝ) / x.primary.scale j) (P560.sourceOf (P1697.tr x.primary ω j b) * ((P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j)) (sourceOf p * perimOf p)
    linarith
  · rw [b6, eR]; ring
  · rw [← eR]; exact div_lt_div_of_pos_right (by exact_mod_cast b2) hs

/-- The paths of almost every sample are fine. -/
theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ a v, (x.primary.limit ω).tree a = .inr v → P1644.Fine (P1644.side (path v), P1153.life v) := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have := P599.Cut.markLaw_sfinite
  have hM : (ae mosaicMarkLaw).NeBot := by
    have := P657.seeds_probability
    refine ae_neBot.2 fun h => ?_
    have h0 : mosaicMarkLaw univ = 0 := by rw [h]; rfl
    unfold mosaicMarkLaw at h0
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.count_eq_zero_iff] at h0
    exact univ_nonempty.ne_empty h0
  filter_upwards [Measure.ae_ae_of_ae_prod (P1644.set3_ae h1 h3 hp hm)] with ω h
  exact h.exists.choose_spec.fine

/-- **`P2185.Gap5`.** -/
theorem Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap5 := by
  intro κ Ω _ x hx _
  filter_upwards [P1860.fit_ae hT hF hx, fine_ae hT hF hx] with ω h1 h2
  exact olds_of h1.1 h1.2.typ h2

end CriticalFK.P2233
#print axioms CriticalFK.P2233.Gap5_of
