import CriticalFK.P2142Places

/-! P2142: `P2046.Gap5`, the balls of a table are right. The stretches between listed births (`P2142Row`) and the places in the limit
(`P2142Places`) give the conditions of `at_near` (`P2142Finite`); the chart is uniformly continuous. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open I01 P1856 P2046 P2141
open P1295 (nodePerim)
open P1294 (RankedJump)

/-- The balls which are given stand in the table. -/
theorem at_ball {k : ℕ} {x : FiniteSample k} {h : Table} (n : ℕ) : ∀ {c a s B}, At x h n c a s B → ∃ r ∈ h, B ∈ r.2.2 := by
  induction n with
  | zero => intro c a s B hB; exact hB.elim
  | succ n ih =>
    rintro c a s B ⟨w, Bs, hr, ⟨hB, -⟩ | ⟨l, -, hB, -⟩ | ⟨i, w', Bs', l, z, e, s', -, -, -, -, -, hB⟩⟩
    · exact ⟨_, hr, List.mem_of_getElem? hB⟩
    · exact ⟨_, hr, List.mem_of_getElem? hB⟩
    · exact ih hB

/-- **The conditions for one row at one sample.** -/
theorem row_at (C : Case) (e : ℕ) (h : Table) {s : C.Ω × MosaicMarks} {N : ℕ} (F : Setting C s N) (hS : Shown h (Case.look C e s))
    (hz : ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → Sized (C.scene j s).real.sample.2.1 h d) {r : Row} (hr : r ∈ h) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → ∀ c, descendCaller (C.scene j s).real.sample.2.1 d r.1 = some c →
      RowClose (C.scene j s).real.sample.2.1 h r.1 r.2.2 c (C.x.primary.placement s.1 j) (zone C s) δ := by
  obtain ⟨a, wd, Bs⟩ := r
  dsimp only
  -- the node of the row
  obtain ⟨w, hw⟩ : ∃ w, (C.L.cut C.c s).2.2 (some C.b) e a = .inr w := by
    have h1 := hS.nodes _ hr
    have h2 : nodePerim ((Case.look C e s).2.1 a) = nodePerim ((C.L.cut C.c s).2.2 (some C.b) e a) := perim_normal _ _ _
    dsimp only at h1
    rw [h2] at h1
    cases hT : (C.L.cut C.c s).2.2 (some C.b) e a with
    | inl u => rw [hT] at h1; exact absurd h1 (lt_irrefl _)
    | inr w => exact ⟨w, rfl⟩
  have hpath : pathOf ((Case.look C e s).2.1 a) = P1153.path w ∧ lifeOf ((Case.look C e s).2.1 a) = P1153.life w := by
    change pathOf (normalTree _ ((C.L.cut C.c s).2.2 (some C.b) e) a) = _ ∧ lifeOf (normalTree _ ((C.L.cut C.c s).2.2 (some C.b) e) a) = _
    unfold normalTree
    rw [hw]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  obtain ⟨l, v, f, θ, κ, I, τ, T⟩ := seat F.line F.run F.proper F.route (some C.b) e a hw
  -- order of the births
  have before : ∀ i r, Before (Case.look C e s).2.1 a i r ↔ τ i < τ r := fun i r => by
    have h1 := T.late i
    have h2 := T.late r
    unfold Before
    rw [hpath.1, hpath.2]
    constructor
    · rintro ⟨q, q', h3, h4, h5⟩
      rw [h4.time_unique (T.rank i), h5.time_unique (T.rank r)] at h3
      exact (tsub_lt_tsub_iff_right h1.le).1 h3
    · intro h3
      exact ⟨_, _, (tsub_lt_tsub_iff_right h1.le).2 h3, T.rank i, T.rank r⟩
  have hU : Kids (fun j => C.x.primary.finite (j + N) s.1) (fun j => C.x.primary.placement s.1 (j + N)) l κ τ {i | Listed h a i} (ballSet (zone C s) Bs) := by
    intro r hrL ε hε
    cases hB : Bs[{i | i ∈ {i | Listed h a i} ∧ τ i < τ r}.ncard]? with
    | none =>
      exact .of_forall fun j d _ y _ => ⟨_, fun B hB' => absurd (hB.symm.trans hB') (by simp), by rw [dist_self]; exact hε⟩
    | some B =>
      have hW : P2046.Within ((Case.look C e s).2.2 (a ++ [r])) B := by
        refine hS.inside _ hr r B hrL ?_
        have hset : {i | Listed h a i ∧ Before (Case.look C e s).2.1 a i r} = {i | i ∈ {i | Listed h a i} ∧ τ i < τ r} := by
          ext i; exact and_congr_right fun _ => before i r
        dsimp only
        rw [hset]; exact hB
      filter_upwards [T.spot, T.kid r, (P1471.shift_ev N).2 (places_near C e s hW hε)] with j ⟨d', ca, z, a1, _⟩ a2 a3 d hd y hy
      obtain ⟨d0, a4, a5⟩ := Option.bind_eq_some_iff.1 a1
      obtain ⟨e', a6, a7⟩ := a2 d' a1
      cases a7.symm.trans hd
      obtain ⟨p, hp, hp'⟩ := a3 d0 d a4 ((P910.descend_snoc _ a5 r).trans a6) y hy
      exact ⟨p, fun B' hB' => by cases hB.symm.trans hB'; exact hp, hp'⟩
  refine (P1471.shift_ev N).1 ?_
  filter_upwards [row_close F.line F.fine T h a Bs hU hδ, (P1471.shift_ev N).2 hz] with j b1 b2 d hd c hc
  exact b1 d c hc (Option.bind_eq_some_iff.2 ⟨d, hd, hc⟩) (b2 d hd)

/-- **`P2046.Gap5`: the balls are right.** -/
theorem Gap5_of : CriticalFK.P2046.Gap5 := by
  intro hB C e h
  filter_upwards [sized_ae hB C e h, setting_ae hB C] with s hsize ⟨N, F⟩ hS
  have hz := hsize hS
  -- a radius for all balls
  obtain ⟨ρ, hρ, hρB⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, ρ ≤ (B.2.2 : ℝ) := by
    let R : Finset ℝ := (h.flatMap fun r => r.2.2.map fun B => (B.2.2 : ℝ)).toFinset
    have hR : ∀ r ∈ h, ∀ B ∈ r.2.2, (B.2.2 : ℝ) ∈ R := fun r hr B hB => by
      simp only [R, List.mem_toFinset, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, B, hB, rfl⟩
    rcases R.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun r hr B hB => absurd (hR r hr B hB) (by rw [h0]; simp)⟩
    · refine ⟨R.min' hne, ?_, fun r hr B hB => R.min'_le _ (hR r hr B hB)⟩
      have h1 := R.min'_mem hne
      simp only [R, List.mem_toFinset, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨r, hr, B, hB, h2⟩ := h1
      rw [← h2]
      exact_mod_cast (hS.balls r hr).2 B hB
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (chart C s).continuous) ρ hρ
  -- depth of the table
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ r ∈ h, r.1.length ≤ D :=
    ⟨(h.map fun r => r.1.length).sum, fun r hr => List.single_le_sum (by simp) _ (List.mem_map_of_mem hr)⟩
  obtain ⟨η, hη, hηD⟩ : ∃ η : ℝ, 0 < η ∧ 6 * η * D + 3 * η ≤ δ / 2 := by
    refine ⟨δ / (2 * (6 * D + 3)), by positivity, le_of_eq ?_⟩
    field_simp
  have hrows : ∀ᶠ j in atTop, ∀ r ∈ h, ∀ d, entryOf (C.scene j s) e = some d → ∀ c, descendCaller (C.scene j s).real.sample.2.1 d r.1 = some c →
      RowClose (C.scene j s).real.sample.2.1 h r.1 r.2.2 c (C.x.primary.placement s.1 j) (zone C s) (δ / 2) :=
    (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => row_at C e h F hS hz hr (half_pos hδ)
  have hflags := (P1471.shift_ev (Q := fun j => ∀ t q q', dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q))
    (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q')) < η) N).1 (F.fine.flags η hη)
  filter_upwards [hz, hrows, hflags] with j a1 a2 a3 d hd t B ⟨n, hn⟩
  have R := ready_of hS.once (fun r hr => (hS.balls r hr).1) (a1 d hd)
  have key := at_near R hη.le (close_of fun r hr c hc => a2 r hr d hd c hc) a3 hD n [] d rfl (.inl t) B hn
  obtain ⟨r, hr, hBr⟩ := at_ball n hn
  have hBρ := hρB r hr B hBr
  -- a point of the side
  obtain ⟨p0, hp0⟩ : ∃ p0 : ST1.Triangle, ST1.flagInclusion _ t p0 ∈ tutteSideTrace (ST1.representative (C.scene j s).real.sample.2.1.1.1) (.inl t) := by
    obtain ⟨p0, hp0⟩ : ∃ p0 : ST1.Triangle, ST1.barycentric p0 1 = 0 :=
      ⟨ST1.triangleCorner 0, by simp [ST1.barycentric, ST1.triangleCorner]⟩
    exact ⟨p0, p0, hp0, rfl⟩
  obtain ⟨q, hq, hq'⟩ := key _ hp0
  have near : ∀ u p, S03.triangleOf (ST1.representative (C.scene j s).real.sample.2.1.1.1) u = S03.triangleOf _ t →
      C.drawing j s.1 (ST1.flagInclusion _ u p) ∈ Metric.closedBall (rationalCenter B) (2 * B.2.2) := by
    intro u p hu
    have g0 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) q < δ / 2 + 6 * η * D := by
      have : (D - ([] : S12.Address).length : ℕ) = D := by simp
      rw [this] at hq'
      exact hq'
    have g1 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) < 3 * η := tri_near (ST1.representative (C.scene j s).real.sample.2.1.1.1) (f := C.x.primary.placement s.1 j) a3 (p := p) (q := p0) hu
    have g2 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) q < δ := by
      have := dist_triangle (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) q
      linarith
    have g3 := hcont g2
    have g4 : dist (chart C s q) (rationalCenter B) ≤ B.2.2 := hq
    rw [Metric.mem_closedBall]
    change dist (chart C s (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p))) _ ≤ _
    have := dist_triangle (chart C s (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p))) (chart C s q) (rationalCenter B)
    linarith
  rintro _ (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
  · exact near t p rfl
  · exact near _ p (P872.triangle_seam _)

end CriticalFK.P2142
#check (CriticalFK.P2142.Gap5_of : CriticalFK.P2046.Gap5)
#print axioms CriticalFK.P2142.Gap5_of
