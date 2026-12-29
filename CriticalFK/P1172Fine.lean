import CriticalFK.P1172Points

/-! P1172, the points of a caller: exactness and place of all callers of a capped disk, what one step takes off, and `points : FineCoupled DartFine
→ FineCoupled AllFine`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 S08 P656 P660 P70

section callers
variable {k : ℕ} {x : FiniteSample k}

/-- The disk is exact and lies in the set of sides `R`. -/
def InSides (R : Set (TutteSide (ST1.representative x.1.1))) (C : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  P872.Exact C ∧ range C.dart ⊆ R

variable {R : Set (TutteSide (ST1.representative x.1.1))} {c : FanCaller (ST1.representative x.1.1)}

theorem state_event (hc : InSides R c.disk) {l : ℕ} {z e} (hz : stateOf x c l = some z) (he : (callerTrace x c)[l]? = some e) :
    IsPeelEvent x z e ∧ P872.Exact z.disk := P872.callerTrace_step hc.1 he hz

theorem state_in (hc : InSides R c.disk) (l : ℕ) : ∀ z, stateOf x c l = some z → InSides R z.disk := by
  induction l with
  | zero => intro z hz; obtain rfl := Option.some.inj hz; exact hc
  | succ l ih =>
    intro z hz
    have hz' : ((callerTrace x c)[l]?).map (·.after) = some z := by simpa [stateOf] using hz
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
    obtain ⟨y, hy⟩ : ∃ y, stateOf x c l = some y := by
      unfold stateOf
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · have := (List.getElem?_eq_some_iff.mp he).1
        rw [List.getElem?_eq_getElem (by omega)]
        exact ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := state_event hc hy he
    exact ⟨(P872.exact_event h2 h1).2, (P874.event_split ⟨h2.2.1, h2.2.2⟩ h1).after.trans (ih y hy).2⟩

theorem entry_state {e} (he : e ∈ callerTrace x c) :
    ∃ l y, stateOf x c l = some y ∧ (callerTrace x c)[l]? = some e := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp he
  refine ⟨l, ?_⟩
  unfold stateOf
  split_ifs with h0
  · exact ⟨_, rfl, hl⟩
  · have := (List.getElem?_eq_some_iff.mp hl).1
    rw [List.getElem?_eq_getElem (by omega)]
    exact ⟨_, rfl, hl⟩

theorem child_in (hc : InSides R c.disk) {e} (he : e ∈ callerTrace x c) : InSides R e.child ∧ InSides R e.after.disk := by
  obtain ⟨l, y, hy, hl⟩ := entry_state he
  obtain ⟨h1, h2⟩ := state_event hc hy hl
  have h3 := P874.event_split ⟨h2.2.1, h2.2.2⟩ h1
  have h4 := (state_in hc l y hy).2
  exact ⟨⟨(P872.exact_event h2 h1).1, h3.child.trans h4⟩, (P872.exact_event h2 h1).2, h3.after.trans h4⟩

theorem children_in {d : FanCaller (ST1.representative x.1.1)} (hc : InSides R c.disk) (h : d ∈ callerChildren x c) : InSides R d.disk := by
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rw [P505.detachedCaller_disk]
    exact (child_in hc he).1
  · rw [Option.mem_toList] at h
    unfold terminalCaller at h
    simp only [Bind.bind, Option.bind] at h
    split at h
    · contradiction
    dsimp only at h
    split_ifs at h
    cases Option.some.inj h
    cases hl : (callerTrace x c).getLast? with
    | none => simpa [hl] using hc
    | some e => simpa [hl] using (child_in hc (List.mem_of_getLast? hl)).2

theorem descend_in (a : List ℕ) : ∀ {c d : FanCaller (ST1.representative x.1.1)}, InSides R c.disk → descendCaller x c a = some d →
    InSides R d.disk := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ih (children_in hc (List.mem_of_getElem? h1)) h2

theorem origin_cell {n : ℕ+} {M : ST1.Decorated n} (d : TutteSide M) : sideOrigin M d ∈ sideCell M d := by
  cases d with
  | inl t => exact ⟨_, rfl⟩
  | inr q => rfl

/-- A detached disk which is a point is the point of a side which the step takes off. -/
theorem point_side {z : PeelState (ST1.representative x.1.1)} {e} (h : IsPeelEvent x z e) (h0 : e.child.filling.1 = 0) :
    ∃ d ∈ range z.disk.dart, d ∉ range e.after.disk.dart ∧ e.child.point ∈ sideCell _ d := by
  have hi : Function.Injective z.disk.dart := h.1.1
  cases hs : e.step with
  | face s runs =>
    obtain ⟨-, -, -, e₀, -, -, hE, -, -, i, t, ht, -, hp⟩ := event_face h hs
    refine ⟨.inl t, ⟨_, ht⟩, ?_, by rw [hp h0]; exact ⟨_, rfl⟩⟩
    rintro ⟨a, ha⟩
    rw [hE, ← ht] at ha
    simpa using e₀.injective (hi ha)
  | bridge s j =>
    have hm := h.2.2.2.2
    rw [hs] at hm
    cases hq : e.instruction with
    | face => rw [hq] at hm; exact hm.elim
    | bridge s' j' q =>
      rw [hq] at hm
      obtain ⟨-, -, -, hm, -⟩ := hm
      split_ifs at hm
      · obtain ⟨e₀, -, -, hE, -, -, hp, -⟩ := hm
        refine ⟨_, ⟨e₀ (.inr true), rfl⟩, ?_, by rw [hp h0]; exact origin_cell _⟩
        rintro ⟨a, ha⟩
        rw [hE] at ha
        simpa using e₀.injective (hi ha)
      · obtain ⟨e₀, -, hE, -, -, -, -, hp⟩ := hm
        refine ⟨_, ⟨e₀ (.inr false), rfl⟩, ?_, by rw [hp h0]; exact origin_cell _⟩
        rintro ⟨a, ha⟩
        rw [hE] at ha
        simpa using e₀.injective (hi ha)
end callers

/-! ## One caller in one frame -/
section one
variable {D : Filling} {F : Frame D} {u : Seeds} {ε : ℝ} (hcap : S48.CapSphere) (hε : 0 < ε) (hs : FlagsNear ε ∅ F)
include hcap hε hs

/-- What one step takes off is near the cells of the sides which it takes off. -/
theorem step_near {z : PeelState (ST1.representative (seeded F.cap u).1.1)} {e} (hz : InSides (x := seeded F.cap u) (range F.cap.interior.dart) z.disk)
    (h : IsPeelEvent (seeded F.cap u) z e) {y} (hy : y ∈ e.child.cell ∨ y ∈ exposedOperation (seeded F.cap u) z e) :
    ∃ d, (d ∈ range z.disk.dart ∧ d ∉ range e.after.disk.dart) ∧
      ∃ q ∈ sideCell (ST1.representative F.cap.sample.1) d, dist (F.place y) (F.place q) < 2 * ε := by
  have hsp := P874.event_split ⟨hz.1.2.1, hz.1.2.2⟩ h
  have hi : Function.Injective z.disk.dart := h.1.1
  have active : ∀ y ∈ activeEdgeTrace z, ∃ d, (d ∈ range z.disk.dart ∧ d ∉ range e.after.disk.dart) ∧
      ∃ q ∈ sideCell (ST1.representative F.cap.sample.1) d, dist (F.place y) (F.place q) < 2 * ε := by
    intro y hy
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨_, ⟨⟨a, rfl⟩, fun hd => hsp.slot _ (.inr hd) ha⟩, near_trace hcap hε hs (hz.2 ⟨a, rfl⟩) hy⟩
  rcases hy with hy | hy
  · rcases near_cell hcap hε hs (P872.exact_event hz.1 h).1 (hsp.child.trans hz.2) hy with ⟨d, hd, hq⟩ | ⟨-, h0, rfl⟩
    · exact ⟨d, ⟨hsp.child hd, disjoint_left.1 hsp.disj hd⟩, hq⟩
    · obtain ⟨d, h1, h2, h3⟩ := point_side h h0
      exact ⟨d, ⟨h1, h2⟩, _, h3, by rw [dist_self]; positivity⟩
  · unfold exposedOperation at hy
    split at hy
    · exact active y hy
    · rcases hy with hy | hy
      · obtain ⟨t, ⟨i, -, -, v, hv, ht⟩, p, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨s, runs, -, e₀, he₀, q, -, hq⟩ := panel_flag i hv
        obtain ⟨γ, hγ⟩ := hz.2 ⟨_, hq⟩
        refine ⟨.inl v, ⟨⟨_, hq⟩, ?_⟩, near_flag hcap hε hs hγ ht p⟩
        rintro ⟨a, ha⟩
        rw [he₀.2.2, ← hq] at ha
        simpa using e₀.injective (hi ha)
      · exact active y hy

omit hcap hs hε in
theorem small_of {X S : Type} {f : X → ST3.Sphere} {cell : S → Set X} {B : Set S} {A : Set X} {δ η : ℝ} (hB : I01.Small δ (f '' ⋃ d ∈ B, cell d))
    (h : ∀ y ∈ A, ∃ d ∈ B, ∃ q ∈ cell d, dist (f y) (f q) < 2 * ε) (hη : δ + 4 * ε ≤ η) : I01.Small η (f '' A) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  obtain ⟨d, hd, q, hq, h1⟩ := h y hy
  obtain ⟨d', hd', q', hq', h2⟩ := h y' hy'
  have h3 := hB _ ⟨q, mem_iUnion₂.2 ⟨d, hd, hq⟩, rfl⟩ _ ⟨q', mem_iUnion₂.2 ⟨d', hd', hq'⟩, rfl⟩
  have := dist_triangle4 (f y) (f q) (f q') (f y')
  rw [dist_comm (f q')] at this
  linarith

/-- **One caller: the three estimates from the estimate for sides.** -/
theorem allFine_of {c : FanCaller (ST1.representative (seeded F.cap u).1.1)} (hc : InSides (x := seeded F.cap u) (range F.cap.interior.dart) c.disk)
    {K : ℕ} {τ s δ η : ℝ} (h : DartFine _ (seeded F.cap u) c F.place K τ s δ) (hη0 : 0 < η) (hη : δ + 4 * ε ≤ η) :
    AllFine _ (seeded F.cap u) c F.place K τ s η := by
  refine ⟨?_, ?_, ?_⟩
  · intro l z e hz he lo hi hlh
    refine small_of (h _ (.ring l lo hi hlh)) (fun y hy => ?_) hη
    obtain ⟨t, ⟨i, h1, h2, v, hv, ht⟩, p, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨s', runs, -, e₀, -, q, -, hq⟩ := panel_flag i hv
    obtain ⟨γ, hγ⟩ := (state_in hc l z hz).2 ⟨_, hq⟩
    exact ⟨.inl v, ⟨z, e, hz, he, i, h1, h2, v, hv, rfl⟩, near_flag hcap hε hs hγ ht p⟩
  · intro l r hlr hsz
    refine small_of (h _ (.off l r hlr hsz)) (fun y hy => ?_) hη
    obtain ⟨i, e, h1, h2, he, hy⟩ := hy
    obtain ⟨z, hz⟩ : ∃ z, stateOf (seeded F.cap u) c i = some z := by
      unfold stateOf
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · have := (List.getElem?_eq_some_iff.mp he).1
        rw [List.getElem?_eq_getElem (by omega)]
        exact ⟨_, rfl⟩
    have hy : y ∈ e.child.cell ∨ y ∈ exposedOperation (seeded F.cap u) z e := hy.imp id fun ⟨z', hz', h⟩ => by
      rwa [Option.some.inj (hz.symm.trans hz')]
    obtain ⟨d, hd, hq⟩ := step_near hcap hε hs (state_in hc i z hz) (state_event hc hz he).1 hy
    exact ⟨d, ⟨i, z, e, h1, h2, hz, he, hd⟩, hq⟩
  · intro l z hl hz
    have hin := state_in hc l z hz
    have key := fun y (hy : y ∈ z.disk.cell) => near_cell hcap hε hs hin.1 hin.2 hy
    by_cases he : IsEmpty (DiskDart z.disk.filling.2)
    · have hp : ∀ y ∈ z.disk.cell, y = z.disk.point := fun y hy =>
        (key y hy).elim (fun ⟨_, ⟨b, _⟩, _⟩ => he.elim b) fun h => h.2.2
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      rw [hp y hy, hp y' hy', dist_self]; exact hη0
    · refine small_of (h _ (.rest l hl)) (fun y hy => ?_) hη
      obtain ⟨d, hd, hq⟩ := (key y hy).resolve_right fun h => he h.1
      exact ⟨d, ⟨z, hz, hd⟩, hq⟩
end one

/-- **From sides to points** (was a gap of the plan). -/
theorem points (hcap : S48.CapSphere) (H : FineCoupled DartFine) : FineCoupled AllFine := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  obtain ⟨s, hs, hD⟩ := H Ω Z T Φ hΦ h0
  refine ⟨fun z a n => s z a (8 * n + 8), hs.mono fun z h a n => h a _, fun d ε hε => ?_⟩
  set δ : ℝ := 1 / (8 / ε + 8) with hδ
  have hδ0 : 0 < δ := by positivity
  have hinv : 1 / δ = 8 / ε + 8 := by rw [hδ, one_div_one_div]
  have hle : 1 / ε ≤ 1 / δ := by
    rw [hinv]; have : 8 / ε = 8 * (1 / ε) := by ring
    have : 0 < 1 / ε := by positivity
    linarith
  have hδε : δ ≤ ε := (one_div_le_one_div hε hδ0).1 hle
  refine (hD d δ hδ0).mono fun k hk => P660.CoupledUpTo.mono hδε ?_ hk
  rintro x z ⟨F, g1, g2, g3, g4, g5⟩
  refine ⟨F, g1, P492.spatialNear_mono hδε g2, P914.areaNear_mono hδε g3, P658.callersNear_mono hδ0 hδε le_rfl g4, fun a ha hi n hn => ?_⟩
  have hn8 : ((8 * n + 8 : ℕ) : ℝ) < 1 / δ := by
    rw [hinv]; push_cast; have : 8 / ε = 8 * (1 / ε) := by ring
    linarith
  obtain ⟨c, hc, h⟩ := g5 a ha (fun i hia => (hi i hia).trans_le hle) _ hn8
  have hin : InSides (x := seeded F.cap x.2) (range F.cap.interior.dart) c.disk :=
    descend_in (x := seeded F.cap x.2) a (c := freshCaller (seeded F.cap x.2) F.cap.interior true) ⟨interior_exact F.exact, subset_rfl⟩ hc
  refine ⟨c, hc, allFine_of hcap hδ0 g2.2.1 hin h (by positivity) ?_⟩
  have h1 : δ < 1 / (8 * ((n : ℝ) + 1)) := by
    rw [lt_one_div hδ0 (by positivity)]
    push_cast at hn8; linarith
  have h2 : 1 / (((8 * n + 8 : ℕ) : ℝ) + 1) ≤ 1 / (8 * ((n : ℝ) + 1)) := one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h3 : 1 / (8 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) / 8 := by field_simp
  have h4 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

#print axioms points
end CriticalFK.P1172
