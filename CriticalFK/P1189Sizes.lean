import CriticalFK.P1374Follow
import CriticalFK.P1311Birth
import CriticalFK.P1311Slices

/-! P1189: at almost every sample all rings of a requested caller have size `O(P)`. A chronological name leads, at every
large size, to one of finitely many primary callers. No statement about cutoffs is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1189
open S08 I01 P1153

/-- What is used at one sample. -/
structure Tame {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
    atTop (𝓝 ((p.limit ω).tree a))
  ring : RingBalance p ω
  life : ∀ a v, (p.limit ω).tree a = .inr v → life v ≠ ⊤
  len : 0 < (p.limit ω).perimeter []
  blue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter []))

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem tame_ae (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Tame p ω := by
  filter_upwards [P872.labels_of_marked hp, P872.mesh_of_marked hp, hp.1.2.2.1.2.2.1] with ω h1 h2 h3
  have hn := fun a => (h1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := h3
  exact ⟨hp.1.1, hn, h2.2.2.2.1, fun a v hv => (h2.2.1 a 1 one_pos v hv).1, hL, blue_limit hp.1.1 hr (hn [])⟩

theorem Tame.matched (g : Tame p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v)) ((P1153.life v).toReal + 2).toNNReal ε R :=
  matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε

/-- The steps of one primary caller have size `O(P)`. -/
theorem Tame.steps (g : Tame p ω) (a : S12.Address) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, (stepSize e.step : ℝ) ≤ C * p.scale j := by
  rcases hv : (p.limit ω).tree a with ⟨⟩ | v
  · refine ⟨0, ?_⟩
    filter_upwards [(P872.present_ae (g.node a)).1 hv] with j hj e he
    simp [requestTrace, hj] at he
  · obtain ⟨B, hB⟩ := ((finite_big (path v) ((P1153.life v).toReal + 2).toNNReal one_pos).image
      fun τ => |G (path v) τ|).bddAbove
    refine ⟨max B 1 + 1, ?_⟩
    filter_upwards [g.matched hv one_pos, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP e he
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    obtain ⟨τ, hτ⟩ := M.all i (List.getElem?_eq_some_iff.mp hi).1
    have h1 := (abs_le.mp (M.size hτ hi)).2
    have h2 : |G (path v) τ| ≤ max B 1 := by
      by_cases h : 1 ≤ |G (path v) τ|
      · exact (hB ⟨τ, ⟨(M.dom hτ).2, h⟩, rfl⟩).trans (le_max_left _ _)
      · exact (not_le.mp h).le.trans (le_max_right _ _)
    rw [← div_le_iff₀ hP]
    linarith

/-- A step above a fixed cutoff detaches one of the first `N` children. -/
theorem Tame.child (g : Tame p ω) (a : S12.Address) {κ : ℚ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∀ d e, finiteCaller (p.finite j ω) a = some d → e ∈ requestTrace (p.finite j ω) a →
      (κ : ℝ) * palmBlue (p.finite j ω) < stepSize e.step →
      ∃ i ≤ N, finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 d e) := by
  rcases hv : (p.limit ω).tree a with ⟨⟩ | v
  · refine ⟨0, ?_⟩
    filter_upwards [(P872.present_ae (g.node a)).1 hv] with j hj d e hd
    rw [hj] at hd; cases hd
  · have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
    set L := (p.limit ω).perimeter []
    have hL : 0 < L := g.len
    set m : ℝ := κ * L / 4 with hm
    have hm0 : 0 < m := by positivity
    have hF := finite_big (path v) ((P1153.life v).toReal + 2).toNNReal (half_pos hm0)
    refine ⟨hF.toFinset.card, ?_⟩
    filter_upwards [g.matched hv (half_pos hm0), g.ring a m hm0, g.scale.eventually_gt_atTop 0,
      g.blue.eventually_const_lt (half_lt_self hL)] with j ⟨R, M⟩ hr hP hb d e hd he hbig
    obtain ⟨i₀, hi⟩ := List.getElem?_of_mem he
    refine child_rank M hP hd hm0.le hm0 hr (N := hF.toFinset) (fun τ hτ h => ?_) hi ?_
    · rw [Finite.mem_toFinset]
      exact ⟨hτ, by linarith⟩
    · rw [lt_div_iff₀ hP] at hb
      have := mul_lt_mul_of_pos_left hb hκ'
      calc (m + m) * p.scale j = κ * (L / 2 * p.scale j) := by rw [hm]; ring
        _ ≤ _ := (this.trans hbig).le

/-- **A chronological name leads to finitely many primary callers.** -/
theorem Tame.follow (g : Tame p ω) (n : S12.Address) : ∃ S : Finset S12.Address, ∀ᶠ j in atTop, ∀ c,
    mosaicCaller (p.finite j ω) n = some c → ∃ a ∈ S, finiteCaller (p.finite j ω) a = some c := by
  induction hl : n.length generalizing n with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨{[]}, Eventually.of_forall fun j c hc => ⟨[], by simp, hc⟩⟩
  | succ k ih =>
    rcases P1311.address_cases n with rfl | rfl | ⟨l, s, rfl⟩
    · exact ⟨{[]}, Eventually.of_forall fun j c hc => ⟨[], by simp, hc⟩⟩
    · exact ⟨{[0]}, Eventually.of_forall fun j c hc => ⟨[0], by simp, hc⟩⟩
    have hlen := (P1311.child_take l s).1
    obtain ⟨S, hS⟩ := ih l (by omega)
    rcases hdec : Encodable.decode (α := Bool × ℚ × ℕ) s with _ | ⟨f, κ, r⟩
    · refine ⟨∅, Eventually.of_forall fun j c hc => ?_⟩
      rw [P873.mosaicCaller_child] at hc
      obtain ⟨d, -, h2⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨f, κ, r, h3, -⟩ := P1374.descend_letter h2
      rw [hdec] at h3; cases h3
    by_cases hκ : 0 < κ
    swap
    · refine ⟨∅, Eventually.of_forall fun j c hc => ?_⟩
      rw [P873.mosaicCaller_child] at hc
      obtain ⟨d, -, h2⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨f', κ', r', h3, h4, -⟩ := P1374.descend_letter h2
      rw [hdec] at h3; cases h3; exact absurd h4 hκ
    choose N hN using fun a => g.child a hκ
    refine ⟨S.biUnion fun a => (Finset.range (N a + 1)).image (P873.child a), ?_⟩
    filter_upwards [hS, (eventually_all_finset S).mpr fun a _ => hN a] with j h1 h2 c hc
    rw [P873.mosaicCaller_child] at hc
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨a, ha, h5⟩ := h1 d h3
    obtain ⟨f', κ', r', h6, -, h7⟩ := P1374.descend_letter h4
    rw [hdec] at h6; cases h6
    obtain ⟨i, e, h8, h9, rfl⟩ := h7 a h5
    obtain ⟨i', h10, h11⟩ := h2 a ha d e h5 (List.mem_of_getElem? h9) (P873.jumpIndices_kind h8 h9).1
    exact ⟨_, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩, h11⟩

/-- **The rings of a requested caller have size `O(P)`.** -/
theorem Tame.mosaic (g : Tame p ω) (n : S12.Address) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ e ∈ mosaicTrace (p.finite j ω) n, (stepSize e.step : ℝ) ≤ C * p.scale j := by
  obtain ⟨S, hS⟩ := g.follow n
  choose C hC using g.steps
  obtain ⟨B, hB⟩ := (S.image C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [hS, (eventually_all_finset S).mpr fun a _ => hC a, g.scale.eventually_gt_atTop 0] with j h1 h2 hP e he
  cases hc : mosaicCaller (p.finite j ω) n with
  | none => simp [mosaicTrace, hc] at he
  | some c =>
    obtain ⟨a, ha, h3⟩ := h1 c hc
    rw [P1374.trace_same (hc.trans h3.symm)] at he
    exact (h2 a ha e he).trans (mul_le_mul_of_nonneg_right (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem C ha))) hP.le)

/-- At every sample a chronological name leads to some primary caller. -/
theorem mosaic_finite (x : PalmSample) (n : S12.Address) {c} (h : mosaicCaller x n = some c) :
    ∃ a, finiteCaller x a = some c := by
  induction hl : n.length generalizing n c with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨[], h⟩
  | succ k ih =>
    rcases P1311.address_cases n with rfl | rfl | ⟨l, s, rfl⟩
    · exact ⟨[], h⟩
    · exact ⟨[0], h⟩
    have hlen := (P1311.child_take l s).1
    rw [P873.mosaicCaller_child] at h
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, h5⟩ := ih l h3 (by omega)
    obtain ⟨f, κ, r, -, -, h7⟩ := P1374.descend_letter h4
    obtain ⟨i, e, -, h9, rfl⟩ := h7 a h5
    have hem : e ∈ callerTrace x.2.1 d := by
      have := List.mem_of_getElem? h9
      simpa [requestTrace, h5] using this
    have hmem : detachedCaller x.2.1 d e ∈ callerChildren x.2.1 d := by
      rw [callerChildren, List.mem_mergeSort]
      exact List.mem_append_left _ (List.mem_map_of_mem hem)
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hmem
    exact ⟨P873.child a i', by rw [P873.finiteCaller_child, h5]; exact hi'⟩

theorem mosaic_event {x : PalmSample} (hx : x.2.2.2 = false) {n : S12.Address} {e} (he : e ∈ mosaicTrace x n) :
    ∃ z, P659.Located z.disk ∧ IsPeelEvent x.2.1 z e := by
  cases hc : mosaicCaller x n with
  | none => simp [mosaicTrace, hc] at he
  | some c =>
    obtain ⟨a, ha⟩ := mosaic_finite x n hc
    exact P659.caller_event_located (P1311.caller_located hx ha) (by simpa [mosaicTrace, hc] using he)

end CriticalFK.P1189
#print axioms CriticalFK.P1189.tame_ae
#print axioms CriticalFK.P1189.Tame.mosaic
