import CriticalFK.P2245Leave
import CriticalFK.P2238
import CriticalFK.P2132Free
import CriticalFK.P2052Plan

/-! P2245: **`P2052.Gap2`**, ports are long. `cnt`: the number of labels which a piece uses up on one side, read from the piece. For a sweep it is at least the length of the side at the
start minus the least length (`P1649.lost_reads`), a positive share of P (`leaves`); for a terminal it is the length of the boundary (`P2132.len_pos`). With long ports a piece without
a triangle would have a long stretch of glued slots (`P2238.short`), against `P2133.bushy_likely`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2245
open I01 S08 P1856 P2051 P2052 P2129 P965 P1153 P1374 P1338 P1644 P1645 P1647

/-- The pieces which use up labels at slots. -/
def Eats (r : MosaicRequest) : Prop := (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t

/-- Number of the labels which a piece uses up on one side. -/
def cnt {x : PalmSample} (p : MosaicPiece x) (s : F14.Side) : ℕ := match p.request with
  | .sweep _ _ _ => ((p.before.bind fun z => p.after.map fun w => ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)).length)).getD 0
  | .terminal _ _ => (p.after.map (·.disk.boundary.length)).getD 0
  | _ => 0

/-- Some piece of the list uses up at most r labels on one side. -/
def Poor (r : ℝ) {x : PalmSample} (l : List (MosaicPiece x)) : Prop := ∃ p ∈ l, Eats p.request ∧ ∃ s, (cnt p s : ℝ) ≤ r

theorem poor_measurable (c : FiniteChartCode) (P r : ℝ) : MeasurableSet {z : PalmSample × MosaicMarks | Poor r (finiteMosaicPieces z.1 P c.key.requests z.2)} := by
  refine measurableSet_setOfPred.2 (P1302.pieces_reader c P (fun x l => Poor r l) fun M t u v l => propext ?_)
  unfold Poor
  simp only [List.mem_map, exists_exists_and_eq_and]
  rfl

section scene
variable {S : Scene}

/-- **Long ports**, read from the pieces. -/
theorem long_of (hF : S.Fit) {r : ℝ} (hr : ¬ Poor r (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)) {k y n v : ℕ}
    (h : Slot S k y n v) (m : ℕ) (hm : (m : ℝ) ≤ r) : ∃ v', Slot S k y m v' := by
  obtain ⟨i, q, H, hq⟩ := num_of_slot h
  have hc : ∀ s, m < cnt (pc S i q) s := fun s => by
    by_contra hc
    exact hr ⟨_, List.mem_of_getElem? H.get, by rw [P865.request_eq]; exact hq, s, le_trans (by exact_mod_cast not_lt.1 hc) hm⟩
  rcases hq with ⟨a, t, u, rfl⟩ | ⟨a, t, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    have hy := ((W.inp _ _ _).1 ((H.slot_sweep _ _ _).1 h)).1
    have R := P1649.lost_reads W.alive W.lt (P1793.sd y) W.before W.after rfl
    have h1 := hc (P1793.sd y)
    have e1 : (pc S i (.sweep a t u)).before = some z := W.before
    have e2 : (pc S i (.sweep a t u)).after = some w := W.after
    simp only [cnt, P865.request_eq, e1, e2, Option.bind_some, Option.map_some, Option.getD_some] at h1
    set L := (z.frame.active :: (z.frame.sideList (P1793.sd y)).reverse).filter fun a => decide (a ∉ w.disk.boundary) with hL
    have h2 : L[m]? = some L[m] := List.getElem?_eq_getElem h1
    have h3 := (R.2 m _ h2 _).2 rfl
    have h4 : L[m] ∉ w.disk.boundary := of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? h2)).2
    have h5 := R.1
    refine ⟨L[m], (H.slot_sweep _ _ _).2 ((W.inp _ _ _).2 ⟨hy, P1649.mem_sideLabels.2 ?_, h4⟩)⟩
    rcases h3 with ⟨h0, z', hz', h6⟩ | ⟨h0, -⟩ | ⟨g, hg, z', hz', h6⟩
    · cases W.before.symm.trans hz'; exact .inl ⟨by omega, h6.symm⟩
    · omega
    · cases W.before.symm.trans hz'
      rw [P1649.sideLen_eq W.before] at hg
      exact .inr ⟨g, by omega, h6⟩
  · obtain ⟨D, hD, -⟩ := H.term hF
    have h1 := hc .left
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((adm hF).valid i _ H.2).2.2.1
    simp only [cnt, P865.request_eq, hw, Option.map_some, Option.getD_some] at h1
    have h2 : D.boundary.length = w.disk.boundary.length := by
      unfold MosaicPiece.terminalCell at hD
      rw [hw, Option.map_some] at hD
      split_ifs at hD
      · rw [← Option.some.inj hD]
      · obtain ⟨j, hj⟩ := P2238.reroot_rotate w.disk (w.disk.boundary.idxOf w.frame.active)
        rw [← Option.some.inj hD]; unfold PeelState.pointedDisk; rw [hj, List.length_rotate]
    simp only [H.slot_term hD] at h ⊢
    exact ⟨_, h.1, List.getElem?_eq_getElem (h2 ▸ h1)⟩

/-- **Every piece which uses up labels has a triangle**, if ports are long and stretches of glued slots are short. -/
theorem live_of (hF : S.Fit) {δ : ℝ} (hδ : 0 < δ) (hP : 1 ≤ δ * S.real.scale) (hB : P2133.Bushy δ S)
    (hL : ∀ k y n v, Slot S k y n v → ∀ m : ℕ, (m : ℝ) ≤ 2 * δ * S.real.scale → ∃ v', Slot S k y m v') : AllLive S := by
  intro k y n v h
  by_contra hn
  have h1 := P2238.short hF hδ (show δ < 2 * δ by linarith) hB h fun m c hc _ => hn (by
    obtain ⟨h1, t, h2, -⟩ := hc; exact ⟨c, t, h1, h2⟩)
  have h2 : (⌈δ * S.real.scale⌉₊ : ℝ) < δ * S.real.scale + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨v', h3⟩ := hL k y n v h ⌈δ * S.real.scale⌉₊ (by linarith)
  exact lt_irrefl _ (h1 _ _ h3)
end scene

section sample
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- One piece of a good sample uses up a positive share of P on each side. -/
theorem piece_long (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : Eats r) (s : F14.Side) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ρ * p.scale j < cnt (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) s := by
  have g := G.three.ready.base
  have hP := g.scale.eventually_gt_atTop 0
  have hV := G.env.adm.mono fun j hj => hj.2.1
  have hVi : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).Valid (p.scale j) (mosaicRequests h) m :=
    hV.mono fun j hj => hj _ (P1311.piece_mem hi)
  rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩
  · have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := hVi.mono fun j hj => P1311.state_caller (by exact hj.2.1)
    obtain ⟨a, v, hv, hf⟩ := follow g n hc
    obtain ⟨f, x, C, e⟩ := cut_all G.three hv hf hc hV (IsCut.sweep_first (List.mem_of_getElem? hi))
    obtain ⟨f', y, C', e'⟩ := cut_all G.three hv hf hc hV (IsCut.sweep_last (List.mem_of_getElem? hi))
    have lt : ∀ᶠ j in atTop, f j < f' j := by
      filter_upwards [e, e', hVi] with j q1 q2 q3
      rw [← q1.1, ← q2.1]; exact q3.2.2.2.2.2.1
    obtain ⟨ρ, h0, h1⟩ := leaves G.three G.env.adm hv hf hi (W := ⟨C, C', lt.mono fun _ h => h.le⟩) (e.mono fun _ h => h.1) lt (num s)
    refine ⟨ρ, h0, ?_⟩
    filter_upwards [h1, e, e', hVi, hc, hf, lt] with j q0 q1 q2 q3 ⟨c, q4⟩ q5 q6
    refine q0.trans_le ?_
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 q3.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 q3.2.2.1
    have hz' : mosaicState (p.finite j ω) n (f j) = some z := q1.1 ▸ hz
    have hw' : mosaicState (p.finite j ω) n (f' j) = some w := q2.1 ▸ hw
    have A : P1649.Alive (p.finite j ω) n := ⟨⟨c, q4⟩, by omega⟩
    obtain ⟨T, hT, R⟩ : ∃ T ≤ 1, ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)).length =
        sideLen (p.finite j ω) n (f j) s + 1 - (P965.low (p.finite j ω) n (f j) (f' j) s + T) :=
      ⟨if P1649.Top (p.finite j ω) n (f j) (f' j) s then 1 else 0, by split <;> omega, by rw [(P1649.lost_reads A q6 s hz' hw' rfl).1]; simp⟩
    simp only [cnt, P865.request_eq, hz, hw, Option.bind_some, Option.map_some, Option.getD_some]
    rw [R, ← low_mn q4 q5 q2.2 s, ← sideLen_eq q4 q5 q1.2 s]
    have hl := P1649.low_le (x := p.finite j ω) (n := n) le_rfl q6.le s
    rw [sub_le_iff_le_add]
    norm_cast
    omega
  · have ht : IsCut h n t := .stop (List.mem_of_getElem? hi)
    have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := hVi.mono fun j hj => P1311.state_caller (by exact hj.2.1)
    obtain ⟨a, v, hv, hf⟩ := G.node hc
    have hp := P2132.len_pos G hv hf ht s
    refine ⟨_, half_pos hp, ?_⟩
    filter_upwards [((G.line.lows n a v hv hf).2 s t t ht ht).eventually (lt_mem_nhds (half_lt_self hp)), hP, hVi, hc,
      P1647.trace_pos G.env (P1514.named_of_occurs (P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))] with j q1 q2 q3 ⟨c, q4⟩ ⟨_, _, q5⟩
    rw [lt_div_iff₀ q2] at q1
    refine q1.trans_le ?_
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 q3.2.2.1
    have hw' : mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) = some w := hw
    have h1 := P2132.side_le (valid_state q4 q5 hw') s
    simp only [cnt, P865.request_eq, hw, Option.map_some, Option.getD_some, lowAt]
    rw [low_self]
    unfold sideLen
    rw [hw', Option.map_some, Option.getD_some]
    exact_mod_cast (Nat.le_succ _).trans h1

/-- **A good sample has long ports** from some size on. -/
theorem sample_long (G : Good p ω h m) : ∃ N : ℕ, ∀ᶠ j in atTop, ¬ Poor (p.scale j / (N + 1)) (finiteMosaicPieces (p.finite j ω) (p.scale j) h m) := by
  have key : ∀ i : ℕ, ∀ s : F14.Side, ∃ N : ℕ, ∀ᶠ j in atTop, ∀ r, (mosaicRequests h)[i]? = some r → Eats r →
      p.scale j / (N + 1) < cnt (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) s := fun i s => by
    by_cases hi : ∃ r, (mosaicRequests h)[i]? = some r ∧ Eats r
    · obtain ⟨r, hi, hr⟩ := hi
      obtain ⟨ρ, h0, h1⟩ := piece_long G hi hr s
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt h0
      refine ⟨N, ?_⟩
      filter_upwards [h1, G.three.ready.base.scale.eventually_gt_atTop 0] with j q1 q2 r' h' _
      cases hi.symm.trans h'
      refine lt_trans ?_ q1
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_lt_mul_of_pos_right hN q2
    · exact ⟨0, .of_forall fun j r h1 h2 => absurd ⟨r, h1, h2⟩ hi⟩
  choose N hN using key
  let K := (mosaicRequests h).length
  let B := (Finset.range K).sup fun i => max (N i .left) (N i .right)
  have hB : ∀ i < K, ∀ s, N i s ≤ B := fun i hi s => by
    have := Finset.le_sup (f := fun i => max (N i .left) (N i .right)) (Finset.mem_range.2 hi)
    refine le_trans ?_ this
    cases s <;> simp
  have hN' : ∀ᶠ j in atTop, ∀ i ∈ Finset.range K, ∀ s ∈ ({.left, .right} : Finset F14.Side), ∀ r, (mosaicRequests h)[i]? = some r → Eats r →
      p.scale j / (N i s + 1) < cnt (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) s :=
    (Finset.eventually_all _).2 fun i _ => (Finset.eventually_all _).2 fun s _ => hN i s
  refine ⟨B, ?_⟩
  filter_upwards [hN', G.three.ready.base.scale.eventually_gt_atTop 0] with j q1 q2
  rintro ⟨q, hq, hr, s, hs⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  have hri := P2130.request_get hi
  have hg := P1118.piece_get hi
  have hiK : i < K := (List.getElem?_eq_some_iff.1 hri).1
  have h5 := q1 i (Finset.mem_range.2 hiK) s (by cases s <;> simp) _ hri hr
  rw [← hg] at h5
  refine absurd hs (not_le.2 (lt_of_le_of_lt ?_ h5))
  exact div_le_div_of_nonneg_left q2.le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hB i hiK s))
end sample

/-- **Ports are long.** -/
theorem Gap2_of : CriticalFK.P2052.Gap2 := by
  intro hB C Z hZ bound θ hθ
  have hθ2 : θ / 2 ≠ 0 := (ENNReal.half_pos hθ).ne'
  have mf := (P865.Products.surface_measurable C.blocks.1).1
  have hS := P2046.case_stable C bound
  have hsc := scale_tendsto C
  let B : ℕ → ℕ → Set (C.Ω × MosaicMarks) := fun N j => {s | 0 ≤ C.x.primary.scale j ∧
    Poor (C.x.primary.scale j / (N + 1)) (finiteMosaicPieces (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2)}
  have mB : ∀ N j, MeasurableSet (B N j) := fun N j => (MeasurableSet.const _).inter
    ((poor_measurable C.c _ _).preimage ((mf j).prodMap measurable_id))
  have anti : ∀ j, Antitone fun N => B N j := fun j N N' hle s hs => ⟨hs.1, by
    obtain ⟨q, h1, h2, s', h3⟩ := hs.2
    exact ⟨q, h1, h2, s', h3.trans (div_le_div_of_nonneg_left hs.1 (by positivity) (by exact_mod_cast Nat.succ_le_succ hle))⟩⟩
  obtain ⟨N, hN⟩ := P2132.up_to C bound (B := B) mB anti (by
    filter_upwards [ae_restrict_of_ae (P2132.good_ae hB C bound), ae_restrict_mem₀ hS.null] with s h1 h2
    obtain ⟨N, h3⟩ := sample_long (h1 h2)
    exact ⟨N, h3.mono fun j hj hs => hj hs.2⟩) (ENNReal.half_pos hθ2).ne'
  let ρ : ℝ := 1 / (N + 1)
  have hρ : 0 < ρ := Nat.one_div_pos_of_nat
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  refine ⟨ρ, hρ, ?_⟩
  have l1 : Likely C Z bound (θ / 2 / 2) fun S => ¬ Poor (S.real.scale / (N + 1)) (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) := by
    filter_upwards [hN, hsc.eventually_ge_atTop 0] with j a b
    exact (measure_mono (t := B N j) fun s hs => ⟨b, not_not.1 hs.2⟩).trans a
  have l2 : Likely C Z bound (θ / 2) fun S => S.Fit ∧ ¬ Poor (S.real.scale / (N + 1)) (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) :=
    P2133.Likely.of_two (P2133.fit_likely C Z bound _) l1 fun S a b => ⟨a, b⟩
  have l3 : Likely C Z bound (θ / 2) fun S => P2133.Bushy δ S ∧ 1 ≤ δ * S.real.scale := by
    filter_upwards [P2133.bushy_likely C (P2133.addrs C.c) bound hδ hθ2, (hsc.const_mul_atTop hδ).eventually_ge_atTop 1] with j a b
    exact (measure_mono fun s hs hb => hs.2 ⟨hb, b⟩).trans a
  refine P2133.Likely.of_two l2 l3 fun S ⟨hF, hn⟩ ⟨hb, h1⟩ => ?_
  have long : ∀ k y n v, Slot S k y n v → ∀ m : ℕ, (m : ℝ) ≤ ρ * S.real.scale → ∃ v', Slot S k y m v' := fun k y n v h m hm =>
    long_of hF hn h m (hm.trans (by simp only [ρ]; rw [div_mul_eq_mul_div, one_mul]))
  exact ⟨live_of hF hδ h1 hb fun k y n v h m hm => long k y n v h m (hm.trans (by simp only [δ]; ring_nf; rfl)), long⟩

end CriticalFK.P2245
#print axioms CriticalFK.P2245.Gap2_of
