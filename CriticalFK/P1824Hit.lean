import CriticalFK.P1824Window
import CriticalFK.P1824Read
import CriticalFK.P1824Sample

/-! P1824: every point of the cell of a sweep or of a terminal is near a late positive node which this piece owns. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 S08 P1153 P1159 P1374 P1484

variable {Ω : Type} [MeasurableSpace Ω]

/-- The piece number i owns the disk at l. -/
def Owns (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (l : S12.Address) : Prop :=
  ∃ d, finiteCaller x l = some d ∧ (Owned c P l i (x, m) ∨ Kept x P (mosaicRequests c.key.requests) m d.disk i)

theorem Owns.mono {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} {l l' : S12.Address} {d d'}
    (h : Owns c x P m i l) (hd : finiteCaller x l = some d) (hd' : finiteCaller x l' = some d')
    (hs : range d'.disk.dart ⊆ range d.disk.dart) : Owns c x P m i l' := by
  obtain ⟨_, h1, h2⟩ := h
  cases h1.symm.trans hd
  refine ⟨d', hd', h2.imp ?_ ?_⟩
  · rintro ⟨_, q, h3, h4, h5, e, h6, h7⟩
    cases hd.symm.trans h3
    exact ⟨d', q, hd', h4, h5, e, h6, hs.trans h7⟩
  · rintro ⟨n, u, h3, h4⟩
    exact ⟨n, u, h3, hs.trans h4⟩

theorem real_legal {x : RawSurfaceData Ω} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks} (hR : Real x c (ω, m)) :
    P1311.Legal x.primary ω m c.key.requests := hR.mono fun _ h => h.1.2.1

/-- **The first child.** -/
theorem first_child {x : RawSurfaceData Ω} {ω : Ω} (H : P1587.Fine x.primary ω) {m : MosaicMarks}
    (hq : P1160.Quiet (x.primary.limit ω) m) {c : FiniteChartCode} (hR : Real x c (ω, m)) {i : ℕ} {r : MosaicRequest}
    (hr : (mosaicRequests c.key.requests)[i]? = some r) (hs : Solid r) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {z : ℕ → ST1.Sphere} (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ x.primary.placement ω (J N) ''
      (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell)
    {ε : ℝ} (hε : 0 < ε) : ∃ A, ∀ᶠ N in (V : Filter ℕ), Owns c (x.primary.finite (J N) ω) (x.primary.scale (J N)) m i A ∧
      ∃ w ∈ finitePrimaryCell x.primary ω (J N) A, dist (z N) w < ε := by
  have hl := real_legal hR
  have hpos := hl.positive
  have hV := hl.at hr
  cases r with
  | sweep n t u =>
    obtain ⟨a, v, ha, hf⟩ := follow H.base n (hV.mono fun j hj => P1311.state_caller hj.2.1)
    have G0 := P1160.node_good H.good ha
    obtain ⟨f, s, hf1, -, hf2⟩ := P1160.end_of H.base H.good ha hf hpos hq (hV.mono fun j hj => hj.2.2.2.1)
    obtain ⟨k, τ, hk1, -, hk2⟩ := P1160.end_of H.base H.good ha hf hpos hq (hV.mono fun j hj => hj.2.2.2.2.1)
    have hτ : (τ : ℝ) ≤ (life v).toReal := P1160.end_life H.base ha hf hk1 (by
      filter_upwards [hV, hk2] with j h1 h2
      rw [← h2]; exact h1.2.2.1)
    obtain ⟨A, hA⟩ := window_hit H.base H.flags H.sweep ha hf1 hk1 (P1160.top_of hτ)
      (fun u' τ' h1 h2 => G0.jumps h1 ((NNReal.coe_le_coe.2 h2).trans hτ)) hε hJ (z := z) (by
        filter_upwards [hz, hJ.eventually hf, hJ.eventually hf2, hJ.eventually hk2] with N h1 h2 h3 h4
        rwa [sweep_eq h2, h3, h4] at h1)
    refine ⟨A, ?_⟩
    filter_upwards [hA, hJ.eventually hf, hJ.eventually hf2, hJ.eventually hk2] with N ⟨l, e, d, q1, q2, q3, q4, q5, y, hy, hd⟩ h2 h3 h4
    refine ⟨⟨_, q5, Or.inl ⟨_, _, q5, piece_at hr, by rw [P562.readMosaicPiece_request]; rfl, e, ?_, by rw [P505.detachedCaller_disk]⟩⟩,
      _, by rw [kid_cell q5]; exact mem_image_of_mem _ hy, hd⟩
    change e ∈ ((mosaicTrace (x.primary.finite (J N) ω) n).drop (requestStep _ _ _ _ n t)).take
      (requestStep _ _ _ _ n u - requestStep _ _ _ _ n t)
    rw [h3, h4, trace_same h2]
    refine List.mem_of_getElem? (i := l - f (J N)) ?_
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' q1]
    exact q3
  | terminal n t =>
    obtain ⟨a, v, ha, hf⟩ := follow H.base n (hV.mono fun j hj => P1311.state_caller hj.2.1)
    have G0 := P1160.node_good H.good ha
    obtain ⟨f, s, hf1, hne, hf2⟩ := P1160.end_of H.base H.good ha hf hpos hq (hV.mono fun j hj => hj.2.2.2.1)
    have hst : ∀ᶠ j in atTop, (mosaicState (x.primary.finite j ω) n (f j)).isSome := by
      filter_upwards [hV, hf2] with j h1 h2
      rw [← h2]; exact h1.2.1
    have hlt : (s : ℝ) < (life v).toReal := (P1160.end_life H.base ha hf hf1 hst).lt_of_ne hne
    obtain ⟨A, hA⟩ := survivor_hit H.base H.flags H.sweep H.stop ha hf (fun u' τ' h1 h2 => G0.jumps h1 h2) hf1 hlt hε hJ (z := z) (by
      filter_upwards [hz, hJ.eventually hf, hJ.eventually hf2, hJ.eventually hst] with N h1 h2 h3 h4
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h4
      refine ⟨y, by rwa [P873.state_same h2] at hy, ?_⟩
      change z N ∈ _ '' ((mosaicState (x.primary.finite (J N) ω) n (requestStep _ _ _ _ n t)).map
        (fun z : PeelState (ST1.representative (x.primary.finite (J N) ω).2.1.1.1) => z.disk.cell)).getD ∅ at h1
      rwa [h3, hy] at h1)
    refine ⟨A, ?_⟩
    filter_upwards [hA, hJ.eventually hf, hJ.eventually hf2, hJ.eventually hst] with N ⟨l, e, d, q1, q3, q4, q5, y, hy, hd⟩ h2 h3 h4
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h4
    refine ⟨⟨_, q5, Or.inr ⟨n, t, hr, ?_⟩⟩, _, by rw [kid_cell q5]; exact mem_image_of_mem _ hy, hd⟩
    change _ ⊆ ((mosaicState (x.primary.finite (J N) ω) n (requestStep _ _ _ _ n t)).map fun z => range z.disk.dart).getD ∅
    rw [h3, hw]
    obtain ⟨c', hc'⟩ := P1311.state_caller h4
    rw [← trace_same h2] at q3
    obtain ⟨w', hw', -, -, hsp, -⟩ := P872.step_data hc' q3
    rw [P505.detachedCaller_disk]
    exact hsp.child.trans (P872.state_anti hc' q1 hw hw').2
  | _ => exact hs.elim

theorem length_child (a : S12.Address) (i : ℕ) : a.length ≤ (P873.child a i).length ∧ P873.child a i ≠ [] := by
  unfold P873.child
  split_ifs with h
  · simp [h]
  · simp

theorem length_below (a e : S12.Address) : e.length ≤ (P598.below' a e).length := by
  unfold P598.below'
  split_ifs with h
  · cases e <;> simp
  · simp

theorem side_length_le (a : S12.Address) : (P661.sideOf a).2.length ≤ a.length ∧ a.length ≤ (P661.sideOf a).2.length + 1 := by
  rcases a with _ | ⟨_ | i, l⟩ <;> simp [P661.sideOf]

theorem below_below (a b e : S12.Address) (hb : b ≠ []) : P598.below' (P598.below' a b) e = P598.below' a (b ++ e) := by
  unfold P598.below'
  by_cases ha : a = []
  · cases b with
    | nil => exact absurd rfl hb
    | cons i t => simp [ha]
  · simp [ha]

/-- Long addresses have large codes. -/
theorem long_large (n : ℕ) : ∃ k, ∀ e : S12.Address, k ≤ e.length → n ≤ Encodable.encode e := by
  have hfin : {e : S12.Address | Encodable.encode e < n}.Finite := (finite_lt_nat n).preimage Encodable.encode_injective.injOn
  obtain ⟨k, hk⟩ := (hfin.image List.length).bddAbove
  refine ⟨k + 1, fun e he => ?_⟩
  by_contra h
  have := hk (mem_image_of_mem _ (show e ∈ {e : S12.Address | Encodable.encode e < n} from not_le.1 h))
  omega

theorem caller_of_valid {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}
    (h : (readMosaicPiece x P q m i r).Valid P q m) : ∃ d, mosaicCaller x r.address = some d := by
  have hv := h.2.1
  cases r with
  | bridge b ε | face b ε | chunk b ε t u =>
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    split at hv
    · simp at hv
    · exact P1311.state_caller hv
  | _ => exact P1311.state_caller hv

/-- The disk at l has no request in it. -/
def Free (c : FiniteChartCode) (x : PalmSample) (l : S12.Address) : Prop :=
  ∀ d, finiteCaller x l = some d → ∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller x q.address = some e →
    ¬ range e.disk.dart ⊆ range d.disk.dart

/-- Disks at long addresses have no request in them. -/
theorem free_long {x : RawSurfaceData Ω} {ω : Ω} (H : P1587.Fine x.primary ω) {m : MosaicMarks} {c : FiniteChartCode}
    (hR : Real x c (ω, m)) : ∃ k, ∀ e : S12.Address, k ≤ e.length → ∀ᶠ j in atTop, Free c (x.primary.finite j ω) e := by
  have hl := real_legal hR
  have h1 : ∀ q ∈ mosaicRequests c.key.requests, ∃ k, ∀ e : S12.Address, k ≤ e.length → ∀ᶠ j in atTop,
      ∀ d, finiteCaller (x.primary.finite j ω) e = some d → ∀ f, mosaicCaller (x.primary.finite j ω) q.address = some f →
        ¬ range f.disk.dart ⊆ range d.disk.dart := by
    intro q hq
    by_cases hc : ∀ᶠ j in atTop, ∃ f, mosaicCaller (x.primary.finite j ω) q.address = some f
    swap
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
      exact absurd ((hl.at hi).mono fun j hj => caller_of_valid hj) hc
    obtain ⟨a, v, ha, hf⟩ := follow H.base q.address hc
    refine ⟨a.length + 2, fun e he => ?_⟩
    filter_upwards [hf, H.full a, H.full (P873.child a 0), H.full (P873.child a 1)] with j h1 ⟨f', h2, h3⟩ ⟨k0, h4, h5⟩ ⟨k1, h6, h7⟩ d hd f hf hs
    rw [h1] at hf
    have h8 := under_of_sub hf (by cases h2.symm.trans hf; exact h3) (fun i hi => by
      interval_cases i
      · exact ⟨k0, h4, h5⟩
      · exact ⟨k1, h6, h7⟩) hd hs
    have h9 := h8.2.length_le
    have e1 : (P661.sideOf a).2.length ≤ a.length := (side_length_le a).1
    have e2 : e.length ≤ (P661.sideOf e).2.length + 1 := (side_length_le e).2
    omega
  have h2 : ∃ k, ∀ q ∈ (mosaicRequests c.key.requests).toFinset, ∀ e : S12.Address, k ≤ e.length → ∀ᶠ j in atTop,
      ∀ d, finiteCaller (x.primary.finite j ω) e = some d → ∀ f, mosaicCaller (x.primary.finite j ω) q.address = some f →
        ¬ range f.disk.dart ⊆ range d.disk.dart := by
    choose! k hk using h1
    refine ⟨(mosaicRequests c.key.requests).toFinset.sup k, fun q hq e he => hk q (List.mem_toFinset.1 hq) e ?_⟩
    exact (Finset.le_sup hq).trans he
  obtain ⟨k, hk⟩ := h2
  refine ⟨k, fun e he => ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 fun q hq => hk q hq e he] with j h d hd q hq f hf
  exact h q (List.mem_toFinset.2 hq) d hd f hf

/-- **Every point of a sweep or of a terminal is near a late positive node which the piece owns.** -/
theorem near_node {x : RawSurfaceData Ω} {ω : Ω} (S : Sample x ω) {m : MosaicMarks}
    (hq : P1160.Quiet (x.primary.limit ω) m) {c : FiniteChartCode} (hR : Real x c (ω, m)) {i : ℕ} {r : MosaicRequest}
    (hr : (mosaicRequests c.key.requests)[i]? = some r) (hs : Solid r) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {z : ℕ → ST1.Sphere} (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ x.primary.placement ω (J N) ''
      (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) : ∃ e, n ≤ Encodable.encode e ∧ P1822.Node (x.primary.limit ω).tree e ∧
      (∀ᶠ j in atTop, Free c (x.primary.finite j ω) e) ∧
      ∀ᶠ N in (V : Filter ℕ), Owns c (x.primary.finite (J N) ω) (x.primary.scale (J N)) m i e ∧
        ∀ w ∈ finitePrimaryCell x.primary ω (J N) e, dist (z N) w < ε := by
  have H := S.fine
  obtain ⟨A, hA⟩ := first_child H hq hR hr hs hJ hz (show 0 < ε / 3 by positivity)
  obtain ⟨K, hK⟩ := S.small (ε / 3) (by positivity)
  obtain ⟨k1, hk1⟩ := long_large K
  obtain ⟨k2, hk2⟩ := long_large n
  obtain ⟨k3, hk3⟩ := free_long H hR
  choose! w hw using fun N (h : Owns c (x.primary.finite (J N) ω) (x.primary.scale (J N)) m i A ∧
      ∃ w ∈ finitePrimaryCell x.primary ω (J N) A, dist (z N) w < ε / 3) => h.2
  obtain ⟨e, he, hd⟩ := H.deep hJ (k1 + k2 + k3 + 2) A w (hA.mono fun N h => (hw N h).1) (ε / 3) (by positivity)
  set B := P598.below' A e with hB
  have hBl : k1 + k2 + k3 + 2 ≤ B.length := he ▸ length_below A e
  obtain ⟨n', w', h1, h2⟩ := S.kid B
  have h3 := (length_child B n').1
  refine ⟨P873.child B n', hk2 _ (by omega), ⟨(length_child B n').2, fun h => by rw [h] at h3; simp at h3; omega, w', h1, h2⟩,
    hk3 _ (by omega), ?_⟩
  filter_upwards [hA, hd, hJ.eventually (hK B (hk1 _ (by omega))), hJ.eventually (H.full (P873.child B n')),
    hJ.eventually (H.full A)] with N g1 ⟨u, hu, hu'⟩ g3 ⟨d, g4, g5⟩ ⟨d', g6, g7⟩
  have hcb : P598.below' B [n'] = P873.child B n' := by
    rw [← P1587.below_child, P1587.below_nil]
  have hcA : P598.below' A (e ++ [n']) = P873.child B n' := by
    rw [← hcb, hB, below_below _ _ _ (by rintro rfl; simp at he)]
  refine ⟨g1.1.mono g6 g4 ?_, fun y hy => ?_⟩
  · have q := P560.finiteCaller_below (x.primary.finite (J N) ω) A (e ++ [n'])
    rw [P1587.below_eq, hcA, g4, g6, Option.bind_some] at q
    exact P1587.descend_sub _ q.symm
  · have hy' : y ∈ finitePrimaryCell x.primary ω (J N) B := by
      rw [← hcb] at hy; exact P1587.cell_below _ _ _ _ _ hy
    have := g3 u hu y hy'
    linarith [dist_triangle4 (z N) (w N) u y, (hw N g1).2]

end CriticalFK.P1824
#print axioms CriticalFK.P1824.near_node
