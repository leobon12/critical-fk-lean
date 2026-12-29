import CriticalFK.P2142Seat
import CriticalFK.P2142Window
import CriticalFK.P1374Touch
import CriticalFK.P1587Descend

/-! P2142: what a caller takes off between two listed births lies near children which are born between the two (`gone`), and the last survivor is
near children which are born after the last listed birth (`stay`). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153 P1159 P1163 P560 P1696 P1471 P1374

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}
  {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {w v : S12.PrimaryNode} {l : S12.Address}
  {f : ℕ → ℕ} {θ : ℝ≥0} {κ : ℕ → ℕ} {I : ℕ → ℕ → ℕ} {τ : ℕ → ℝ≥0} {L S : Set ℕ}

theorem Seat.strict (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) {r r' : ℕ} (h : τ r < τ r') : ∀ᶠ j in atTop, I r j < I r' j :=
  lt_ev K.good.base tendsto_id (at_tendsto K.good.base T.node (T.at' r)) (at_tendsto K.good.base T.node (T.at' r')) (NNReal.coe_lt_coe.2 h)

theorem Seat.mono (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) {r r' : ℕ} (h : τ r ≤ τ r') : ∀ᶠ j in atTop, I r j ≤ I r' j := by
  rcases h.lt_or_eq with h | h
  · exact (T.strict K h).mono fun j h => h.le
  · have h1 := T.at' r
    rw [h] at h1
    exact (h1.same K.good.base T.node (T.at' r')).mono fun j h => h.le

theorem Seat.after (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) (r : ℕ) : ∀ᶠ j in atTop, f j < I r j :=
  lt_ev K.good.base tendsto_id (T.stop.tendsto K.good.base T.node) (at_tendsto K.good.base T.node (T.at' r)) (NNReal.coe_lt_coe.2 (T.late r))

theorem Seat.in_life (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) (r : ℕ) : (τ r : ℝ) < (life v).toReal :=
  (K.good.jumps T.node).last _ (T.jump r)

/-- The first step of the stretch after the births in S. -/
theorem left_end (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) (hS : S.Finite) : ∃ (F : ℕ → ℕ) (s : ℝ≥0),
    End (seqData P x t H) () l v F s ∧ (s : ℝ) < (life v).toReal ∧ (∀ᶠ j in atTop, f j ≤ F j) ∧ (∀ᶠ j in atTop, ∀ i ∈ S, I i j < F j) ∧
      ((S = ∅ ∧ F = f ∧ s = θ) ∨ ∃ i ∈ S, (∀ j, F j = I i j + 1) ∧ s = τ i) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨f, θ, T.stop, T.early, .of_forall fun _ => le_rfl, .of_forall fun _ i hi => hi.elim, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨i, hi, hmax⟩ := exists_max_image S τ hS hne
    refine ⟨fun j => I i j + 1, τ i, .inr ⟨T.jump i, I i, 1, le_rfl, T.at' i, .of_forall fun j => rfl⟩, T.in_life K i, ?_, ?_, .inr ⟨i, hi, fun j => rfl, rfl⟩⟩
    · filter_upwards [T.after K i] with j h using by omega
    · refine (eventually_all_finite hS).2 fun i' hi' => ?_
      filter_upwards [T.mono K (hmax i' hi')] with j h using Nat.lt_succ_of_le h

/-- q is near the child number κ r. -/
def ByKid (x : ℕ → PalmSample) (H : ∀ j, Placement (x j)) (A : S12.Address) (ε : ℝ) (j : ℕ) (q : ST1.Sphere) : Prop :=
  ∃ d, finiteCaller (x j) A = some d ∧ ∃ y ∈ d.disk.cell, dist q (H j y) < ε

/-- A child which is found between the births in S and the other listed births. -/
theorem core (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) (hS : S ⊆ L) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop)
    {F : ℕ → ℕ} (hF : ∀ᶠ j in atTop, f j ≤ F j) (hF' : ∀ᶠ j in atTop, ∀ i ∈ S, I i j < F j) {n : ℕ} {z : ℕ → ST1.Sphere} {ε : ℝ}
    (h : ∀ᶠ N in (V : Filter ℕ), ∃ i e ca, F N ≤ i ∧ (∀ i' ∈ L \ S, i < I i' N) ∧ (requestTrace (x N) l)[i]? = some e ∧ finiteCaller (x N) l = some ca ∧
      finiteCaller (x N) (P873.child l n) = some (detachedCaller (x N).2.1 ca e) ∧ ∃ y ∈ e.child.cell, dist (z N) (H N y) < ε) :
    ∃ r, r ∉ L ∧ {i | i ∈ L ∧ τ i < τ r} = S ∧ ∀ᶠ N in (V : Filter ℕ), ByKid x H (P873.child l (κ r)) ε N (z N) := by
  have g := K.good.base
  obtain ⟨I', -, -, -, hI'⟩ := P1483.kid_step g K.good.full T.node n
  have hI' : Cuts x l n I' := hI'
  -- the step of the child is known
  have same : ∀ᶠ N in (V : Filter ℕ), F N ≤ I' N ∧ (∀ i' ∈ L \ S, I' N < I i' N) ∧ ByKid x H (P873.child l n) ε N (z N) := by
    filter_upwards [h, hV hI', hV (K.good.full (P873.child l n))] with N ⟨i, e, ca, h1, h2, h3, h4, h5, y, hy, hd⟩ ⟨e', ca', q1, q2, q3⟩ ⟨d, q4, q5⟩
    have q4 : finiteCaller (x N) (P873.child l n) = some d := q4
    cases h4.symm.trans q2
    have h6 := congrArg FanCaller.disk (Option.some.inj (h5.symm.trans q3))
    have h7 := congrArg FanCaller.disk (Option.some.inj (h5.symm.trans q4))
    rw [P505.detachedCaller_disk] at h7
    rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at h6
    rw [← h7] at q5
    obtain rfl := step_eq h3 q1 q5 subset_rfl (by rw [h6])
    exact ⟨h1, h2, _, h5, y, by rw [P505.detachedCaller_disk]; exact hy, hd⟩
  have hk : Kept x l f n := by
    rcases kept_or K.good T.node T.stop n hI' with h1 | h1
    · exact h1.1
    · obtain ⟨N, h2, h3, h4⟩ := (same.and (hV (h1.2.and hF))).exists
      have := h2.1
      omega
  obtain ⟨r, rfl⟩ := T.all n hk
  have hr := P1694.cuts_same K.good.full (T.cut r) hI'
  have same' : ∀ᶠ N in (V : Filter ℕ), (∀ i ∈ S, I i N < I r N) ∧ (∀ i ∈ L \ S, I r N < I i N) := by
    filter_upwards [same, hV hr, hV hF'] with N ⟨h1, h2, _⟩ h3 h4
    rw [h3]
    exact ⟨fun i hi => (h4 i hi).trans_le h1, h2⟩
  have hrL : r ∉ L := fun hr => by
    obtain ⟨N, h1, h2⟩ := same'.exists
    by_cases hr' : r ∈ S
    · exact lt_irrefl _ (h1 r hr')
    · exact lt_irrefl _ (h2 r ⟨hr, hr'⟩)
  refine ⟨r, hrL, ?_, same.mono fun N h => h.2.2⟩
  ext i
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ⟨hS h1, ?_⟩⟩
  · by_contra h3
    obtain ⟨N, ⟨_, h4⟩, h5⟩ := (same'.and (hV (T.strict K h2))).exists
    exact lt_asymm h5 (h4 i ⟨h1, h3⟩)
  · by_contra h3
    obtain ⟨N, ⟨h4, -⟩, h5⟩ := (same'.and (hV (T.mono K (not_lt.1 h3)))).exists
    exact absurd (h4 i h1) (not_lt.2 h5)

/-- **The last survivor** is near children which are born after all listed births. -/
theorem stay (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (hL : L.Finite) {V : Ultrafilter ℕ}
    (hV : (V : Filter ℕ) ≤ atTop) (hS : S ⊆ L) (hLS : L \ S = ∅) {F : ℕ → ℕ} {s : ℝ≥0} (hE : End (seqData P x t H) () l v F s) (hs : (s : ℝ) < (life v).toReal)
    (hF : ∀ᶠ j in atTop, f j ≤ F j) (hF' : ∀ᶠ j in atTop, ∀ i ∈ S, I i j < F j) {z : ℕ → ST1.Sphere} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ᶠ N in (V : Filter ℕ), ∃ y, requestState (x N) l (F N) = some y ∧ z N ∈ H N '' y.disk.cell) :
    ∃ r, r ∉ L ∧ {i | i ∈ L ∧ τ i < τ r} = S ∧ ∀ᶠ N in (V : Filter ℕ), ByKid x H (P873.child l (κ r)) ε N (z N) := by
  have G0 := K.good.jumps T.node
  obtain ⟨n', hn'⟩ := P1640.name_exists (fun a => P1160.present_all hR.good a) hR.requests l
  obtain ⟨n, hn⟩ := survivor_in (p := seqData P x t H) (ω := ()) K.good.base hR.flags hR.sweep hR.stop T.node hn' (fun u σ h1 h2 => G0.jumps h1 h2) hE hs hε
    (J := id) hV hz
  refine core (n := n) K T hS hV hF hF' (hn.mono fun N ⟨i, e, ca, h1, h2, h3, h4, h5⟩ => ?_)
  exact ⟨i, e, ca, h1, fun i' hi' => absurd hi' (hLS ▸ notMem_empty i'), h2, h3, h4, h5⟩

/-- **What a step takes off** is near children which are born in the same stretch. -/
theorem gone (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (hL : L.Finite) {V : Ultrafilter ℕ}
    (hV : (V : Filter ℕ) ≤ atTop) {M : ℕ → ℕ} {z : ℕ → ST1.Sphere} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ N in (V : Filter ℕ), f N ≤ M N ∧ (∀ i ∈ L, I i N ≠ M N) ∧ z N ∈ H N '' exploredCell (x N) l (M N) (M N + 1)) :
    ∃ r, r ∉ L ∧ (∀ᶠ N in (V : Filter ℕ), {i | i ∈ L ∧ τ i < τ r} = {i | i ∈ L ∧ I i N < M N}) ∧
      ∀ᶠ N in (V : Filter ℕ), ByKid x H (P873.child l (κ r)) ε N (z N) := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = {i | i ∈ L ∧ ∀ᶠ N in (V : Filter ℕ), I i N < M N} := ⟨_, rfl⟩
  have hS : S ⊆ L := by rw [hSdef]; exact fun i hi => hi.1
  have hSL := hL.subset hS
  have h1 : ∀ᶠ N in (V : Filter ℕ), ∀ i ∈ L, (i ∈ S ↔ I i N < M N) := by
    refine (eventually_all_finite hL).2 fun i hi => ?_
    by_cases hi' : ∀ᶠ N in (V : Filter ℕ), I i N < M N
    · exact hi'.mono fun N hN => ⟨fun _ => hN, fun _ => by rw [hSdef]; exact ⟨hi, hi'⟩⟩
    · exact (Ultrafilter.eventually_not.2 hi').mono fun N hN => ⟨fun h => absurd (by rw [hSdef] at h; exact h.2) hi', fun h => absurd h hN⟩
  have hset : ∀ᶠ N in (V : Filter ℕ), S = {i | i ∈ L ∧ I i N < M N} := h1.mono fun N hN => by
    ext i; exact ⟨fun hi => ⟨hS hi, (hN i (hS hi)).1 hi⟩, fun hi => (hN i hi.1).2 hi.2⟩
  suffices hsuff : ∃ r, r ∉ L ∧ {i | i ∈ L ∧ τ i < τ r} = S ∧ ∀ᶠ N in (V : Filter ℕ), ByKid x H (P873.child l (κ r)) ε N (z N) by
    obtain ⟨r, q1, q2, q3⟩ := hsuff
    exact ⟨r, q1, hset.mono fun N hN => q2.trans hN, q3⟩
  obtain ⟨F, s, hE, hs, hF, hF', hform⟩ := left_end K T hSL
  have hFM : ∀ᶠ N in (V : Filter ℕ), F N ≤ M N := by
    rcases hform with ⟨-, rfl, -⟩ | ⟨i, hi, hFi, -⟩
    · exact h.mono fun N h => h.1
    · filter_upwards [h1] with N h2
      rw [hFi]; exact (h2 i (hS hi)).1 hi
  have G0 := K.good.jumps T.node
  rcases (L \ S).eq_empty_or_nonempty with hLS | hne
  · refine stay K hR T hL hV hS hLS hE hs hF hF' hε ?_
    obtain ⟨n', hn'⟩ := P1640.name_exists (fun a => P1160.present_all hR.good a) hR.requests l
    have hn' : ∀ᶠ j in atTop, mosaicCaller (x j) n' = finiteCaller (x j) l := hn'
    filter_upwards [h, hFM, hV hn'] with N ⟨_, _, hz⟩ h3 h4
    obtain ⟨y, ⟨i, e, h5, h6, h7, h8⟩, h9⟩ := hz
    obtain rfl : i = M N := by omega
    have hF1 : ∃ y0, requestState (x N) l (F N) = some y0 := by
      cases hc : finiteCaller (x N) l with
      | none => simp [requestTrace, hc] at h7
      | some ca =>
        have hlen := (List.getElem?_eq_some_iff.1 h7).1
        simp only [requestTrace, hc, Option.map_some, Option.getD_some] at hlen
        by_cases h0 : F N = 0
        · simp [requestState, hc, h0]
        · simp [requestState, hc, h0, List.getElem?_eq_getElem (show F N - 1 < (callerTrace (x N).2.1 ca).length by omega)]
    obtain ⟨y0, hy0⟩ := hF1
    obtain ⟨z', g1, g2, g3⟩ := P1484.child_sub h4 h3 hy0 h7
    refine ⟨y0, hy0, y, g3 ?_, h9⟩
    rcases h8 with h8 | ⟨z'', h8, h10⟩
    · exact g2 h8
    · cases g1.symm.trans h8
      obtain ⟨q1, q2, -⟩ := request_fair h8 h7
      exact exposed_sub q2 q1 h10
  · obtain ⟨i1, hi1, hmin⟩ := exists_min_image (L \ S) τ (hL.subset diff_subset) hne
    have hE' : End (seqData P x t H) () l v (I i1) (τ i1) := .inr ⟨T.jump i1, I i1, 0, zero_le_one, T.at' i1, .of_forall fun j => rfl⟩
    have hle : ∀ᶠ j in atTop, ∀ i ∈ L \ S, I i1 j ≤ I i j := (eventually_all_finite (hL.subset diff_subset)).2 fun i hi => T.mono K (hmin i hi)
    obtain ⟨n, hn⟩ := window_in (p := seqData P x t H) (ω := ()) K.good.base hR.flags hR.sweep T.node hE hE' (P1694.top_of (T.in_life K i1))
      (fun u σ h2 h3 => G0.jumps h2 ((NNReal.coe_le_coe.2 h3).trans (T.in_life K i1).le)) hε (J := id) hV (z := z) (by
        filter_upwards [h, h1, hFM] with N ⟨_, h2, y, ⟨i, e, h5, h6, h7⟩, h9⟩ h3 h4
        have h8 : ¬ I i1 N < M N := fun h => hi1.2 ((h3 i1 hi1.1).2 h)
        have h10 := h2 i1 hi1.1
        exact ⟨y, ⟨i, e, h4.trans h5, by change i < I i1 N; omega, h7⟩, h9⟩)
    refine core (n := n) K T hS hV hF hF' ?_
    filter_upwards [hn, hV hle] with N ⟨i, e, ca, h2, h3, h4, h5, h6, h7⟩ h8
    exact ⟨i, e, ca, h2, fun i' hi' => lt_of_lt_of_le h3 (h8 i' hi'), h4, h5, h6, h7⟩

end CriticalFK.P2142
#print axioms CriticalFK.P2142.stay
#print axioms CriticalFK.P2142.gone
