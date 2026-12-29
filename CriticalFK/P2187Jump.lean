import CriticalFK.P2187Tick

/-! P2187: a designated jump in the limit (`Env.kid`): the child is born on the side s, the finite steps are on this side and of this kind, and their sizes and the heights before them converge (`Lims`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P1153 (path tot G)
open P2036 (nd)
open P1644 (num sw len)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The two sides before and after a bridge. -/
theorem bridge_sides {B B' : SideLengths} {σ : F14.Side} {k : ℕ} (h : lengthStep B (.bridge σ k) = some B') (s : F14.Side) :
    P1311.sd B' (num s) + (if s = σ then k + 2 else 0) = P1311.sd B (num s) := by
  obtain ⟨l, r⟩ := B
  simp only [lengthStep] at h
  split_ifs at h with h1
  cases h
  cases s <;> cases σ <;> simp [P1311.sd, num, SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega

theorem face_sides {B B' : SideLengths} {σ : F14.Side} {runs : List ℕ} (h : lengthStep B (.face σ runs) = some B') (s : F14.Side) :
    P1311.sd B' (num s) + (if s = σ then 2 else 0) = P1311.sd B (num s) + if s = σ then runs.length else 0 := by
  obtain ⟨l, r⟩ := B
  simp only [lengthStep] at h
  split_ifs at h with h1
  cases h
  cases s <;> cases σ <;> simp [P1311.sd, num, SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega

/-- **The limit of the jump request i** at the caller A, whose tree name is b: the child n is born on the side s at the time τ, with the length L; f is true for a ring. -/
structure Lims (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest) (b : S12.Address) (f : Bool) (n : ℕ) (s : F14.Side) (τ : ℝ≥0) (L : ℝ) : Prop where
  picked : Picked (surfaceInput x ω) (mosaicRequests h) u i r b n s τ
  kid : Kid (surfaceInput x ω) b n s τ f L
  pos : 0 < L
  cut : ∀ e : Bool, cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u (if e then .afterJump i else .beforeJump i)) = (τ, e)
  height : sideVal (path (nd (surfaceInput x ω) b)) s τ = valAt (path (nd (surfaceInput x ω) b)) s (τ,false) + if f then L else -L
  jump : ∃ ε : ℚ, P1995.jumpOf r = some (f, ε) ∧ ∀ᶠ j in atTop, ∃ k e, mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (u.2[i]?.getD 0) = some (k, e) ∧
    ∀ z e', P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e' → e' = e ∧ (mosaicTrace (x.primary.finite j ω) r.address)[k]? = some e'
  before : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z e, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e →
    |((z.frame.sideList s).length : ℝ) / x.primary.scale j - valAt (path (nd (surfaceInput x ω) b)) s (τ,false)| ≤ ε
  bridge : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z e s' k, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e → e.step = .bridge s' k → f = false ∧ s' = s ∧ |(k : ℝ) / x.primary.scale j - L| ≤ ε
  face : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z e s' runs, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e → e.step = .face s' runs → f = true ∧ s' = s ∧
    |(runs.length : ℝ) / x.primary.scale j - L| ≤ ε ∧ |(runs.sum : ℝ) / x.primary.scale j - L| ≤ ε
  child : ∀ᶠ j in atTop, ∀ A' z e, P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A' i z e →
    mosaicCaller (x.primary.finite j ω) A' = finiteCaller (x.primary.finite j ω) (P598.kid b n)

theorem ev_of {P : ℕ → ℝ} {z : ℕ → ℝ} {l : ℝ} (h : Tendsto (fun j => z j / P j) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, |z j / P j - l| ≤ ε :=
  (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun j hj => by simpa [Real.dist_eq] using hj

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address}
include E

theorem kid {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (hf : P873.Follows x.primary ω r.address b) :
    ∃ f n s τ L, Lims x h ω u i r b f n s τ L := by
  obtain ⟨f, ε, I, τ, n, F⟩ := E.jump hr hj hf
  set v := surfaceInput x ω with hv
  have hb := E.node b
  have ht := E.tree b
  have g := E.base
  obtain ⟨l, hl⟩ := F.is
  obtain ⟨s, rfl⟩ : ∃ s, l = ix s := by fin_cases l; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
  obtain ⟨r', f', ε', q1, -, q3, -, hP', hB⟩ := id hl
  cases hr.symm.trans q1
  obtain ⟨rfl, rfl⟩ : f = f' ∧ ε = ε' := by have := F.kind.symm.trans q3; simpa using this
  obtain ⟨p, c, w1, w2, w3, w4, w5, w6⟩ := id hB
  cases Option.some.inj (hb.symm.trans w1)
  have hc : c = nd v (P598.kid b n) := Option.some.inj (w2.symm.trans (E.node _))
  have hsign : c.2.1 = f := by
    obtain ⟨τ', ⟨k', c', -, b2, b3, -⟩, -⟩ := hP'
    cases Option.some.inj (w2.symm.trans b2)
    exact b3
  obtain ⟨g0, g1⟩ := E.facts.jump_of hB
  have hL : |G (path (nd v b)) τ| = perimOf c := by rw [← g1, hc, E.facts.perim, P2066.kid_child]
  -- heights in the limit
  have left : ∀ s', Function.leftLim (sideVal (path (nd v b)) s') τ = valAt (path (nd v b)) s' (τ, false) := fun s' => rfl
  have height : sideVal (path (nd v b)) s τ = valAt (path (nd v b)) s (τ,false) + if f then perimOf c else -perimOf c := by
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, w4⟩
    have h7 := tendsto_nhds_unique w6 (P1311.cd_left (path (nd v b)) (ix s) τ)
    have e1 : Function.leftLim (P1311.cd (path (nd v b)) (ix s)) τ = valAt (path (nd v b)) s (τ,false) := rfl
    have e2 : sideOf (nd v b) (ix s) τ = sideVal (path (nd v b)) s τ := rfl
    rw [e1, e2, hsign] at h7
    rw [← h7]; cases f <;> simp
  have other : ∀ s', s' ≠ s → sideVal (path (nd v b)) s' τ = valAt (path (nd v b)) s' (τ,false) := fun s' hs' => by
    have h1 := E.facts.one b τ w5
    have h2 : P2036.jmp (path (nd v b)) (ix s) τ ≠ 0 := by
      intro h0
      have h3 : sideVal (path (nd v b)) s τ - valAt (path (nd v b)) s (τ,false) = 0 := h0
      rw [height] at h3
      cases f <;> simp at h3 <;> linarith
    have h4 : P2036.jmp (path (nd v b)) (ix s') τ = 0 := by
      cases s <;> cases s' <;> first | exact absurd rfl hs' | (simp only [ix] at h2 ⊢; tauto)
    exact sub_eq_zero.1 h4
  -- finite heights
  have t1 := P1374.at_tendsto g ht F.lands.at_
  have t2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / P1153.T x.primary j) atTop (𝓝 τ) := by
    have h3 := t1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (P1153.T_atTop g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]
  have l1 : ∀ s', Tendsto (fun j => (len x.primary ω b j (I j) (num s') : ℝ) / x.primary.scale j) atTop (𝓝 (valAt (path (nd v b)) s' (τ,false))) := fun s' => by
    have := P1644.lim_before g ht w5 g0 F.lands.at_ le_rfl t1 (.of_forall fun _ => le_rfl) (num s')
    rwa [← P1674.side_eq] at this
  have l2 : ∀ s', Tendsto (fun j => (len x.primary ω b j (I j + 1) (num s') : ℝ) / x.primary.scale j) atTop (𝓝 (sideVal (path (nd v b)) s' τ)) := fun s' => by
    have := P1644.lim_after g ht w5 g0 F.lands.at_ le_rfl t2 (.of_forall fun j => Nat.lt_succ_self _) (num s')
    rwa [← P1674.side_eq] at this
  -- what jumpAt sees
  have see : ∀ᶠ j in atTop, ∀ z e, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e → mosaicState (x.primary.finite j ω) r.address (I j) = some z ∧
      (mosaicTrace (x.primary.finite j ω) r.address)[I j]? = some e ∧ (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧
      (∀ s', (z.frame.sideList s').length = len x.primary ω b j (I j) (num s')) ∧ lengthStep (P1311.fs (x.primary.finite j ω) b (I j)) e.step = some (P1311.fs (x.primary.finite j ω) b (I j + 1)) := by
    filter_upwards [F.steps, hf] with j q1 q2 z e ⟨q3, q4⟩
    have q1' : requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u r.address (.beforeJump i) = I j := q1.1
    rw [q1'] at q3 q4
    have q5 := q4
    rw [P1374.trace_same q2] at q5
    refine ⟨q3, q4, q5, fun s' => ?_, ?_⟩
    · rw [len, ← P1311.state_sides q2 q3]; cases s' <;> rfl
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp q3
      have hd' := q2.symm.trans hd
      rw [P1311.fs_some hd', P1311.fs_some hd']
      refine P1153.sides_step _ d ?_
      simpa [requestTrace, hd'] using q5
  have size : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ z e, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e → |(stepSize e.step : ℝ) / x.primary.scale j - perimOf c| ≤ δ := fun δ hδ => by
    filter_upwards [see, F.lands.at_.size g ht hδ] with j q1 q2 z e q3
    rw [← hL]; exact q2 e (q1 z e q3).2.2.1
  have ring : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ z e s' runs, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e → e.step = .face s' runs →
      |(runs.length : ℝ) / x.primary.scale j - perimOf c| ≤ δ ∧ |(runs.sum : ℝ) / x.primary.scale j - perimOf c| ≤ δ := fun δ hδ => by
    filter_upwards [see, size _ (half_pos hδ), g.ring b _ (half_pos hδ), g.scale.eventually_gt_atTop 0] with j q1 q2 q3 hP z e s' runs q4 q5
    have h1 := q2 z e q4
    have h2 := q3 e (List.mem_of_getElem? (q1 z e q4).2.2.1) s' runs q5
    rw [q5] at h1
    simp only [stepSize, Nat.cast_max] at h1
    have h3 : |(runs.length : ℝ) / x.primary.scale j - runs.sum / x.primary.scale j| < δ / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hP, div_lt_iff₀ hP]; exact h2
    rw [abs_le] at h1
    rw [abs_lt] at h3
    rcases le_total (runs.length : ℝ) runs.sum with hm | hm
    · rw [max_eq_right hm] at h1
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_left hm] at h1
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  -- the side and the kind of the step
  have h8 : 0 < perimOf c / 8 := by linarith
  have kind : ∀ᶠ j in atTop, ∀ z e, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e →
      (∀ s' k, e.step = .bridge s' k → f = false ∧ s' = s) ∧ ∀ s' runs, e.step = .face s' runs → f = true ∧ s' = s := by
    have two : ∀ᶠ j in atTop, 2 / x.primary.scale j ≤ perimOf c / 8 := ((tendsto_const_nhds.div_atTop g.scale).eventually_lt_const h8).mono fun _ h => h.le
    filter_upwards [see, size _ h8, ring _ h8, two, ev_of (l1 .left) h8, ev_of (l1 .right) h8, ev_of (l2 .left) h8, ev_of (l2 .right) h8, g.scale.eventually_gt_atTop 0] with j q1 q2 q3 q4 a1 a2 a3 a4 hP z e hz
    have q5 := (q1 z e hz).2.2.2.2
    have q6 := q2 z e hz
    have a : ∀ s', |(len x.primary ω b j (I j) (num s') : ℝ) / x.primary.scale j - valAt (path (nd v b)) s' (τ,false)| ≤ perimOf c / 8 ∧ |(len x.primary ω b j (I j + 1) (num s') : ℝ) / x.primary.scale j - sideVal (path (nd v b)) s' τ| ≤ perimOf c / 8 := fun s' => by
      cases s'; exacts [⟨a1, a3⟩, ⟨a2, a4⟩]
    have h2P : 0 < 2 / x.primary.scale j := by positivity
    constructor
    · intro s' k hk
      rw [hk] at q5 q6
      have h1 := bridge_sides q5 s'
      simp only [ite_true] at h1
      have h2 : (len x.primary ω b j (I j + 1) (num s') : ℝ) / x.primary.scale j + (k / x.primary.scale j + 2 / x.primary.scale j) = (len x.primary ω b j (I j) (num s') : ℝ) / x.primary.scale j := by
        rw [← add_div, ← add_div]; congr 1; exact_mod_cast h1
      obtain ⟨b1, b2⟩ := a s'
      change |(k : ℝ) / _ - _| ≤ _ at q6
      rw [abs_le] at b1 b2 q6
      have hs : s' = s := by
        by_contra hs
        have := other s' hs
        linarith [b1.1, b1.2, b2.1, b2.2, q6.1, q6.2]
      subst hs
      refine ⟨?_, rfl⟩
      by_contra hf
      have : f = true := by simpa using hf
      rw [this] at height
      simp only [ite_true] at height
      linarith [b1.1, b1.2, b2.1, b2.2, q6.1, q6.2]
    · intro s' runs hk
      have q7 := (q3 z e s' runs hz hk).1
      rw [hk] at q5
      have h1 := face_sides q5 s'
      simp only [ite_true] at h1
      have h2 : (len x.primary ω b j (I j + 1) (num s') : ℝ) / x.primary.scale j + 2 / x.primary.scale j = (len x.primary ω b j (I j) (num s') : ℝ) / x.primary.scale j + runs.length / x.primary.scale j := by
        rw [← add_div, ← add_div]; congr 1; exact_mod_cast h1
      obtain ⟨b1, b2⟩ := a s'
      rw [abs_le] at b1 b2 q7
      have hs : s' = s := by
        by_contra hs
        have := other s' hs
        linarith [b1.1, b1.2, b2.1, b2.2, q7.1, q7.2]
      subst hs
      refine ⟨?_, rfl⟩
      by_contra hf
      have : f = false := by simpa using hf
      rw [this] at height
      simp only [Bool.false_eq_true, ite_false] at height
      linarith [b1.1, b1.2, b2.1, b2.2, q7.1, q7.2]
  refine ⟨f, n, s, τ, perimOf c, ⟨⟨hr, E.name hf, hl⟩, ⟨hB, c, w2, hsign, rfl⟩, w3, E.jump_cut hf hr rfl hj F, height, ⟨ε, F.kind, ?_⟩, fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_, ?_⟩⟩
  · filter_upwards [see, F.step] with j q1 ⟨e, q2⟩
    refine ⟨I j, e, q2, fun z e' q3 => ?_⟩
    have q4 := (q1 z e' q3).2.1
    refine ⟨?_, q4⟩
    unfold mosaicJump at q2
    obtain ⟨k, k1, k2⟩ := Option.bind_eq_some_iff.1 q2
    obtain ⟨e'', k3, k4⟩ := Option.bind_eq_some_iff.1 k2
    cases k4
    exact Option.some.inj (q4.symm.trans k3)
  · filter_upwards [see, ev_of (l1 s) hδ] with j q1 q2 z e q3
    rw [(q1 z e q3).2.2.2.1 s]; exact q2
  · filter_upwards [kind, size δ hδ] with j q1 q2 z e s' k q3 q4
    obtain ⟨a1, a2⟩ := (q1 z e q3).1 s' k q4
    have := q2 z e q3
    rw [q4] at this
    exact ⟨a1, a2, this⟩
  · filter_upwards [kind, ring δ hδ] with j q1 q2 z e s' runs q3 q4
    obtain ⟨a1, a2⟩ := (q1 z e q3).2 s' runs q4
    exact ⟨a1, a2, q2 z e s' runs q3 q4⟩
  · have H := E.fit.sam.fine
    obtain ⟨I', σ, c0, c1, c2⟩ := P1483.kid_step H.base H.full ht n
    obtain rfl : τ = σ := E.facts.tree.ties b τ σ g0 (g1.symm.trans (P1848.kid_perim H ht c1 c2).symm)
    filter_upwards [see, c2, F.lands.at_.same g ht c1, hf] with j q1 ⟨e', d, q2, q3, q4⟩ q5 q6 A' z e ⟨q7, d', q8, q9⟩
    have q10 := (q1 z e q7).2.2.1
    rw [q5, q2] at q10
    cases q10
    cases (q8.symm.trans q6).trans q3
    rw [q9, P2066.kid_child, q4]

end Env
end CriticalFK.P2187
