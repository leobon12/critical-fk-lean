import CriticalFK.P873Ready

/-! P873: `BlockSteps`: the explicit schedule of one caller is a `StepChart` at every sample
(the former third piece of the plan). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

section
variable {g : ℕ → ℕ → ℕ} {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut}
  {u : Seeds} {b e : ℕ → ℕ} {c : FanCaller (ST1.representative x.2.1.1.1)}
  (R : Ready g x P n a κ κ' D cuts u b e c)
include R

theorem Ready.valid (i : ℕ) (r : MosaicRequest) (hr : (keyedBlock g n κ D cuts).q[i]? = some r) :
    ((keyedBlock g n κ D cuts).piece x P u i r).Valid P (keyedBlock g n κ D cuts).q
      (u, (keyedBlock g n κ D cuts).l) := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hlen : ∀ m, m < cuts.length → e (m + 1) ≤ e cuts.length := fun m hm =>
    hmono _ _ hm le_rfl
  have hreq : ∀ i r, (B.piece x P u i r).request = r := fun i r => read_request ..
  cases hat i r hr with
  | sweep m t v hi hm hrq hvt hvv h1 h2 =>
    subst hrq
    have hle := (hbe m hm).trans ((hlen m hm).trans hend.le)
    refine ⟨hP0, ?_, ?_, hvt, hvv, ?_, ?_⟩
    · exact state_some hn (l := (B.piece x P u i (.sweep n t v)).first)
        (by rw [h1]; exact ((hlt m hm).le.trans hle).trans_eq (congrArg List.length hs.symm))
    · exact state_some hn (l := (B.piece x P u i (.sweep n t v)).last) 
        (by rw [h2]; exact hle.trans_eq (congrArg List.length hs.symm))
    · rw [h1, h2]; exact hlt m hm
    · change (((mosaicTrace x n).drop (B.piece x P u i (.sweep n t v)).first).take
        ((B.piece x P u i (.sweep n t v)).last - (B.piece x P u i (.sweep n t v)).first)).length = _
      rw [List.length_take, List.length_drop, h1, h2, hs]
      omega
  | jump m f ρ j hi hm hrj hL =>
    obtain ⟨ev, q1, q2, -, q4⟩ := hjump m f ρ hm
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := jump_read (b := B) (u := u) hs hL hrj q1 q2
    have hbf : (B.piece x P u i r).before.isSome = true := by
      rw [p4]
      exact state_some hn (by rw [hs]; exact (hbe m (hmN hm)).trans ((hlen m (hmN hm)).trans hend.le))
    have haf : (B.piece x P u i r).after.isSome = true := by rw [p5]; rfl
    rcases p6 with ⟨-, -, rfl⟩ | ⟨hf, hjD, rfl, p6⟩
    · unfold MosaicPiece.Valid
      rw [hreq]
      exact ⟨hP0, hbf, haf, hκ, by rw [p3]; rfl⟩
    · obtain ⟨hbg, hk⟩ := jumpIndices_kind q1 q2
      rcases hk with ⟨-, side, runs, hst⟩ | ⟨hf', -⟩
      · have ht : ∀ k, mosaicTime (u, B.l) (renTime id (g (m + 1)) (ringCut D k)) =
            mosaicTime (pull (g (m + 1)) u, B.l) (ringCut D k) := fun k => mosaicTime_ren u _
        have hint : ∀ k, (renTime id (g (m + 1)) (ringCut D k)).Interior (u, B.l) := fun k =>
          (interior_ren (l := B.l) u _).mpr (ringCut_interior hD (u := pull (g (m + 1)) u) (fun _ => hu _) _ k)
        have hcut : ∀ k, (renTime id (g (m + 1)) (ringCut D k)).isJumpCut = false := fun k => by
          rw [renTime_isJumpCut, ringCut_cut]
        have hR := hbig ev (List.mem_of_getElem? q2) side runs hst hbg
        obtain ⟨g1, g2⟩ := p6 side runs hst
        have t1 := (ringCut_unit hD (u := pull (g (m + 1)) u) (fun _ => hu _) B.l hjD.le).1
        have t2 := (ringCut_unit hD (u := pull (g (m + 1)) u) (fun _ => hu _) B.l (Nat.succ_le_of_lt hjD)).2
        unfold MosaicPiece.Valid
        rw [hreq]
        refine ⟨hP0, hbf, haf, hκ, hint _, hint _,
          hcut _, hcut _, ht _ ▸ t1, ht _ ▸ t2, ?_, by rw [p3]; rfl, ev, by rw [p3]; simp,
          side, runs, hst, ?_⟩
        · rw [g1, g2]; exact ringCut_strict hD (u := pull (g (m + 1)) u) (fun _ => hu _) _ hjD hR
        · rw [g2]
          exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) t2)
      · rw [hf'] at hf; cases hf
  | terminal t hi hnil hrq hvt h1 =>
    subst hrq
    have hz : (mosaicState x n (B.piece x P u i (.terminal n t)).first).isSome = true :=
      state_some hn (by rw [h1]; exact hend.le.trans_eq (congrArg List.length hs.symm))
    refine ⟨hP0, hz, hz, hvt, fun htn => ?_⟩
    rw [h1]
    have : 0 < cuts.length := List.length_pos_of_ne_nil fun h => htn (hnil h)
    have h3 := hlt 0 this
    have h4 := hbe 0 this
    have h5 := hlen 0 this
    omega

/-- One bridge is asked for once. -/
theorem Ready.once (i i' : ℕ) (ε ε' : ℚ) (hr : (keyedBlock g n κ D cuts).q[i]? = some (.bridge n ε))
    (hr' : (keyedBlock g n κ D cuts).q[i']? = some (.bridge n ε'))
    (hf : ((keyedBlock g n κ D cuts).piece x P u i (.bridge n ε)).first =
      ((keyedBlock g n κ D cuts).piece x P u i' (.bridge n ε')).first) : i = i' := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  -- the place of a bridge
  have key : ∀ (i : ℕ) (ε : ℚ), B.q[i]? = some (.bridge n ε) → ∃ m < cuts.length,
      i = off D cuts m + 1 ∧ (B.piece x P u i (.bridge n ε)).first = b (m + 1) ∧
      e (m + 1) = b (m + 1) + 1 := by
    intro i ε hr
    cases hat i _ hr with
    | sweep m t v hi hm hrq => cases hrq
    | terminal t hi _ hrq => cases hrq
    | jump m f ρ j hi hm hrj hL =>
      obtain ⟨ev, q1, q2, -, q4⟩ := hjump m f ρ hm
      obtain ⟨p1, -, -, -, -, p6⟩ := jump_read (b := B) (u := u) hs hL hrj q1 q2
      rcases p6 with ⟨-, rfl, -⟩ | ⟨-, -, hrq, -⟩
      · exact ⟨m, (List.getElem?_eq_some_iff.mp hm).1, hi, p1, q4⟩
      · cases hrq
  obtain ⟨m, hm, rfl, h1, h2⟩ := key i ε hr
  obtain ⟨m', hm', rfl, h1', h2'⟩ := key i' ε' hr'
  rw [h1, h1'] at hf
  rcases lt_trichotomy m m' with h | rfl | h
  · have : e (m + 1) ≤ e m' := hmono _ _ h hm'.le
    have := hlt m' hm'
    omega
  · rfl
  · have : e (m' + 1) ≤ e m := hmono _ _ h hm.le
    have := hlt m hm
    omega

theorem Ready.stop : ∃ i t, (keyedBlock g n κ D cuts).q[i]? = some (.terminal n t) ∧
    ((keyedBlock g n κ D cuts).piece x P u i (.terminal n t)).first = e cuts.length := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hBl : B.q.length = off D cuts cuts.length + 1 := schedule_length cuts _ _ _
  obtain ⟨r, hr⟩ : ∃ r, B.q[off D cuts cuts.length]? = some r :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  cases hat _ r hr with
  | sweep m t v hi hm => have := off_lt (D := D) hm; have := oM (m + 1) _ hm; omega
  | jump m f ρ j hi hm hrj =>
    have := off_jump hm hrj; have := oM (m + 1) _ (hmN hm); omega
  | terminal t hi _ hrq _ h1 =>
    subst hrq
    exact ⟨_, t, hr, h1⟩

theorem Ready.label {m : ℕ} {f : Bool} {r : ℕ} (hm : cuts[m]? = some (.jump f r)) :
    labelStep x P a κ (Encodable.encode (f, κ', r)) = b (m + 1) := by
  obtain ⟨ev, q1, -⟩ := R.hjump m f r hm
  simp only [labelStep, Encodable.encodek, q1, Option.getD_some]

theorem Ready.inj : InjOn (labelStep x P a κ) (kidLabels κ' cuts) := by
  have R' := R
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  intro l hl l' hl' hll
  obtain ⟨m, f, r, hm, rfl⟩ := kid_label hl
  obtain ⟨m', f', r', hm', rfl⟩ := kid_label hl'
  simp only [R'.label hm, R'.label hm'] at hll
  obtain ⟨ev, q1, q2, -⟩ := hjump m f r hm
  obtain ⟨ev', q1', q2', -⟩ := hjump m' f' r' hm'
  rw [← hll] at q1' q2'
  cases q2.symm.trans q2'
  have hff : f = f' := by
    rcases (jumpIndices_kind q1 q2).2 with ⟨rfl, s1, w1, k1⟩ | ⟨rfl, s1, w1, k1⟩ <;>
      rcases (jumpIndices_kind q1' q2).2 with ⟨rfl, s2, w2, k2⟩ | ⟨rfl, s2, w2, k2⟩ <;>
      first | rfl | (rw [k1] at k2; cases k2)
  subst hff
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.mp q1
  obtain ⟨g1', g2'⟩ := List.getElem?_eq_some_iff.mp q1'
  have hnd : (jumpIndices x a P κ f).Nodup := List.nodup_range.filter _
  rw [(hnd.getElem_inj_iff).mp (g2.trans g2'.symm)]

theorem Ready.kid : ∀ s ∈ kidLabels κ' cuts, labelStep x P a κ s < e cuts.length ∧ ∃ c e,
    mosaicCaller x n = some c ∧ (mosaicTrace x n)[labelStep x P a κ s]? = some e ∧
    0 < e.child.filling.1 ∧ mosaicCaller x (child n s) = some (detachedCaller x.2.1 c e) ∧
    ∃ i r, (keyedBlock g n κ D cuts).q[i]? = some r ∧ r.isJump = true ∧
      ((keyedBlock g n κ D cuts).piece x P u i r).first = labelStep x P a κ s := by
  have R' := R
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hlen : ∀ m, m < cuts.length → e (m + 1) ≤ e cuts.length := fun m hm =>
    hmono _ _ hm le_rfl
  intro l hl
  obtain ⟨m, f, r, hm, rfl⟩ := kid_label hl
  obtain ⟨ev, q1, q2, q3, q4⟩ := hjump m f r hm
  rw [R'.label hm]
  have hm' := hmN hm
  refine ⟨by have := hlen m hm'; omega, c, ev, hn, by rw [hs]; exact q2, q3, ?_, ?_⟩
  · refine mosaicCaller_jump hn hκ' (i := b (m + 1)) ?_ (by rw [hs]; exact q2)
    rw [← q1, ← hsame f]
    unfold mosaicJumpIndices jumpIndices
    rw [hs]
  · obtain ⟨r', h1, h2, h3⟩ := R'.exJ m f r 0 hm (by split_ifs <;> omega)
    obtain ⟨p1, -, -, -, -, p6⟩ := jump_read (b := B) (u := u) hs h3 h2 q1 q2
    exact ⟨_, r', h1, by rcases p6 with ⟨-, -, rfl⟩ | ⟨-, -, rfl, -⟩ <;> rfl, p1⟩

theorem Ready.full : ∀ l < e cuts.length, ∀ ev, (mosaicTrace x n)[l]? = some ev →
    (∃ i t v, (keyedBlock g n κ D cuts).q[i]? = some (.sweep n t v) ∧
      ((keyedBlock g n κ D cuts).piece x P u i (.sweep n t v)).first ≤ l ∧
      l < ((keyedBlock g n κ D cuts).piece x P u i (.sweep n t v)).last) ∨
    (l ∈ labelStep x P a κ '' (kidLabels κ' cuts) ∧ ∀ side runs, ev.step = .face side runs →
      ∀ o < runs.length, ∃ i r, (keyedBlock g n κ D cuts).q[i]? = some r ∧ r.isJump = true ∧
        ((keyedBlock g n κ D cuts).piece x P u i r).first = l ∧
        ((keyedBlock g n κ D cuts).piece x P u i r).outerStart ≤ o ∧
        o < ((keyedBlock g n κ D cuts).piece x P u i r).outerStop) := by
  have R' := R
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  intro l hl ev hev
  rw [hs] at hev
  obtain ⟨m, hm, h1, h2⟩ := find_interval (g := e) (by rw [h0]; exact Nat.zero_le l) hl
  rcases Nat.lt_or_ge l (b (m + 1)) with h | h
  · obtain ⟨t, v, g1, g2, g3⟩ := R'.exS m hm
    exact Or.inl ⟨_, t, v, g1, g2.trans_le h1, h.trans_eq g3.symm⟩
  · right
    have hm' := List.getElem?_eq_getElem hm
    cases hcm : cuts[m] with
    | time lo hi =>
      have h4 := hc m _ hm'
      simp only [hcm, P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at h4
      omega
    | jump f ρ =>
      rw [hcm] at hm'
      obtain ⟨ev', q1, q2, -, q4⟩ := hjump m f ρ hm'
      obtain rfl : l = b (m + 1) := by omega
      cases hev.symm.trans q2
      refine ⟨⟨Encodable.encode (f, κ', ρ), ?_, R'.label hm'⟩, fun side runs hst o ho => ?_⟩
      · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hm', rfl⟩)
      · obtain ⟨hbg, hk⟩ := jumpIndices_kind q1 q2
        rcases hk with ⟨rfl, -⟩ | ⟨-, s1, w1, k1⟩
        · obtain ⟨j, hj, h5, h6⟩ := find_interval (D := D) (o := o)
            (g := fun j => ⌊(runs.length:ℝ) * mosaicTime (pull (g (m + 1)) u, B.l) (ringCut D j)⌋₊)
            (by simp [ringCut, mosaicTime]) (by simpa [ringCut, mosaicTime, hD.ne'] using ho)
          obtain ⟨r', g1, g2, g3⟩ := R'.exJ m true ρ j hm' (by simpa using hj)
          obtain ⟨p1, -, -, -, -, p6⟩ := jump_read (b := B) (u := u) hs g3 g2 q1 q2
          rcases p6 with ⟨hf, -⟩ | ⟨-, -, rfl, p6⟩
          · cases hf
          · obtain ⟨p7, p8⟩ := p6 side runs hst
            exact ⟨_, _, g1, rfl, p1, p7.trans_le h5, h6.trans_eq p8.symm⟩
        · rw [k1] at hst; cases hst

end

/-- **The explicit schedule treats every step once**, for all mark keys. -/
theorem keyedSteps (x : PalmSample) : KeyedSteps x := by
  intro g P n a κ κ' s D cuts u c hP hn ha hκ hκ' hD hu ht hgood hsame hkids hbig
  obtain ⟨b, e, h0, hend, hg⟩ := hgood
  have hP0 : 0 < P := by linarith
  have hs : mosaicTrace x n = requestTrace x a := trace_same (hn.trans ha.symm)
  have hc := fun m c hm => (hg m c hm).1
  have hlt : ∀ m, m < cuts.length → e m < b (m + 1) := fun m hm =>
    (hg m _ (List.getElem?_eq_getElem hm)).2.1
  have hjump : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) →
      ∃ ev, (jumpIndices x a P κ f)[r]? = some (b (m + 1)) ∧
        (requestTrace x a)[b (m + 1)]? = some ev ∧ 0 < ev.child.filling.1 ∧
        e (m + 1) = b (m + 1) + 1 := by
    intro m f r hm
    obtain ⟨i, ev, h1, h2, h3⟩ := hkids m f r hm
    have h4 := hc m _ hm
    simp only [P872.Cut.steps, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨h4, h5⟩ := h4
    exact ⟨ev, h4 ▸ h1, h4 ▸ h2, h3, by omega⟩
  have hbe : ∀ m, m < cuts.length → b (m + 1) ≤ e (m + 1) := by
    intro m hm
    have hm' := List.getElem?_eq_getElem hm
    have h4 := hc m _ hm'
    cases hcm : cuts[m] with
    | time lo hi =>
      simp only [hcm, P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at h4
      omega
    | jump f r =>
      obtain ⟨ev, -, -, -, h5⟩ := hjump m f r (hm'.trans (by rw [hcm]))
      omega
  have hmono : ∀ k l, k ≤ l → l ≤ cuts.length → e k ≤ e l := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ l _ ih =>
      intro hl
      have := hlt l (by omega)
      have := hbe l (by omega)
      have := ih (by omega)
      omega
  have hat : ∀ (i : ℕ) (r : MosaicRequest), (keyedBlock g n κ D cuts).q[i]? = some r →
      Slot g x P n a κ D cuts u b e i r := by
    intro i r hr
    rcases keyed_at hD hu hs ht h0 hc hr with
      ⟨m, h1, h2, t, v, rfl, h3, h4, h5, h6⟩ | ⟨m, f, ρ, j, h1, h2, h3, h4⟩ | ⟨t, h1, h2, rfl, h3, h4⟩
    · exact .sweep m t v h1 h2 rfl h3 h4 h5 h6
    · exact .jump m f ρ j h1 h2 h3 h4
    · exact .terminal t h1 h2 rfl h3 h4
  have R : Ready g x P n a κ κ' D cuts u b e c :=
    ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩
  refine ⟨labelStep x P a κ, e cuts.length, keyed_named g n κ D cuts, R.valid,
    fun i r j t hr ht' hij => ?_, R.once, by rw [hs]; exact hend, R.stop, R.inj, R.kid, R.full⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact R.sep i j r t hr ht' h
  · exact separate_symm (R.sep j i t r ht' hr h)

/-- The plain keys. -/
theorem blockSteps (x : PalmSample) : BlockSteps x := fun P n a κ κ' s D cuts u c =>
  keyedSteps x (fun _ i => i) P n a κ κ' s D cuts u c

end CriticalFK.P873
