import CriticalFK.P1649Names
import CriticalFK.P1649Seen
import CriticalFK.P1647Chain

/-! P1649: `Ctx` holds at a late sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1374
open P1645 (Here)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {t u : MosaicTime}

/-- All that is used of a sample and a choice of the marks. -/
structure Env (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop where
  late : Late p ω m h
  seen : P1647.Env p ω h m
  adm : eventuallyAdmissible p ω h m
  sharp : ∀ n s y y', Mark (fun j => p.finite j ω) p.scale h m n s y → Mark (fun j => p.finite j ω) p.scale h m n s y' → Sharp fun j => y j - y' j

theorem kids_inj {a b : S12.Address} {s s' : ℕ} (h : P873.child a s = P873.child b s') : a = b ∧ s = s' := by
  unfold P873.child at h
  split_ifs at h with h1 h2 h2
  · exact ⟨h1.trans h2.symm, by simpa using h⟩
  · have := congrArg List.length h; simp at this; exact absurd this h2
  · have := congrArg List.length h; simp at this; exact absurd this h1
  · obtain ⟨h3, h4⟩ := List.append_inj' h rfl
    exact ⟨h3, by simpa using h4⟩

local notation "XX" => fun j => p.finite j ω

theorem Kid.before {i s : ℕ} (H : Kid p ω h m n i s) : ∀ᶠ j in atTop, stp XX p.scale h m n (.beforeJump i) j = birthStep (p.finite j ω) n s ∧
    stp XX p.scale h m n (.afterJump i) j = birthStep (p.finite j ω) n s + 1 :=
  H.mono fun j hj => by simp [stp, requestStep, hj.2]

theorem Env.kid_ok (E : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
    (hb : Base0 h r.address) : Kid p ω h m r.address i (kid p ω h m r.address i) := by
  obtain ⟨s, hs⟩ := E.late.kid_exists (E.late.here0 hb) hi rfl hj
  exact (kid_spec hs).1

theorem Env.here (E : Env p ω m h) (hn : n ∈ Names p ω h m) : Here p ω n := by
  rcases hn with h1 | ⟨i, r, hi, hj, hb, rfl⟩
  · exact E.late.here0 h1
  · exact (E.kid_ok hi hj hb).mono fun j hj => hj.1

/-- **Every named child is cut off at a designated jump.** -/
theorem Env.birth (E : Env p ω m h) {s : ℕ} (hs : P873.child n s ∈ Names p ω h m) : Base0 h n ∧
    ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ Kid p ω h m n i s ∧
      (Base0 h (P873.child n s) ∨ s = kid p ω h m n i) := by
  rcases hs with h1 | ⟨i, r, hi, hj, hb, he⟩
  · obtain ⟨⟨i0, r0, a1, a2, a3, a4⟩, h2⟩ := h1.parent
    obtain ⟨i, r, b1, b2, b3, b4⟩ := P1647.birth_request E.late.typ E.adm a1 a2 a3 a4
    exact ⟨h2, i, r, b1, b2, b3, (E.late.here0 h1).and b4, .inl h1⟩
  · obtain ⟨rfl, rfl⟩ := kids_inj he
    exact ⟨hb, i, r, hi, rfl, hj, E.kid_ok hi hj hb, .inr rfl⟩

theorem Env.cut (_ : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) :
    IsCut h r.address (.beforeJump i) ∧ IsCut h r.address (.afterJump i) := ⟨.before hi rfl hj, .after hi rfl hj⟩

/-- Two named children of one caller are cut off at different steps. -/
theorem Env.sib (E : Env p ω m h) {s s' : ℕ} (hs : P873.child n s ∈ Names p ω h m) (hs' : P873.child n s' ∈ Names p ω h m) (hne : s ≠ s') :
    (∀ᶠ j in atTop, birthStep (p.finite j ω) n s < birthStep (p.finite j ω) n s') ∨
      ∀ᶠ j in atTop, birthStep (p.finite j ω) n s' < birthStep (p.finite j ω) n s := by
  obtain ⟨hb, i, r, a1, rfl, a3, a4, a5⟩ := E.birth hs
  obtain ⟨-, i', r', b1, b2, b3, b4, b5⟩ := E.birth hs'
  have hn := E.late.here0 hb
  have c1 : IsCut h r.address (.beforeJump i) := .before a1 rfl a3
  have c2 : IsCut h r.address (.beforeJump i') := .before b1 b2 b3
  rcases E.late.order hn c1 c2 with o | o
  · exact .inl (by filter_upwards [o, a4.before, b4.before] with j q1 q2 q3; rw [← q2.1, ← q3.1]; exact q1)
  rcases E.late.order hn c2 c1 with o' | o'
  · exact .inr (by filter_upwards [o', a4.before, b4.before] with j q1 q2 q3; rw [← q2.1, ← q3.1]; exact q1)
  exfalso
  have e : ∀ᶠ j in atTop, birthStep (p.finite j ω) r.address s = birthStep (p.finite j ω) r.address s' := by
    filter_upwards [o, o', a4.before, b4.before] with j q0 q1 q2 q3
    rw [← q2.1, ← q3.1]; exact le_antisymm (not_lt.1 q1) (not_lt.1 q0)
  have ed : ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address i =
      designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address i' := by
    filter_upwards [e, a4, b4] with j q1 q2 q3; rw [q2.2, q3.2, q1]
  have ek : ∀ s, Kid p ω h m r.address i s ↔ Kid p ω h m r.address i' s := fun s =>
    ⟨fun H => by filter_upwards [H, ed] with j q1 q2; exact ⟨q1.1, q2 ▸ q1.2⟩, fun H => by filter_upwards [H, ed] with j q1 q2; exact ⟨q1.1, q2 ▸ q1.2⟩⟩
  have both : Base0 h (P873.child r.address s) → Base0 h (P873.child r.address s') → False := fun h1 h2 => by
    have o1 : ∀ {s}, Base0 h (P873.child r.address s) → Occurs (mosaicRequests h) (P873.child r.address s) := fun {s} h1 => by
      obtain ⟨⟨i0, r0, q1, q2, -, q4⟩, -⟩ := h1.parent
      exact ⟨r0, List.mem_of_getElem? q1, q2, q4⟩
    obtain ⟨j, q1, q2, q3⟩ := (e.and ((sit_ev E.late.typ).and E.adm)).exists
    exact hne (births_of q2 (unique_of q3) r.address s s' (o1 h1) (o1 h2) q1)
  rcases a5 with a5 | a5 <;> rcases b5 with b5 | b5
  · exact both a5 b5
  · refine both a5 ?_
    rw [b5]; exact (kid_spec b4).2 s ((ek s).1 a4) a5
  · refine both ?_ b5
    rw [a5]; exact (kid_spec a4).2 s' ((ek s').2 b4) b5
  · apply hne
    rw [a5, b5]
    unfold kid
    congr 1
    funext s; simp only [ek]

/-- The event at a birth. -/
theorem Kid.born {i s : ℕ} (H : Kid p ω h m n i s) : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧
    (mosaicTrace (p.finite j ω) n)[birthStep (p.finite j ω) n s]? = some e ∧ ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
  filter_upwards [H, H.before] with j ⟨⟨d, hd⟩, _⟩ h2
  obtain ⟨c, e, h3, h4, h5⟩ := P1647.birth_full hd
  obtain ⟨z, hz, -⟩ := step_data h3 h4
  obtain ⟨e', _, -, h6, -, -, -, h7⟩ := birth_data hd
  cases h4.symm.trans h6
  exact ⟨z, e, ⟨⟨by rw [← h2.1] at hz; exact hz, by rw [← h2.1] at h4; exact h4⟩, c, h3, by rw [hd, h5]⟩, h4, h7⟩

/-- The two side lengths at a designated jump of a caller: which one becomes smaller, settles. -/
theorem Env.shorter (E : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (s : F14.Side) :
    Settles fun j => sideLen (p.finite j ω) n (stp XX p.scale h m n (.afterJump i) j) s < sideLen (p.finite j ω) n (stp XX p.scale h m n (.beforeJump i) j) s := by
  have c1 : IsCut h n (.beforeJump i) := .before hi ha hj
  have c2 : IsCut h n (.afterJump i) := .after hi ha hj
  refine (sharp_settles (E.sharp n (some s) _ _ (.low c2 c2) (.low c1 c1)) 0).congr (.of_forall fun j => ?_)
  dsimp only [lowAt]
  rw [P965.low_self, P965.low_self]
  change _ ↔ ((sideLen (p.finite j ω) n (stp XX p.scale h m n (.afterJump i) j) s : ℕ) : ℤ) - (sideLen (p.finite j ω) n (stp XX p.scale h m n (.beforeJump i) j) s : ℕ) < 0
  omega

/-- **`Ctx` at a late sample.** -/
theorem Env.ctx (E : Env p ω m h) : Ctx XX p.scale h m (Names p ω h m) := by
  have L := E.late
  refine ⟨fun n hn => L.alive (E.here hn), fun n hn t ht => L.cut (E.here hn) ht, fun n hn t u ht hu => L.order (E.here hn) ht hu, E.sharp,
    fun n hn t u ht hu hl s => L.large (E.here hn) ht hu hl s, fun n hn t u ht hu hl s => L.tops (E.here hn) ht hu hl s,
    fun n hn => (L.rim (E.here hn)).2, fun n hn => ?_, fun n hn s hs => ?_, fun n hn s s' hs hs' hne => E.sib hs hs' hne,
    fun n hn => (L.rim (E.here hn)).1, (sit_ev L.typ).mono fun j S => roots_disjoint S⟩
  · rcases child_cases n with h1 | h1 | ⟨b, s, rfl⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨b, .inl (E.birth hn).1, s, rfl⟩)
  · obtain ⟨hb, i, r, a1, a2, a3, a4, -⟩ := E.birth hs
    by_cases hk : OfKind true s
    · refine .inl (a4.born.mono fun j ⟨z, e, _, h2, h3⟩ => ?_)
      obtain ⟨σ, r, h4⟩ := h3.2 hk
      exact ⟨e, σ, r, h2, h4⟩
    · right
      have key : ∀ᶠ j in atTop, ∃ σ, stp XX p.scale h m n (.beforeJump i) j = birthStep (p.finite j ω) n s ∧
          stp XX p.scale h m n (.afterJump i) j = birthStep (p.finite j ω) n s + 1 ∧
          (sideLen (p.finite j ω) n (stp XX p.scale h m n (.afterJump i) j) .left < sideLen (p.finite j ω) n (stp XX p.scale h m n (.beforeJump i) j) .left ↔ σ = .left) ∧
          ∃ z e k, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ e.step = .bridge σ k := by
        filter_upwards [a4.born, a4.before] with j ⟨z, e, h1, h2, h3⟩ h4
        cases hs : e.step with
        | face σ r => exact absurd (h3.1 ⟨σ, r, hs⟩) hk
        | bridge σ k =>
          refine ⟨σ, h4.1, h4.2, ?_, z, e, k, h1, hs⟩
          obtain ⟨c, hc, -⟩ := h1.2
          obtain ⟨z', hz', hpe, -, -, hw⟩ := step_data hc h2
          rw [← h4.1] at hz'
          obtain ⟨b1, b2, b3, -⟩ := bridge_frame hpe hs
          rw [h4.2, sideLen_eq hw, sideLen_eq hz']
          constructor
          · intro h5
            by_contra h6
            rw [b3 .left (Ne.symm h6)] at h5; exact lt_irrefl _ h5
          · rintro rfl; omega
      rcases E.shorter a1 a2 a3 .left with q | q
      · refine ⟨i, .left, .before a1 a2 a3, .after a1 a2 a3, ?_⟩
        filter_upwards [q, key] with j q1 ⟨σ, q2, q3, q4, q5⟩
        obtain rfl := q4.1 q1
        exact ⟨q2, q3, q5⟩
      · refine ⟨i, .right, .before a1 a2 a3, .after a1 a2 a3, ?_⟩
        filter_upwards [q, key] with j q1 ⟨σ, q2, q3, q4, q5⟩
        have : σ = .right := by
          cases σ
          · exact absurd (q4.2 rfl) q1
          · rfl
        subst this
        exact ⟨q2, q3, q5⟩

theorem env_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hS : P1645.SeenTame true) (hO : P1647.TopsFixed) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → Env p z.1 z.2 h := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw h1 h3 ⟨hp, hm⟩
    · exact P964.ext_exact h1 h3 hp
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have F : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂p.law, Q ω) → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Q z.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [P1644.set3_ae h1 h3 hp hm, F (P964.keyed_ae h1 h3 X), F (far_ae h1 h3 X), P1645.setting_ae h1 h3 hS hp hm h, hO Ω p hp hm h] with z a1 a2 a3 a4 a5 hA
  have L : Late p z.1 z.2 h := ⟨a1, a2, a3, hA.mono fun j hj => hj.2.1⟩
  exact ⟨L, ⟨a4 hA, hA, a5 hA⟩, hA, fun _ _ _ _ h h' => mark_seen_sharp (a4 hA) h h'⟩

end CriticalFK.P1649
