import CriticalFK.P2113Common

/-! P2113: a pair of readings of the two runs is one constant for both, or of the order of the scale in both (`Duo.dich`); far places have the same order (`Duo.before`); so the remainders modulo the rim are taken alike
(`Duo.wrap`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}

/-- y is at least of the order of the scale. -/
def Rises (P : ℕ → ℝ) (y : ℕ → ℤ) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ * P j ≤ y j

theorem Rises.ge {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y} (H : Rises P y) (B : ℤ) : ∀ᶠ j in atTop, B ≤ y j := by
  obtain ⟨δ, h1, h2⟩ := H
  filter_upwards [h2, (hP.const_mul_atTop h1).eventually_ge_atTop (B : ℝ)] with j a b
  exact_mod_cast b.trans a

theorem rises_of {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {c : ℝ} (hc : c ≠ 0) (H : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)) : Rises P y ∨ Rises P fun j => - y j := by
  have key : ∀ {y : ℕ → ℤ} {c : ℝ}, 0 < c → Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c) → Rises P y := fun {y c} hc H => by
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [H.eventually (lt_mem_nhds (half_lt_self hc)), hP.eventually_gt_atTop 0] with j a b
    exact ((lt_div_iff₀ b).1 a).le
  rcases hc.lt_or_gt with h | h
  · exact .inr (key (neg_pos.2 h) (H.neg.congr fun j => by push_cast; ring))
  · exact .inl (key h H)

/-- The ring numbers which are read at one caller in both runs. -/
def Rings (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) (p' : PrimaryData Ω') (z' : Ω' × MosaicMarks) (h' : ℕ) (n n' : S12.Address) (b : Bool) (i : ℕ) (e : Bool) : Prop :=
  Cutting p z.1 h z.2 n n' b i e ∧ Cutting p' z'.1 h' z'.2 n' n b i e

/-- Both sequences read the place q at l; then the numbers are y and y'. -/
def Twin (X Y : ℕ → Stage) (q : Spot) (l : Loc) (n n' : S12.Address) (y y' : ℕ → ℤ) : Prop :=
  ∀ᶠ j in atTop, ∀ v w, Reads (X j) q n l v → Reads (Y j) q n' l w → v = y j ∧ w = y' j

/-- Remainders of one constant modulo two long rims. -/
theorem wrap_const {c L : ℤ} (hL : |c| < L) : c % L = if 0 ≤ c then c else c + L := by
  have := abs_lt.1 hL
  split_ifs with h
  · exact Int.emod_eq_of_lt h this.2
  · rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)

section duo
variable (D : Duo p z h p' z' h')
include D

theorem Duo.dich {n n' y y'} (hn : Name h h' n n') (H : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y') :
    Agree y y' ∨ (Rises p.scale y ∨ Rises p.scale fun j => - y j) ∧ (Rises p'.scale y' ∨ Rises p'.scale fun j => - y' j) := by
  have L := D.link
  have H1 := H.mono (L' := Cutting p z.1 h z.2) fun _ _ _ _ _ h => h.1
  have H2 := H.symm.mono (L' := Cutting p' z'.1 h' z'.2) fun _ _ _ _ _ h => h.2
  rcases tame_ring D.one.rings H1 with hf | ⟨c, hc, h1⟩
  · exact .inl (transfer_ring D.one.site D.one.set3 D.one.rings (match_of D.one D.two L) (rim_up D.one D.two L) (rings_match D.one L) hn (D.caller hn).1 H1 hf)
  rcases tame_ring D.two.rings H2 with hf | ⟨c', hc', h2⟩
  · exact .inl (transfer_ring D.two.site D.two.set3 D.two.rings (match_of D.two D.one L.symm) (rim_up D.two D.one L.symm) (rings_match D.two L.symm) hn.symm (D.caller hn).2 H2 hf).symm
  · exact .inr ⟨rises_of D.one.site.ready.base.scale hc h1, rises_of D.two.site.ready.base.scale hc' h2⟩

/-- A named caller has a number. -/
theorem Duo.addr {n n'} (hn : Name h h' n n') : ∃ i k, ∀ j, ((run p z h).stage j).addr i k = n ∧ ((run p' z' h').stage j).addr i k = n' := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨i, k, r, r', h1, h2, h3, h4, rfl, rfl⟩
  · refine ⟨(mosaicRequests h).length, 0, fun j => ⟨?_, ?_⟩⟩
    · unfold Stage.addr
      rw [show ((run p z h).stage j).req (mosaicRequests h).length = none from List.getElem?_eq_none le_rfl]; rfl
    · unfold Stage.addr
      rw [show ((run p' z' h').stage j).req (mosaicRequests h).length = none from List.getElem?_eq_none D.form.length.le]; rfl
  · refine ⟨i, k, fun j => ⟨?_, ?_⟩⟩ <;> unfold Stage.addr
    · rw [show ((run p z h).stage j).req i = some r from h1]; rfl
    · rw [show ((run p' z' h').stage j).req i = some r' from h2]; rfl

/-- Far places in x have the same order in y. -/
theorem Duo.before {n n'} (hn : Name h h' n n') {q q' : Spot} (hq : q ≠ .loose) (hq' : q' ≠ .loose) {l y y' u u'} (T : Twin (run p z h).stage (run p' z' h').stage q l n n' y y')
    (T' : Twin (run p z h).stage (run p' z' h').stage q' l n n' u u') (H : Rises p.scale fun j => u j - y j) :
    ∀ᶠ j in atTop, ∀ v v' w w', Reads ((run p z h).stage j) q n l v → Reads ((run p z h).stage j) q' n l v' → Reads ((run p' z' h').stage j) q n' l w → Reads ((run p' z' h').stage j) q' n' l w' → w < w' := by
  obtain ⟨i, k, ha⟩ := D.addr hn
  obtain ⟨δ, hδ, h0⟩ := H
  have := D.far i k q q' l hq hq' δ hδ (by
    filter_upwards [T, T', h0] with j a b c v v' w w' r
    unfold Four at r
    rw [(ha j).1, (ha j).2] at r
    rw [(a _ _ r.1 r.2.2.1).1, (b _ _ r.2.1 r.2.2.2).1]
    push_cast at c
    have c : δ * ((run p z h).stage j).P ≤ (u j : ℝ) - y j := c
    linarith)
  filter_upwards [this] with j hj v v' w w' a b c d
  refine hj v v' w w' ?_
  unfold Four
  rw [(ha j).1, (ha j).2]
  exact ⟨a, b, c, d⟩

theorem Duo.long {n n'} (hn : Name h h' n n') (B : ℤ) : (∀ᶠ j in atTop, B < (run p z h).rim n j) ∧ ∀ᶠ j in atTop, B < (run p' z' h').rim n' j := by
  constructor
  · obtain ⟨l, hl, hR⟩ := rim_limit D.one.site.ready (D.caller hn).1
    exact ((top_of D.one.site.ready.base.scale hl hR).eventually_gt_atTop (B : ℝ)).mono fun j hj => by exact_mod_cast hj
  · obtain ⟨l, hl, hR⟩ := rim_limit D.two.site.ready (D.caller hn).2
    exact ((top_of D.two.site.ready.base.scale hl hR).eventually_gt_atTop (B : ℝ)).mono fun j hj => by exact_mod_cast hj

theorem Duo.rims {n n'} (hn : Name h h' n n') : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' ((run p z h).rim n) ((run p' z' h').rim n') :=
  rim_both (match_of D.one D.two D.link) hn

/-- **Remainders are taken alike** at the stages in Q. -/
theorem Duo.wrap {n n' y y'} (hn : Name h h' n n') (H : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y') (Q : ℕ → Prop)
    (h1 : ∀ᶠ j in atTop, Q j → - (run p z h).rim n j - 1 ≤ y j ∧ y j < (run p z h).rim n j) (h2 : ∀ᶠ j in atTop, Q j → - (run p' z' h').rim n' j - 1 ≤ y' j ∧ y' j < (run p' z' h').rim n' j)
    (h3 : Rises p.scale y → ∀ᶠ j in atTop, Q j → 0 ≤ y' j) (h4 : Rises p.scale (fun j => - y j) → ∀ᶠ j in atTop, Q j → y' j < 0) :
    ∃ r r', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' r r' ∧ ∀ᶠ j in atTop, Q j → y j % (run p z h).rim n j = r j ∧ y' j % (run p' z' h').rim n' j = r' j := by
  have hR := D.rims hn
  have P1 := D.one.site.ready.base.scale
  have P2 := D.two.site.ready.base.scale
  by_cases hQ : ∃ᶠ j in atTop, Q j
  swap
  · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j a b => absurd b a⟩
  have fixed : ∀ {u u'}, Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' u u' → Agree u u' → ∃ r r', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' r r' ∧
      ∀ᶠ j in atTop, u j % (run p z h).rim n j = r j ∧ u' j % (run p' z' h').rim n' j = r' j := by
    rintro u u' Hu ⟨c, a, b⟩
    have l := D.long hn |c|
    by_cases hc : 0 ≤ c
    · refine ⟨u, u', Hu, ?_⟩
      filter_upwards [a, b, l.1, l.2] with j a b l1 l2
      rw [a, b, wrap_const l1, wrap_const l2]; simp [hc]
    · refine ⟨_, _, Hu.add hR, ?_⟩
      filter_upwards [a, b, l.1, l.2] with j a b l1 l2
      rw [a, b, wrap_const l1, wrap_const l2]; simp [hc]
  rcases D.dich hn H with hA | ⟨hy | hy, hy'⟩
  · obtain ⟨r, r', a, b⟩ := fixed H hA
    exact ⟨r, r', a, b.mono fun j h _ => h⟩
  · have hy' : Rises p'.scale y' := hy'.resolve_right fun h => by
      obtain ⟨j, a, b, c⟩ := (hQ.and_eventually ((h3 hy).and (h.ge P2 1))).exists
      have := b a; omega
    refine ⟨y, y', H, ?_⟩
    filter_upwards [h1, h2, hy.ge P1 0, hy'.ge P2 0] with j a b c d e
    exact ⟨Int.emod_eq_of_lt c (a e).2, Int.emod_eq_of_lt d (b e).2⟩
  · have hy' : Rises p'.scale fun j => - y' j := hy'.resolve_left fun h => by
      obtain ⟨j, a, b, c⟩ := (hQ.and_eventually ((h4 hy).and (h.ge P2 0))).exists
      have := b a; omega
    have low : ∀ {u : ℕ → ℤ} {P : ℕ → ℝ}, Tendsto P atTop atTop → (∀ᶠ j in atTop, Q j → -1 ≤ u j) → (Rises P u ∨ Rises P fun j => - u j) → Rises P u := fun {u P} hP a b => b.resolve_right fun h => by
      obtain ⟨j, a, b, c⟩ := (hQ.and_eventually (a.and (h.ge hP 2))).exists
      have := b a; omega
    rcases D.dich hn (H.add hR) with hA | ⟨hu, hu'⟩
    · obtain ⟨r, r', a, b⟩ := fixed (H.add hR) hA
      exact ⟨r, r', a, b.mono fun j h _ => by simpa only [Int.add_emod_right] using h⟩
    · have hu := low P1 (h1.mono fun j a b => by have := (a b).1; omega) hu
      have hu' := low P2 (h2.mono fun j a b => by have := (a b).1; omega) hu'
      refine ⟨_, _, H.add hR, ?_⟩
      filter_upwards [hu.ge P1 0, hu'.ge P2 0, hy.ge P1 1, hy'.ge P2 1] with j a b c d _
      constructor <;> rw [← Int.add_emod_right] <;> exact Int.emod_eq_of_lt (by omega) (by omega)
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.wrap
