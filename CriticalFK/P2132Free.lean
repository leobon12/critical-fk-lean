import CriticalFK.P1338Old

/-! P2132: **the elimination in the unit of the scale.** `P1338.Good.gen` excludes that a reading is constant; its proof uses only that the reading divided by P tends to 0.
So the same relations are excluded in the limit: `gen0`. `rim_free`: the length of the rim of a bridge child is not, in the limit, a rational combination of the
rim of the parent and of readings from above the parent. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2132
open I01 S08 P965 P1153 P1374 P1513 P1645 P1647 P1680 P1338
open P1644
open P1681 (Word Atom evalW numSum Piece Clock Legit ringNum ringLen Avoids)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- Small in the unit of the scale. -/
def Tiny (p : PrimaryData Ω) (x : ℕ → ℤ) : Prop := Tendsto (fun j => (x j : ℝ) / p.scale j) atTop (𝓝 0)

/-- **The elimination at one caller**, for a reading which is small in the unit of the scale. (Proof of `P1338.Good.gen`.) -/
theorem gen0 (G : Good p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {c : List (ℤ × F14.Side × MosaicTime × MosaicTime)}
    (hc : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) {f : ℤ} {y : ℕ → ℤ} (hy : Above p ω h m n y)
    (hx : Tiny p fun j => lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n + y j) :
    ((∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) → f = 0) ∧ ∃ d : ℤ,
      Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => limLow h m (path v) (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2)
        (fun s => sideVal (path v) s 0) d := by
  obtain ⟨w, l, h1, h2, h3, h4⟩ := hy
  have S := G.line
  have hP := S.ready.base.scale
  let W : Word := (c.map fun q => (q.1, Atom.low n q.2.2.1 q.2.2.2 q.2.1)) ++ ((f, Atom.source n) :: w)
  have eW : ∀ j, evalW (p.finite j ω) (p.scale j) h m W =
      lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n + evalW (p.finite j ω) (p.scale j) h m w := fun j => by
    simp only [W, evalW, lowsAt, List.map_append, List.map_map, List.map_cons, List.sum_append, List.sum_cons, Atom.num, Function.comp_def, lowAt]
    ring
  have hW : ∀ a ∈ W, Clock h a.2 := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha; exact hc q hq
    · rcases List.mem_cons.1 ha with rfl | ha
      · trivial
      · exact h1 a ha
  have sL : ∀ c : List (ℤ × F14.Side × MosaicTime × MosaicTime), (∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) →
      Seen false (fun j => p.finite j ω) p.scale h m n (lowsAt p ω h m n c) := fun c => by
    induction c with
    | nil => exact fun _ => (Seen.const n 0).congr (.of_forall fun j => by simp [lowsAt])
    | cons q c ih =>
      intro hc
      obtain ⟨a1, a2⟩ := hc q List.mem_cons_self
      exact (((Seen.low (s := q.2.1) a1 a2).zsmul q.1).add (ih fun q hq => hc q (List.mem_cons_of_mem _ hq))).congr (.of_forall fun j => by simp [lowsAt])
  have sw : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w) := by
    rcases h2 with ⟨x, hx⟩ | ⟨n₁, ⟨i, r, hr, ha, hj, hb⟩, hs⟩
    · exact (Seen.const n x).congr (hx.mono fun j hj => hj.symm)
    · exact .up hr ha hj hs hb
  have sW : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m W) :=
    (((sL c hc).add ((Seen.source n).zsmul f)).add sw).congr (.of_forall fun j => (eW j).symm)
  have z1 : Tendsto (fun j => (evalW (p.finite j ω) (p.scale j) h m W : ℝ) / p.scale j) atTop (𝓝 0) := by
    refine strip G.ring hW sW l.length l le_rfl h3 (hx.congr' ?_)
    filter_upwards [h4] with j r2
    rw [eW, r2]; push_cast; ring
  have P : Parts p ω h m n (fun j => evalW (p.finite j ω) (p.scale j) h m W) c f (fun j => evalW (p.finite j ω) (p.scale j) h m w) :=
    ⟨hc, .of_forall eW, h2⟩
  obtain ⟨s, b, rfl⟩ : ∃ s b, a = S48.sideAddress s b := ⟨_, _, (P661.sideAddress_sideOf a).symm⟩
  obtain ⟨v', hv', hg⟩ := P964.present S.ready.conv.good (S48.sideAddress s b)
  cases hv.symm.trans hv'
  obtain ⟨C, k1, k2⟩ := rest_code S (fun b' _ => has_code S s _ b' rfl) hf P
  obtain ⟨f', k4, k3⟩ := level_lim S hv hf P
  have h0 := tendsto_nhds_unique ((k3.add k2).congr' (f₂ := fun j => (evalW (p.finite j ω) (p.scale j) h m W : ℝ) / p.scale j)
    (.of_forall fun j => by simp only [eW]; push_cast; ring)) z1
  obtain ⟨e1, e2⟩ := pathAt_eq hv
  have hl : 0 < tot (path v) 0 := hg.start
  have E := S.elim s b (c, f') C k1
  rw [e1, e2] at E
  obtain ⟨hf0, d, -, h6⟩ := E hl (fun k => ⟨(S.lows n _ v hv hf).1 _ (hc _ (List.get_mem c k)).1, (S.lows n _ v hv hf).1 _ (hc _ (List.get_mem c k)).2⟩)
    (by rw [e1] at h0; exact h0)
  refine ⟨fun hfr => ?_, d, h6⟩
  by_contra hne
  refine fresh_source S hv hf hfr (k4.mono fun j hj => ?_)
  have hf0 : f' = 0 := hf0
  rw [hf0, zero_mul] at hj
  exact (mul_eq_zero.1 hj).resolve_left hne

/-- **The rim of a bridge child is free.** Two lengths H, K of one side of the caller n with different limits: f (H - K) is not, in the unit of the scale, a multiple of the
rim of n plus a reading from above n. -/
theorem rim_free (G : Good p ω h m) (hn : Here p ω n) {s : F14.Side} {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u)
    (hne : ¬ Tiny p fun j => (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) - sideLen (p.finite j ω) n (stp p ω h m n u j) s)
    {f g : ℤ} (hf0 : f ≠ 0) {y : ℕ → ℤ} (hy : Above p ω h m n y) :
    ¬ Tiny p fun j => f * ((sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) - sideLen (p.finite j ω) n (stp p ω h m n u j) s) + g * rimLen (p.finite j ω) n + y j := by
  intro hx
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have len : ∀ (t : MosaicTime) (s : F14.Side) j, lowAt (fun j => p.finite j ω) p.scale h m n t t s j = (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) := fun t s j => by
    simp only [lowAt]; rw [low_self]
  let c : List (ℤ × F14.Side × MosaicTime × MosaicTime) := [(f, s, t, t), (-f, s, u, u), (g, .left, .start, .start), (g, .right, .start, .start)]
  have e : ∀ j, lowsAt p ω h m n c j = f * ((sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) - sideLen (p.finite j ω) n (stp p ω h m n u j) s) +
      g * (sideLen (p.finite j ω) n 0 .left + sideLen (p.finite j ω) n 0 .right) := fun j => by
    simp only [c, lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, len, show stp p ω h m n .start j = 0 from rfl]; ring
  have hP := G.line.ready.base.scale
  obtain ⟨d, hd⟩ := (gen0 G hv hfo (c := c) (by simp [c, IsCut.start, ht, hu]) (f := 0) hy (by
    have h2 : Tiny p fun _ => 2 * g := fixed_limit hP ⟨2 * g, .of_forall fun _ => rfl⟩
    have h3 := hx.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [rim_ev G.line.ready hn] with j hj
    rw [e, hj.1]; push_cast; ring)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have lt : limLow h m (path v) s t t ≠ limLow h m (path v) s u u := fun he => hne (by
    have l1 := (G.line.lows n a v hv hfo).2 s t t ht ht
    have l2 := (G.line.lows n a v hv hfo).2 s u u hu hu
    have := l1.sub l2
    rw [he, sub_self] at this
    refine this.congr fun j => ?_
    rw [len, len]; push_cast; ring)
  -- the coefficients at one level of one side
  have key : ∀ (s' : F14.Side) (x : ℝ), x ≠ 0 → (if s = s' ∧ limLow h m (path v) s t t = x then f else 0) + (if s = s' ∧ limLow h m (path v) s u u = x then -f else 0) +
      (if sideVal (path v) s' 0 = x then g else 0) = if x = sideVal (path v) s' 0 then d else 0 := fun s' x hx0 => by
    have := hd s' x hx0
    rw [Finset.sum_filter] at this
    erw [Fin.sum_univ_four] at this
    rw [← this]
    simp only [c, List.get_eq_getElem, Fin.isValue]
    change _ = (if s = s' ∧ limLow h m (path v) s t t = x then f else 0) + (if s = s' ∧ limLow h m (path v) s u u = x then -f else 0) +
      (if F14.Side.left = s' ∧ limLow h m (path v) .left .start .start = x then g else 0) + (if F14.Side.right = s' ∧ limLow h m (path v) .right .start .start = x then g else 0)
    simp only [start_low]
    cases s' <;> simp
  obtain ⟨s', hs'⟩ : ∃ s' : F14.Side, s ≠ s' := by cases s; exacts [⟨.right, by simp⟩, ⟨.left, by simp⟩]
  have k0 := key s' _ (t0 s')
  simp only [hs', false_and, ite_false, ite_true, zero_add] at k0
  have k1 := key s _ (t0 s)
  simp only [true_and, ite_true] at k1
  by_cases e1 : limLow h m (path v) s t t = sideVal (path v) s 0
  · have e2 : limLow h m (path v) s u u ≠ sideVal (path v) s 0 := fun e2 => lt (e1.trans e2.symm)
    rw [ite_eq_left e1, ite_eq_right e2] at k1; omega
  by_cases e2 : limLow h m (path v) s u u = sideVal (path v) s 0
  · rw [ite_eq_right e1, ite_eq_left e2] at k1; omega
  by_cases e3 : limLow h m (path v) s t t = 0
  · have k2 := key s (limLow h m (path v) s u u) fun e4 => lt (e3.trans e4.symm)
    simp only [true_and, ite_true, lt, ite_false, Ne.symm e2, e2] at k2; omega
  · have k2 := key s _ e3
    simp only [true_and, ite_true, Ne.symm lt, ite_false, Ne.symm e1, e1] at k2; omega

/-- A side has at every listed cut a positive length in the unit of the scale. (Proof of `P1338.Good.start_pos`.) -/
theorem len_pos (G : Good p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) :
    0 < limLow h m (path v) s t t := by
  have hc := P1680.here_of G.line hf
  obtain ⟨f, x, C, e⟩ := cut_all G.three hv hf hc (G.env.adm.mono fun j hj => hj.2.1) ht
  have W : Win p ω a v f f x x := ⟨C, C, .of_forall fun _ => le_rfl⟩
  obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
  have hlim := (G.line.lows n a v hv hf).2 s t t ht ht
  rw [tendsto_nhds_unique hlim (h2.congr' ?_)]
  · exact hm
  · filter_upwards [hc, hf, e] with j ⟨c, r0⟩ r r1
    simp only [lowAt, r1.1]
    rw [low_mn r0 r r1.2 s]; simp

/-- **The size of the disk at a later cut is free.** If f times the size at the cut t is, in the unit of the scale, a multiple of the rim plus a reading from above, then f = 0
or both sides have at t their lengths of the start. (For the active slot, which stands on both sides: its two places differ by the size at t.) -/
theorem size_free (G : Good p ω h m) (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) {f g : ℤ} (hf0 : f ≠ 0) {y : ℕ → ℤ} (hy : Above p ω h m n y)
    (hx : Tiny p fun j => f * ((sideLen (p.finite j ω) n (stp p ω h m n t j) .left : ℤ) + sideLen (p.finite j ω) n (stp p ω h m n t j) .right) +
      g * rimLen (p.finite j ω) n + y j) :
    ∀ s, ∀ᶠ j in atTop, (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) = sideLen (p.finite j ω) n 0 s := by
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have len : ∀ (t : MosaicTime) (s : F14.Side) j, lowAt (fun j => p.finite j ω) p.scale h m n t t s j = (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) := fun t s j => by
    simp only [lowAt]; rw [low_self]
  let c : List (ℤ × F14.Side × MosaicTime × MosaicTime) := [(f, .left, t, t), (f, .right, t, t), (g, .left, .start, .start), (g, .right, .start, .start)]
  have e : ∀ j, lowsAt p ω h m n c j = f * ((sideLen (p.finite j ω) n (stp p ω h m n t j) .left : ℤ) + sideLen (p.finite j ω) n (stp p ω h m n t j) .right) +
      g * (sideLen (p.finite j ω) n 0 .left + sideLen (p.finite j ω) n 0 .right) := fun j => by
    simp only [c, lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, len, show stp p ω h m n .start j = 0 from rfl]; ring
  obtain ⟨d, hd⟩ := (gen0 G hv hfo (c := c) (by simp [c, IsCut.start, ht]) (f := 0) hy (by
    have h2 : Tiny p fun _ => 2 * g := fixed_limit G.line.ready.base.scale ⟨2 * g, .of_forall fun _ => rfl⟩
    have h3 := hx.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [rim_ev G.line.ready hn] with j hj
    rw [e, hj.1]; push_cast; ring)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have key : ∀ (s : F14.Side) (x : ℝ), x ≠ 0 → (if limLow h m (path v) s t t = x then f else 0) +
      (if sideVal (path v) s 0 = x then g else 0) = if x = sideVal (path v) s 0 then d else 0 := fun s x hx0 => by
    have := hd s x hx0
    rw [Finset.sum_filter] at this
    erw [Fin.sum_univ_four] at this
    rw [← this]
    change _ = (if F14.Side.left = s ∧ limLow h m (path v) .left t t = x then f else 0) + (if F14.Side.right = s ∧ limLow h m (path v) .right t t = x then f else 0) +
      (if F14.Side.left = s ∧ limLow h m (path v) .left .start .start = x then g else 0) + (if F14.Side.right = s ∧ limLow h m (path v) .right .start .start = x then g else 0)
    simp only [start_low]
    cases s <;> simp
  intro s
  have hs := len_pos G hv hfo ht s
  have k1 : limLow h m (path v) s t t = sideVal (path v) s 0 := by
    by_contra hc
    have := key s _ hs.ne'
    simp only [ite_true, Ne.symm hc, ite_false, hc] at this; omega
  refine (G.low_eq hv hfo ht ht .start .start s (k1.trans (start_low _ _).symm)).mono fun j hj => ?_
  rw [len, start_side] at hj; exact hj

end CriticalFK.P2132
