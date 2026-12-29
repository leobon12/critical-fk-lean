import CriticalFK.P1338Low

/-! P1338: **the elimination.** If least lengths at a caller, a multiple of its source and a reading from above the caller add up to a constant, then the source
does not occur (if the caller is fresh) and equal limits of the least lengths cancel, except the lengths at the start. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680
open P1681 (Word Atom evalW numSum Piece Clock Legit ringNum ringLen Avoids)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- If the whole reading has the limit 0, so has its part without ring cuts. -/
theorem strip (S : P1681.Site p ω h m) {w : Word} (hw : ∀ a ∈ w, Clock h a.2)
    (hs : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w)) :
    ∀ (N : ℕ) (l : List Piece), l.length ≤ N → (∀ a ∈ l, Legit p ω h n a) →
      Tendsto (fun j => ((evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l : ℤ) : ℝ) / p.scale j) atTop (𝓝 0) →
      Tendsto (fun j => (evalW (p.finite j ω) (p.scale j) h m w : ℝ) / p.scale j) atTop (𝓝 0) := by
  have h0 := S.tame n _ hs
  have hP := S.ready.base.scale
  intro N
  induction N with
  | zero =>
    intro l hl _ hz
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simpa [numSum] using hz
  | succ N ih =>
    intro l hl hleg hz
    rcases l with _ | ⟨a₀, l'⟩
    · simpa [numSum] using hz
    set l := a₀ :: l' with hlst
    have hmem : a₀ ∈ l := List.mem_cons_self
    have ha₀ := hleg a₀ hmem
    obtain ⟨lo, hi, k, ht⟩ := ha₀.2.1
    let Q : Piece → Prop := fun a => ∃ lo' hi', a.2.2.2 = .mark lo' hi' k
    set T := l.filter fun a => ¬ Q a with hT
    have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
    set E : ℤ := ((l.filter fun a => Q a).map fun a => a.1).sum with hE
    have hsum : ∀ j, numSum (p.finite j ω) (p.scale j) h m l =
        E * (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) + numSum (p.finite j ω) (p.scale j) h m T := fun j => by
      rw [P1681.num_split _ _ Q l, P1681.num_const _ _ (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => Q a) fun a ha => ?_]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      exact_mod_cast S.same ha₀ (hleg a h1) ht h3 j
    by_cases hE0 : E = 0
    · have hlen : T.length ≤ N := by
        have h1 : T.length < l.length := by
          refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
          simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
          exact ⟨lo, hi, ht⟩
        omega
      refine ih T hlen hTleg ?_
      simpa only [hsum, hE0, zero_mul, zero_add] using hz
    exfalso
    obtain ⟨c0, hc0⟩ := h0.limit hP
    obtain ⟨L, hL1, hL2⟩ := S.sum T hTleg
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
    obtain ⟨y, hy, hy1, hy2⟩ := P1681.ring_limits S.ready S.slice S.legal hr hc
    obtain ⟨t0, t1, t2⟩ := S.times ha₀
    have hlim : Tendsto (fun j => ((evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (c0 + L + E * (y * mosaicTime m a₀.2.2.2))) :=
      ((hc0.add hL1).add ((hy2 a₀.2.1 a₀.2.2.2 t0 t1).const_mul (E : ℝ))).congr fun j => by rw [hsum]; push_cast; ring
    have hz := tendsto_nhds_unique hlim hz
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
    refine S.free w (T.map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
    · have h1 := hw a ha
      obtain ⟨e, a⟩ := a
      cases a with
      | low n t u s => exact ⟨S.clock ha₀ ht h1.1, S.clock ha₀ ht h1.2⟩
      | _ => trivial
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have h2 := of_decide_eq_true (List.mem_filter.1 ha').2
      exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
    · rw [← hz]
      refine ((hc0.add hL2).add ((hy1.mul_const (mosaicTime m a₀.2.2.2)).const_mul (E : ℝ))).congr fun j => ?_
      rw [ht]; unfold P1681.rest; ring
    · exact (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

/-- A reading from above the caller `n`: constant or seen at its parent, plus numbers which marks cut from rings. -/
def Above (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : ℕ → ℤ) : Prop :=
  ∃ (w : Word) (l : List Piece), (∀ a ∈ w, Clock h a.2) ∧
    (Fixed (fun j => evalW (p.finite j ω) (p.scale j) h m w) ∨ ∃ n₁, Parent p ω h m n₁ n ∧
      Seen false (fun j => p.finite j ω) p.scale h m n₁ (fun j => evalW (p.finite j ω) (p.scale j) h m w)) ∧ (∀ a ∈ l, Legit p ω h n a) ∧
    y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l

theorem Above.congr {y y' : ℕ → ℤ} (H : Above p ω h m n y) (e : ∀ᶠ j in atTop, y j = y' j) : Above p ω h m n y' := by
  obtain ⟨w, l, h1, h2, h3, h4⟩ := H
  exact ⟨w, l, h1, h2, h3, (h4.and e).mono fun j hj => hj.2.symm.trans hj.1⟩

theorem Above.const (c : ℤ) : Above p ω h m n fun _ => c :=
  ⟨[(c, .one)], [], by simp [Clock], .inl ⟨c, .of_forall fun j => by simp [evalW, Atom.num]⟩, by simp, .of_forall fun j => by simp [evalW, Atom.num, numSum]⟩

theorem Above.sub (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {y y' : ℕ → ℤ} (H : Above p ω h m n y) (H' : Above p ω h m n y') :
    Above p ω h m n fun j => y j - y' j := by
  obtain ⟨w, l, h1, h2, h3, h4⟩ := H
  obtain ⟨w', l', h1', h2', h3', h4'⟩ := H'
  have e : ∀ j, evalW (p.finite j ω) (p.scale j) h m (w ++ w'.map fun a => (-a.1, a.2)) =
      evalW (p.finite j ω) (p.scale j) h m w - evalW (p.finite j ω) (p.scale j) h m w' := fun j => by
    rw [P1681.eval_append, P1681.eval_neg]; ring
  refine ⟨w ++ w'.map fun a => (-a.1, a.2), l ++ l'.map fun a => (-a.1, a.2), ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h1 a ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
  · simp only [e]
    rcases h2 with ⟨x, hx⟩ | ⟨n₁, P, s₁⟩ <;> rcases h2' with ⟨x', hx'⟩ | ⟨n₂, P', s₂⟩
    · exact .inl ⟨x - x', (hx.and hx').mono fun j hj => by simp only [hj.1, hj.2]⟩
    · exact .inr ⟨n₂, P', ((Seen.const n₂ x).sub s₂).congr (hx.mono fun j hj => by simp only [hj])⟩
    · exact .inr ⟨n₁, P, (s₁.sub (Seen.const n₁ x')).congr (hx'.mono fun j hj => by simp only [hj])⟩
    · obtain rfl := P.unique g hadm P'
      exact .inr ⟨n₁, P, s₁.sub s₂⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h3 a ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3' a' ha'
  · filter_upwards [h4, h4'] with j q1 q2
    rw [e, P1681.num_append, P1681.num_neg, q1, q2]; ring

/-- Everything which is seen at the parent. -/
theorem Above.up (g : Ready p ω m) (P : Parent p ω h m n' n) {y : ℕ → ℤ} (hy : P1647.KK p ω h m n' y) : Above p ω h m n y := by
  obtain ⟨w, l, h1, h2, h3, h4⟩ := P1681.split g hy
  refine ⟨w, l, h1, .inr ⟨n', P, h2⟩, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1, ?_⟩, h4⟩
  obtain ⟨i, r, hr, he, hj, hb⟩ := P
  exact (h3 a ha).2.2.up g (i' := i) (hb.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩)

/-- One number of a ring. -/
theorem Above.ring {b : Bool} {i : ℕ} {t : MosaicTime} (hl : Legit p ω h n (1, b, i, t)) :
    Above p ω h m n fun j => ringNum (p.finite j ω) (p.scale j) h m b i t :=
  ⟨[], [(1, b, i, t)], by simp, .inl ⟨0, .of_forall fun j => by simp [evalW]⟩, by simpa using hl, .of_forall fun j => by simp [evalW, numSum]⟩

/-- The source of a fresh caller is not 0. -/
theorem fresh_source (S : P1680.Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) : ¬ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
  intro h0
  have C := S.ready.conv
  have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  have hpos : 0 < tot (path v) 0 := by
    obtain ⟨v', hv', hg⟩ := P964.present C.good a
    cases hv.symm.trans hv'
    exact hg.start
  have l3 : Tendsto (fun j => 1 / (rimLen (p.finite j ω) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (top_of S.ready.base.scale hpos (rim_lim S hv hf))
  have l4 : Tendsto (fun j => - (P964.finT (p.finite j ω) a).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ l3
    filter_upwards [hf, P964.fin_val C a, P964.fin_seed C (S.keyed a), h0] with j h1 ⟨c, hc, h3, h4⟩ h5 h7
    rw [h4] at h5
    have h6 := P964.source_near (P964.clear_mosaic n (h1.trans hc)) h3 h5
    rw [sourceAt_eq (h1.trans hc)] at h7
    have h7 : (c.sourceIndex : ℝ) = 0 := by exact_mod_cast h7
    rw [Real.norm_eq_abs, rimLen_eq (h1.trans hc), h4, Int.cast_natCast]
    rwa [h7, zero_div, zero_sub] at h6
  have h1 : (P964.limT (p.limit ω) a).1 = 0 := neg_eq_zero.1 (tendsto_nhds_unique l1.neg l4)
  obtain ⟨j, h2, h3, d, h4, h5⟩ := ((P964.fresh_fin C (S.keyed a)).and (hf.and hfr)).exists
  rw [← h3, h4] at h2
  simp [h5, h1] at h2

/-- **The elimination at one caller.** -/
theorem Good.gen (G : Good p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {c : List (ℤ × F14.Side × MosaicTime × MosaicTime)}
    (hc : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) {f : ℤ} {y : ℕ → ℤ} (hy : Above p ω h m n y)
    (hx : Fixed fun j => lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n + y j) :
    ((∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) → f = 0) ∧ ∃ d : ℤ,
      Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => limLow h m (path v) (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2)
        (fun s => sideVal (path v) s 0) d := by
  obtain ⟨w, l, h1, h2, h3, h4⟩ := hy
  have S := G.line
  have hP := S.ready.base.scale
  -- the word of the whole reading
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
    refine strip G.ring hW sW l.length l le_rfl h3 (fixed_limit hP ?_)
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, by filter_upwards [hx, h4] with j r1 r2; rw [eW, ← r1, r2]; ring⟩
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

end CriticalFK.P1338
#print axioms CriticalFK.P1338.Good.gen
