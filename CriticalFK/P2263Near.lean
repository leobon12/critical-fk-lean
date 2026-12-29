import CriticalFK.P2254Clear
import CriticalFK.P1681

/-! P2263, part 1, for `P2181.Gap3`: a reading of a caller which was fixed before, up to cuts of rings by marks (`Ab`), is not near the source, the target or a least length of the
caller (`src_far`, `tgt_far`, `low_far`). The marks go first (`marks_off`, from `P1681.Site.free`), then the elimination of `P2254.no_rel` is used. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P2254 S48
open P1680 (Parts Parent lowsAt Cancels start_low start_side)
open P1681 (Piece numSum ringNum ringLen Legit evalW Word Clock Cuts Avoids ring_limits num_split num_const eval_append eval_neg num_append num_neg)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ}

/-- The sum of the numbers which marks cut from rings. -/
abbrev nums (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (l : List Piece) (j : ℕ) : ℤ := numSum (p.finite j ω) (p.scale j) h m l

/-- A reading without ring cuts is a word. -/
theorem word_of {ring : Bool} (hr : ring = false) {y : ℕ → ℤ} (H : Seen ring (fun j => p.finite j ω) p.scale h m n y) :
    ∃ w : Word, (∀ a ∈ w, Clock h a.2) ∧ y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w := by
  induction H with
  | const n c => exact ⟨[(c, .one)], by simp [Clock], .of_forall fun j => by simp [evalW, P1681.Atom.num]⟩
  | @low n s t u ht hu => exact ⟨[(1, .low n t u s)], by simp [Clock, ht, hu], .of_forall fun j => by simp [evalW, P1681.Atom.num, lowAt]⟩
  | source n => exact ⟨[(1, .source n)], by simp [Clock], .of_forall fun j => by simp [evalW, P1681.Atom.num]⟩
  | @sub n y y' _ _ ih ih' =>
    obtain ⟨w, h1, h2⟩ := ih
    obtain ⟨w', h1', h2'⟩ := ih'
    refine ⟨w ++ w'.map fun a => (-a.1, a.2), ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
    · filter_upwards [h2, h2'] with j q1 q2
      simp only [eval_append, eval_neg, q1, q2]; ring
  | congr _ he ih =>
    obtain ⟨w, h1, h2⟩ := ih
    exact ⟨w, h1, he.symm.trans h2⟩
  | up _ _ _ _ _ ih => exact ih
  | slice h0 => rw [hr] at h0; cases h0
  | blue h0 => rw [hr] at h0; cases h0
  | red h0 => rw [hr] at h0; cases h0
  | inner h0 => rw [hr] at h0; cases h0

/-- The pieces cut by the mark k. -/
def By (k : ℕ) (a : Piece) : Prop := ∃ lo hi, a.2.2.2 = .mark lo hi k

/-- **The coefficients of one mark cancel**, if the whole reading is eventually constant. -/
theorem coef_zero (S : P1681.Site p ω h m) {y : ℕ → ℤ} (hy : K0 p ω h m n y) {l : List Piece} (hleg : ∀ a ∈ l, Legit p ω h n a) (h0 : Fixed fun j => y j + nums p ω h m l j)
    {a₀ : Piece} (hmem : a₀ ∈ l) {k : ℕ} (hk : By k a₀) : ((l.filter fun a => By k a).map fun a => a.1).sum = 0 := by
  obtain ⟨w, hw, ew⟩ := word_of rfl hy
  have hP := S.ready.base.scale
  have ha₀ := hleg a₀ hmem
  obtain ⟨lo, hi, ht⟩ := hk
  set T := l.filter fun a => ¬ By k a with hT
  have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
  set E : ℤ := ((l.filter fun a => By k a).map fun a => a.1).sum with hE
  have hsum : ∀ j, nums p ω h m l j = E * (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) + nums p ω h m T j := fun j => by
    simp only [nums]
    rw [num_split _ _ (By k) l, num_const _ _ (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => By k a) fun a ha => ?_]
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
    exact_mod_cast S.same ha₀ (hleg a h1) ht h3 j
  by_contra hE0
  obtain ⟨c0, hc0⟩ := (S.tame n _ hy).limit hP
  obtain ⟨L, hL1, hL2⟩ := S.sum T hTleg
  obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
  obtain ⟨z, hz, hz1, hz2⟩ := ring_limits S.ready S.slice S.legal hr hc
  obtain ⟨t0, t1, t2⟩ := S.times ha₀
  have hlim : Tendsto (fun j => ((y j + nums p ω h m l j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (c0 + L + E * (z * mosaicTime m a₀.2.2.2))) :=
    ((hc0.add hL1).add ((hz2 a₀.2.1 a₀.2.2.2 t0 t1).const_mul (E : ℝ))).congr fun j => by rw [hsum]; push_cast; ring
  have hz0 := tendsto_nhds_unique hlim (fixed_limit hP h0)
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hz
  refine S.free w (T.map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
  · have h1 := hw a ha
    obtain ⟨e, a⟩ := a
    cases a with
    | low n t u s => exact ⟨S.clock ha₀ ht h1.1, S.clock ha₀ ht h1.2⟩
    | _ => trivial
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    have h2 := of_decide_eq_true (List.mem_filter.1 ha').2
    exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
  · rw [← hz0]
    refine ((hc0.add hL2).add ((hz1.mul_const (mosaicTime m a₀.2.2.2)).const_mul (E : ℝ))).congr' (ew.mono fun j hj => ?_)
    dsimp only
    rw [ht, hj]; unfold P1681.rest; ring
  · exact (hz1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

/-- **The marks cancel.** -/
theorem marks_off (S : P1681.Site p ω h m) {y : ℕ → ℤ} (hy : K0 p ω h m n y) : ∀ (N : ℕ) (l : List Piece), l.length ≤ N → (∀ a ∈ l, Legit p ω h n a) →
    (Fixed fun j => y j + nums p ω h m l j) → ∀ᶠ j in atTop, nums p ω h m l j = 0 := by
  intro N
  induction N with
  | zero =>
    intro l hl _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact .of_forall fun j => rfl
  | succ N ih =>
    intro l hl hleg h0
    rcases l with _ | ⟨a₀, l'⟩
    · exact .of_forall fun j => rfl
    set l := a₀ :: l' with hlst
    have hmem : a₀ ∈ l := List.mem_cons_self
    obtain ⟨lo, hi, k, ht⟩ := (hleg a₀ hmem).2.1
    have hE := coef_zero S hy hleg h0 hmem ⟨lo, hi, ht⟩
    set T := l.filter fun a => ¬ By k a with hT
    have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
    have hsum : ∀ j, nums p ω h m l j = nums p ω h m T j := fun j => by
      simp only [nums]
      rw [num_split _ _ (By k) l, num_const _ _ (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => By k a) fun a ha => ?_, hE, zero_mul, zero_add]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      exact_mod_cast S.same (hleg a₀ hmem) (hleg a h1) ht h3 j
    have hlen : T.length ≤ N := by
      have h1 : T.length < l.length := by
        refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        exact ⟨lo, hi, ht⟩
      omega
    simp only [hsum] at h0 ⊢
    exact ih T hlen hTleg h0

/-- One mark alone is never near a reading without marks. -/
theorem mark_far (S : P1681.Site p ω h m) {y : ℕ → ℤ} (hy : K0 p ω h m n y) {a : Piece} (ha : Legit p ω h n a) (h1 : a.1 ≠ 0) :
    ¬ Fixed fun j => y j + a.1 * (ringNum (p.finite j ω) (p.scale j) h m a.2.1 a.2.2.1 a.2.2.2 : ℤ) := fun h0 => by
  obtain ⟨lo, hi, k, ht⟩ := ha.2.1
  have hk : By k a := ⟨lo, hi, ht⟩
  have := coef_zero S hy (l := [a]) (by simpa using ha) (by simpa [nums, numSum] using h0) (List.mem_singleton_self a) hk
  simp [hk] at this
  exact h1 this

/-! ### Readings which were fixed before the caller began -/

/-- A reading which was fixed before the caller n began to work, up to multiples of the length of its rim and cuts of rings. -/
def Ab (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (A : ℕ → ℤ) : Prop :=
  KK p ω h m n A ∧ ∃ (A₀ : ℕ → ℤ) (k : ℤ) (l : List Piece), (Fixed A₀ ∨ ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ A₀) ∧ (∀ a ∈ l, Legit p ω h n a) ∧
    ∀ᶠ j in atTop, A j = A₀ j + k * rimLen (p.finite j ω) n + nums p ω h m l j

/-- What is used of one sample and one choice of marks. -/
structure Sure (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  gen : Gen p ω h m
  marks : P1681.Site p ω h m

variable (E : Sure p ω h m)
include E

theorem Sure.kk (n : S12.Address) : Cls (KK p ω h m n) := cls E.gen.env.set n

theorem Ab.shift {A : ℕ → ℤ} (H : Ab p ω h m n A) (hn : Here p ω n) (z c : ℤ) : Ab p ω h m n fun j => A j + z * rimLen (p.finite j ω) n + c := by
  obtain ⟨h1, A₀, k, l, h2, h3, h4⟩ := H
  have C := E.kk n
  refine ⟨C.addc (C.add h1 (Seen.zsmul (seen_rim E.gen.env.set hn) z)) c, fun j => A₀ j + c, k + z, l, ?_, h3, h4.mono fun j hj => by dsimp only; rw [hj]; ring⟩
  rcases h2 with ⟨d, h2⟩ | ⟨n₁, h2, h5⟩
  · exact .inl ⟨d + c, h2.mono fun j hj => by dsimp only; rw [hj]⟩
  · exact .inr ⟨n₁, h2, h5.addc c⟩

omit E in
theorem up_kk (H : Parent p ω h m n₁ n) {y : ℕ → ℤ} (hy : KK p ω h m n₁ y) : KK p ω h m n y := by
  obtain ⟨i, r, hr, ha, hj, hb⟩ := H
  exact .up hr ha hj hy hb

/-- Every reading of the caller above. -/
theorem Ab.up (H : Parent p ω h m n₁ n) {A : ℕ → ℤ} (hA : KK p ω h m n₁ A) : Ab p ω h m n A := by
  obtain ⟨w, l, -, h2, h3, h4⟩ := P1681.split E.marks.ready hA
  refine ⟨up_kk H hA, _, 0, l, .inr ⟨n₁, H, h2⟩, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1, ?_⟩, h4.mono fun j hj => by rw [hj]; ring⟩
  obtain ⟨i, r, -, -, -, hb⟩ := H
  exact (h3 a ha).2.2.up E.marks.ready (i' := i) (hb.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩)

/-- The relation behind the three statements: side minima c and f times the source, near a reading of `Ab`. -/
theorem no_near (hn : Here p ω n) {A : ℕ → ℤ} (hA : Ab p ω h m n A) {c : List (ℤ × F14.Side × MosaicTime × MosaicTime)} (hc : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) {f : ℤ}
    (h0 : Fixed fun j => lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n - A j) :
    (f = 0 ∨ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∧ ∃ (v : S12.PrimaryNode) (d k : ℤ),
      (∀ s t u, Wn p ω h m n t u → 0 < limLow h m (path v) s t u ∧ Tendsto (fun j => (lw p ω h m n s t u j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u))) ∧
      let c' := (-k, F14.Side.left, MosaicTime.start, MosaicTime.start) :: (-k, F14.Side.right, MosaicTime.start, MosaicTime.start) :: c
      Cancels (fun i => (c'.get i).2.1) (fun i => (c'.get i).1) (fun i => limLow h m (path v) (c'.get i).2.1 (c'.get i).2.2.1 (c'.get i).2.2.2) (fun s => sideVal (path v) s 0) d := by
  obtain ⟨-, A₀, k, l, h2, h3, h4⟩ := hA
  have lows0 : K0 p ω h m n (lowsAt p ω h m n c) := by
    clear h0
    induction c with
    | nil => exact Seen.const n 0
    | cons q c ih =>
      refine ((Seen.zsmul (Seen.low (s := q.2.1) (hc q List.mem_cons_self).1 (hc q List.mem_cons_self).2) q.1).add (ih fun q hq => hc q (List.mem_cons_of_mem _ hq))).congr (.of_forall fun j => ?_)
      simp [lowsAt]
  have hA₀ : K0 p ω h m n A₀ := by
    rcases h2 with ⟨d, h2⟩ | ⟨n₁, H, h2⟩
    · exact (Seen.const n d).congr (h2.mono fun j hj => hj.symm)
    · obtain ⟨i, r, hr, ha, hj, hb⟩ := H
      exact .up hr ha hj h2 hb
  have hR : K0 p ω h m n fun j => rimLen (p.finite j ω) n := (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev E.marks.ready hn).mono fun j hj => hj.1.symm)
  have y0 : K0 p ω h m n fun j => A₀ j + k * rimLen (p.finite j ω) n - (lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n) :=
    (hA₀.add (hR.zsmul k)).sub (lows0.add ((Seen.source n).zsmul f))
  have off := marks_off E.marks y0 l.length l le_rfl h3 (by
    obtain ⟨d, h0⟩ := h0
    exact ⟨-d, by filter_upwards [h0, h4] with j a b; rw [b] at a; linarith⟩)
  have Q : Parts p ω h m n (fun j => lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n - A j)
      ((-k, F14.Side.left, MosaicTime.start, MosaicTime.start) :: (-k, F14.Side.right, MosaicTime.start, MosaicTime.start) :: c) f fun j => 0 - A₀ j - 2 * k := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨.start, .start⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨.start, .start⟩
      exact hc q hq
    · filter_upwards [h4, off, rim_ev E.marks.ready hn] with j a b r
      rw [a, b, r.1]
      have e : ∀ s : F14.Side, lowAt (fun j => p.finite j ω) p.scale h m n .start .start s j = sideLen (p.finite j ω) n 0 s := fun s => by rw [start_side]
      simp only [lowsAt, List.map_cons, List.sum_cons, e]; ring
    · rcases h2 with ⟨d, h2⟩ | ⟨n₁, H, h2⟩
      · exact .inl ⟨0 - d - 2 * k, h2.mono fun j hj => by dsimp only; rw [hj]⟩
      · exact .inr ⟨n₁, H, ((Seen.const n₁ 0).sub h2).subc _⟩
  obtain ⟨r1, v, d, r2, r3⟩ := no_rel E.gen hn Q h0
  exact ⟨r1, v, d, k, r2, r3⟩

/-- **The source is 0 or far from every number which was fixed before.** -/
theorem src_far (hn : Here p ω n) {A : ℕ → ℤ} (hA : Ab p ω h m n A) (h0 : Fixed fun j => sourceAt (p.finite j ω) n - A j) : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 :=
  (no_near E hn hA (c := []) (f := 1) (by simp) (by simpa [lowsAt] using h0)).1.resolve_left one_ne_zero

/-- **The target is far from every number which was fixed before.** -/
theorem tgt_far (hn : Here p ω n) {A : ℕ → ℤ} (hA : Ab p ω h m n A) : ¬ Fixed fun j => targetAt (p.finite j ω) n - A j := by
  rintro ⟨e, h0⟩
  obtain ⟨q, hq⟩ := tgt_eq E.gen hn
  obtain ⟨-, v, d, k, hs, hc⟩ := no_near E hn (hA.shift E hn q (-1)) (c := [(1, .left, .start, .start)]) (f := 1) (by simp [IsCut.start]) ⟨e, by
    filter_upwards [h0, hq] with j a b
    rw [← a, b]; simp [lowsAt, lw]; ring⟩
  have p0 := fun s => (hs s .start .start (.one .start)).1
  simp only [start_low] at p0
  have h1 := hc .left _ (p0 .left).ne'
  have h2 := hc .right _ (p0 .right).ne'
  rw [Finset.sum_filter] at h1 h2
  simp [Fin.sum_univ_succ, start_low] at h1 h2
  omega

/-- **A least length of a side is the starting length of this side, or far from every number which was fixed before**, also after the target is added. -/
theorem low_far (hn : Here p ω n) {A : ℕ → ℤ} (hA : Ab p ω h m n A) {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) (ρ : ℤ)
    (h0 : Fixed fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j) : ∀ᶠ j in atTop, lw p ω h m n s t u j = lw p ω h m n s .start .start j := by
  obtain ⟨e, h0⟩ := h0
  obtain ⟨q, hq⟩ := tgt_eq E.gen hn
  obtain ⟨-, v, d, k, hs, hc⟩ := no_near E hn (hA.shift E hn (ρ * q) (-ρ)) (c := [(1, s, t, u), (ρ, .left, .start, .start)]) (f := ρ) (by simp [IsCut.start, W.fst, W.lst]) ⟨e, by
    filter_upwards [h0, hq] with j a b
    rw [← a, b]; simp [lowsAt, lw]; ring⟩
  by_cases he : limLow h m (path v) s t u = limLow h m (path v) s .start .start
  · exact E.gen.eqv n s t u .start .start hn W (.one .start) _ (hs s t u W).2 (he ▸ (hs s .start .start (.one .start)).2)
  · exfalso
    have h1 := hc s _ (hs s t u W).1.ne'
    rw [start_low] at he
    have h2 : ∀ s' : F14.Side, ¬ (s' = s ∧ sideVal (path v) s' 0 = limLow h m (path v) s t u) := by rintro s' ⟨rfl, h⟩; exact he h.symm
    rw [Finset.sum_filter, ite_eq_right he] at h1
    simp [Fin.sum_univ_succ, start_low, h2] at h1

end CriticalFK.P2263
#print axioms CriticalFK.P2263.low_far
