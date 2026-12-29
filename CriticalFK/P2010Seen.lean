import CriticalFK.P2010Read

/-! P2010: "near a limit label" in countable form (`Seen`): sound and complete at a regular sample, and measurable. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2010
open S48 S07 S09

variable {Ω : Type} [MeasurableSpace Ω]

/-- The state after (before) the jump `j`. -/
abbrev tm (T : TreeSpace Ω) (ω : Ω) (j : ℕ) : ℝ≥0 := (P660.jumpAt (T.path ω) j).1

/-- The place `k` lies between the place `p` and the state `(j, post)`. -/
def Btw (T : TreeSpace Ω) (ω : Ω) (a : S07.Side) (j : ℕ) (post : Bool) (p k : Pt) : Prop :=
  Ok T ω a k ∧ co T ω a p ≤ co T ω a k ∧ co T ω a k ≤ stateCoordinate (T.path ω) a (tm T ω j) post

/-- Time `x`, height `y`, side length `l` and place `q` are near those of a limit label: near the lowest place between `p` and `(j, post)`. -/
def Seen (T : TreeSpace Ω) (ω : Ω) (a : S07.Side) (ε x y l : ℝ) (q : ST3.Sphere) : Prop :=
  ∃ (j : ℕ) (post : Bool) (p : Pt) (N : ℕ), (jumpEnumeration (T.path ω) j).isSome = true ∧ (P660.jumpAt (T.path ω) j).2 = a ∧ |x - tm T ω j| < ε ∧
    |l - stateHeight (T.path ω) a (tm T ω j) post| < ε ∧ Btw T ω a j post p p ∧
    ∀ k, Btw T ω a j post p k → (∀ k', Btw T ω a j post p k' → hgt T ω a k < hgt T ω a k' + 1 / ((N : ℝ) + 1)) →
      |y - hgt T ω a k| < ε ∧ dist q (OnePoint.some (wi T ω a k)) < ε

variable {T : TreeSpace Ω} {ω : Ω} {a : S07.Side}

section
variable (h : StepGeometry (T.step ω)) (hI : IntrinsicClock (T.path ω))
include h hI

theorem Seen.sound {ε x y l : ℝ} {q : ST3.Sphere} (H : Seen T ω a ε x y l q) : ∃ (t : ℝ≥0) (post : Bool) (r : ℝ), (t : ℝ≥0∞) < (T.path ω).1 ∧
    (post = false → 0 < t) ∧ 0 ≤ r ∧ r ≤ stateHeight (T.path ω) a t post ∧ |x - t| < ε ∧ |y - r| ≤ ε ∧ |l - stateHeight (T.path ω) a t post| < ε ∧
    dist q (OnePoint.some (Bstate (T.branch ω) a t post r)) ≤ ε := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  obtain ⟨j, post, p, N, h1, h2, h3, h4, h5, h6⟩ := H
  have hj := jumpAt_jump h1
  have ht : (tm T ω j : ℝ≥0∞) < (T.path ω).1 := hj.2.1
  have hpos : post = false → 0 < tm T ω j := fun _ => hj.1
  have hm := P183.coordinate_mem hb a post ht
  change 1 ≤ stateCoordinate (T.path ω) a (tm T ω j) post ∧ stateCoordinate (T.path ω) a (tm T ω j) post < contourEnd (T.path ω) a at hm
  have hst := P183.height_state hb a post ht hpos
  change contourHeight (T.path ω) a (stateCoordinate (T.path ω) a (tm T ω j) post) = stateHeight (T.path ω) a (tm T ω j) post at hst
  set u := stateCoordinate (T.path ω) a (tm T ω j) post with hu
  have hp0 := (pt_mem h h5.1).1
  have hpu : co T ω a p ≤ u := h5.2.2
  have hf : ContinuousOn (contourHeight (T.path ω) a) (Icc 0 (contourEnd (T.path ω) a)) := (hb.2.2.2 a).1
  have hg : ContinuousOn (branchPoint (T.branch ω) a) (Icc 0 (contourEnd (T.path ω) a)) := (hb.2.2.2 a).2
  have hsub : Icc (co T ω a p) u ⊆ Icc 0 (contourEnd (T.path ω) a) := Icc_subset_Icc hp0 hm.2.le
  obtain ⟨ρ, hρ, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, left_mem_Icc.2 hpu⟩ (hf.mono hsub)
  have hcl : ρ ∈ closure {r | ∃ k, Btw T ω a j post p k ∧ co T ω a k = r} := by
    rcases hpu.eq_or_lt with he | hlt
    · obtain rfl : ρ = co T ω a p := le_antisymm (he ▸ hρ.2) hρ.1
      exact subset_closure ⟨p, h5, rfl⟩
    · rw [← closure_Ioo hlt.ne] at hρ
      refine closure_minimal (fun s hs => ?_) isClosed_closure hρ
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨k, k1, k2, k3⟩ := pt_dense (a := a) h hI (hp0.trans (le_max_left (co T ω a p) (s - δ))) (max_lt hs.1 (by linarith)) (hs.2.le.trans hm.2.le)
      have k4 := (le_max_left _ _).trans_lt k2
      have k5 := (le_max_right _ _).trans_lt k2
      exact ⟨_, ⟨k, ⟨k1, k4.le, k3.le.trans hs.2.le⟩, rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose k hk hkr using hr
  have hkI : ∀ n, co T ω a (k n) ∈ Icc 0 (contourEnd (T.path ω) a) := fun n => pt_mem h (hk n).1
  have hl : Tendsto (fun n => co T ω a (k n)) atTop (𝓝[Icc 0 (contourEnd (T.path ω) a)] ρ) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [hkr] using hlim, Eventually.of_forall hkI⟩
  have l1 : Tendsto (fun n => hgt T ω a (k n)) atTop (𝓝 (contourHeight (T.path ω) a ρ)) := (hf ρ (hsub hρ)).tendsto.comp hl
  have l2 : Tendsto (fun n => wi T ω a (k n)) atTop (𝓝 (branchPoint (T.branch ω) a ρ)) :=
    ((hg ρ (hsub hρ)).tendsto.comp hl).congr fun n => pt_val h (hk n).1
  have hev : ∀ᶠ n in atTop, |y - hgt T ω a (k n)| < ε ∧ dist q (OnePoint.some (wi T ω a (k n))) < ε := by
    filter_upwards [l1.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)))] with n hn
    exact h6 _ (hk n) fun k' hk' => hn.trans_le (add_le_add_left (hmin ⟨hk'.2.1, hk'.2.2⟩) _)
  have hch : ρ ∈ branchPrefixChoices (T.branch ω) a u (contourHeight (T.path ω) a ρ) :=
    ⟨hp0.trans hρ.1, hρ.2, hm.2.le, rfl, fun s hs => hmin ⟨hρ.1.trans hs.1, hs.2⟩⟩
  refine ⟨tm T ω j, post, contourHeight (T.path ω) a ρ, ht, hpos, P183.height_nonneg hb.1 a hch.1, ?_, h3, ?_, h4, ?_⟩
  · rw [← hst]; exact hmin ⟨hpu, le_rfl⟩
  · exact le_of_tendsto ((tendsto_const_nhds.sub l1).abs) (hev.mono fun n hn => hn.1.le)
  · have e : Bstate (T.branch ω) a (tm T ω j) post (contourHeight (T.path ω) a ρ) = branchPoint (T.branch ω) a ρ := (P183.point_eq_B hb a hch).symm
    rw [e]
    exact le_of_tendsto (tendsto_const_nhds.dist ((OnePoint.continuous_coe.tendsto _).comp l2)) (hev.mono fun n hn => hn.2.le)

theorem seen_of {ε x y l r : ℝ} {q : ST3.Sphere} {t : ℝ≥0} {post : Bool} (ht : (t : ℝ≥0∞) < (T.path ω).1) (h0 : post = false → 0 < t)
    (hr0 : 0 ≤ r) (hr : r ≤ stateHeight (T.path ω) a t post) (h1 : |x - t| < ε) (h2 : |y - r| < ε) (h3 : |l - stateHeight (T.path ω) a t post| < ε)
    (h4 : dist q (OnePoint.some (Bstate (T.branch ω) a t post r)) < ε) : Seen T ω a ε x y l q := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  have hm := P183.coordinate_mem hb a post ht
  change 1 ≤ stateCoordinate (T.path ω) a t post ∧ stateCoordinate (T.path ω) a t post < contourEnd (T.path ω) a at hm
  have hst := P183.height_state hb a post ht h0
  change contourHeight (T.path ω) a (stateCoordinate (T.path ω) a t post) = stateHeight (T.path ω) a t post at hst
  set u := stateCoordinate (T.path ω) a t post with hu
  have hf : ContinuousOn (contourHeight (T.path ω) a) (Icc 0 (contourEnd (T.path ω) a)) := (hb.2.2.2 a).1
  have hg : ContinuousOn (branchPoint (T.branch ω) a) (Icc 0 (contourEnd (T.path ω) a)) := (hb.2.2.2 a).2
  have hu0 : (0 : ℝ) ≤ u := zero_le_one.trans hm.1
  obtain ⟨ρ, hρ⟩ := P183.choices_nonempty hb a hu0 hm.2.le hr0 (hr.trans_eq hst.symm)
  have hρr : contourHeight (T.path ω) a ρ = r := hρ.2.2.2.1
  have hd : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose j post' j1 j2 j3 j4 using fun n => state_near (a := a) h hI ht h0 (hd n)
  have lim : ∀ {f : ℕ → ℝ} {y : ℝ}, (∀ k, |f k - y| < 1 / ((k : ℝ) + 1)) → Tendsto f atTop (𝓝 y) := fun h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (h k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have lu := lim j4
  have hjm : ∀ n, stateCoordinate (T.path ω) a (tm T ω (j n)) (post' n) ∈ Icc 0 (contourEnd (T.path ω) a) := fun n =>
    have := P183.coordinate_mem hb a (post' n) (jumpAt_jump (j1 n)).2.1
    ⟨zero_le_one.trans this.1, this.2.le⟩
  have hjs : ∀ n, contourHeight (T.path ω) a (stateCoordinate (T.path ω) a (tm T ω (j n)) (post' n)) = stateHeight (T.path ω) a (tm T ω (j n)) (post' n) :=
    fun n => P183.height_state hb a (post' n) (jumpAt_jump (j1 n)).2.1 fun _ => (jumpAt_jump (j1 n)).1
  have ls : Tendsto (fun n => stateHeight (T.path ω) a (tm T ω (j n)) (post' n)) atTop (𝓝 (stateHeight (T.path ω) a t post)) := by
    rw [← hst]
    exact ((hf u ⟨hu0, hm.2.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lu, Eventually.of_forall hjm⟩)).congr hjs
  have hrn : ∀ n, min ρ (stateCoordinate (T.path ω) a (tm T ω (j n)) (post' n)) ≤ contourEnd (T.path ω) a := fun n => (min_le_right _ _).trans (hjm n).2
  choose p p1 p2 p3 using fun n => pt_left (a := a) h hI (le_min hρ.1 (hjm n).1) (hrn n) (hd n)
  have lp : Tendsto (fun n => co T ω a (p n)) atTop (𝓝 ρ) := by
    have l1 : Tendsto (fun n => min ρ (stateCoordinate (T.path ω) a (tm T ω (j n)) (post' n))) atTop (𝓝 ρ) := by
      have := (tendsto_const_nhds (x := ρ)).min lu
      rwa [min_eq_left hρ.2.1] at this
    have l2 := l1.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at l2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l2 l1 (fun n => (p3 n).le) p2
  by_contra hcon
  have hbad : ∀ᶠ n in atTop, ∃ k, Btw T ω a (j n) (post' n) (p n) k ∧ hgt T ω a k < hgt T ω a (p n) + 1 / ((n : ℝ) + 1) ∧
      ¬ (|y - hgt T ω a k| < ε ∧ dist q (OnePoint.some (wi T ω a k)) < ε) := by
    filter_upwards [((tendsto_const_nhds (x := x)).sub (lim j3)).abs.eventually (gt_mem_nhds h1), ((tendsto_const_nhds (x := l)).sub ls).abs.eventually (gt_mem_nhds h3)]
      with n n1 n2
    by_contra hno
    have hself : Btw T ω a (j n) (post' n) (p n) (p n) := ⟨p1 n, le_rfl, (p2 n).trans (min_le_right _ _)⟩
    exact hcon ⟨j n, post' n, p n, n, j1 n, j2 n, n1, n2, hself, fun k k1 k2 => by
      by_contra k3; exact hno ⟨k, k1, k2 _ hself, k3⟩⟩
  obtain ⟨k, hk⟩ := hbad.choice
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hkU := Filter.Eventually.filter_mono hU hk
  obtain ⟨κ, hκ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := contourEnd (T.path ω) a)).ultrafilter_le_nhds (U.map fun n => co T ω a (k n)) (by
    simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    filter_upwards [hkU] with n hn using pt_mem h hn.1.1)
  have hlim : Tendsto (fun n => co T ω a (k n)) U (𝓝 κ) := hlim
  have hw : Tendsto (fun n => co T ω a (k n)) U (𝓝[Icc 0 (contourEnd (T.path ω) a)] κ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hkU.mono fun n hn => pt_mem h hn.1.1⟩
  have l1 : Tendsto (fun n => hgt T ω a (k n)) U (𝓝 (contourHeight (T.path ω) a κ)) := (hf κ hκ).tendsto.comp hw
  have l2 : Tendsto (fun n => wi T ω a (k n)) U (𝓝 (branchPoint (T.branch ω) a κ)) :=
    ((hg κ hκ).tendsto.comp hw).congr' (hkU.mono fun n hn => pt_val h hn.1.1)
  have hκ1 : ρ ≤ κ := le_of_tendsto_of_tendsto (lp.mono_left hU) hlim (hkU.mono fun n hn => hn.1.2.1)
  have hκ2 : κ ≤ u := le_of_tendsto_of_tendsto hlim (lu.mono_left hU) (hkU.mono fun n hn => hn.1.2.2)
  have hρE : ρ ∈ Icc 0 (contourEnd (T.path ω) a) := ⟨hρ.1, hρ.2.1.trans hm.2.le⟩
  have lf : Tendsto (fun n => hgt T ω a (p n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    have := ((hf ρ hρE).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lp, Eventually.of_forall fun n => pt_mem h (p1 n)⟩)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero, hρr] at this
  have hκ3 : contourHeight (T.path ω) a κ ≤ r := le_of_tendsto_of_tendsto l1 (lf.mono_left hU) (hkU.mono fun n hn => hn.2.1.le)
  have hκ4 : contourHeight (T.path ω) a κ = r := le_antisymm hκ3 (hρ.2.2.2.2 κ ⟨hκ1, hκ2⟩)
  have hch : κ ∈ branchPrefixChoices (T.branch ω) a u r := ⟨hκ.1, hκ2, hm.2.le, hκ4, fun s hs => hρ.2.2.2.2 s ⟨hκ1.trans hs.1, hs.2⟩⟩
  have e : Bstate (T.branch ω) a t post r = branchPoint (T.branch ω) a κ := (P183.point_eq_B hb a hch).symm
  rw [hκ4] at l1
  rw [e] at h4
  obtain ⟨n, n1, n2, n3⟩ := (hkU.and (((tendsto_const_nhds.sub l1).abs.eventually (gt_mem_nhds h2)).and
    ((tendsto_const_nhds.dist ((OnePoint.continuous_coe.tendsto _).comp l2)).eventually (gt_mem_nhds h4)))).exists
  exact n1.2.2 ⟨n2, n3⟩
end

/-! ## Measurability -/

section
variable (hT : IsDiskTree T) {X : Type} [MeasurableSpace X] {W : X → Ω} (hW : Measurable W) (a)
include hT hW

theorem measurable_jump (j : ℕ) : Measurable fun x => tm T (W x) j := ((P660.measurable_jumpAt j).comp (hT.2.2.1.comp hW)).fst

theorem measurable_before (j : ℕ) : Measurable fun x => contourBefore (T.path (W x)) a (tm T (W x) j) :=
  P142.measurable_before (hT.2.2.1.comp hW) (measurable_jump hT hW j) a
theorem measurable_after (j : ℕ) : Measurable fun x => contourAfter (T.path (W x)) a (tm T (W x) j) :=
  P142.measurable_after (hT.2.2.1.comp hW) (measurable_jump hT hW j) a

theorem measurable_co (p : Pt) : Measurable fun x => co T (W x) a p := by
  rcases p with ⟨j, q⟩ | q
  · exact ((measurable_before a hT hW j).const_mul _).add ((measurable_after a hT hW j).const_mul _)
  · exact measurable_const

theorem measurable_ht (p : Pt) : Measurable fun x => hgt T (W x) a p :=
  (P142.measurable_height a).comp ((hT.2.2.1.comp hW).prodMk (measurable_co a hT hW p))

theorem measurable_wi (p : Pt) : Measurable fun x => wi T (W x) a p := by
  have hp : Measurable fun x => T.path (W x) := hT.2.2.1.comp hW
  have hs : ∀ (b : S07.Side) (j : ℕ), Measurable fun x => sideLeft (T.path (W x)) b (tm T (W x) j) := fun b j =>
    (P142.measurable_left_joint b).comp (hp.prodMk (measurable_jump hT hW j))
  have hs' : ∀ (b : S07.Side) (j : ℕ), Measurable fun x => sidePath (T.path (W x)) b (tm T (W x) j) := fun b j =>
    (P142.measurable_side_joint b).comp (hp.prodMk (measurable_jump hT hW j))
  rcases p with ⟨j, q⟩ | q
  · have h1 : Measurable fun x => turnOf T (W x) a j q :=
      Measurable.ite (measurableSet_lt measurable_const ((hs' a j).sub (hs a j))) measurable_const measurable_const
    exact (P1418.measurable_map2 hT j).comp (hW.prodMk (P660.measurable_label2.comp (((hT.2.1.comp (hT.2.2.2.1 j)).comp hW).prodMk h1)))
  · have h0 : ∀ b, Measurable fun x => sidePath (T.path (W x)) b 0 := fun b => (P142.measurable_side b 0).comp hp
    refine P660.measurable_label2.comp ((hT.2.1.comp hW).prodMk ?_)
    cases a
    · exact (h0 .left).sub ((h0 .left).const_mul _)
    · exact ((h0 .right).const_mul _).sub (h0 .right)

theorem measurableSet_seen {Q : X → ST3.Sphere} (hQ : Measurable Q) (ε x y l : ℝ) : MeasurableSet {v | Seen T (W v) a ε x y l (Q v)} := by
  have hp : Measurable fun x => T.path (W x) := hT.2.2.1.comp hW
  have lt {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun v => f v < g v := measurableSet_setOfPred.1 (measurableSet_lt hf hg)
  have le {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun v => f v ≤ g v := measurableSet_setOfPred.1 (measurableSet_le hf hg)
  have a1 (j : ℕ) : Measurable fun v => (jumpEnumeration (T.path (W v)) j).isSome = true := measurableSet_setOfPred.1 (hp (P908.measurableSet_some j))
  have a2 (j : ℕ) : Measurable fun v => (P660.jumpAt (T.path (W v)) j).2 = a :=
    measurableSet_setOfPred.1 (((P660.measurable_jumpAt j).comp hp).snd (measurableSet_singleton a))
  have a3 (j : ℕ) : Measurable fun v => (tm T (W v) j : ℝ) := (measurable_jump hT hW j).coe_nnreal_real
  have a4 (j : ℕ) (post : Bool) : Measurable fun v => stateHeight (T.path (W v)) a (tm T (W v) j) post := by
    cases post
    · exact (P142.measurable_left_joint a).comp (hp.prodMk (measurable_jump hT hW j))
    · exact (P142.measurable_side_joint a).comp (hp.prodMk (measurable_jump hT hW j))
  have a5 (j : ℕ) (post : Bool) : Measurable fun v => stateCoordinate (T.path (W v)) a (tm T (W v) j) post := by
    cases post
    · simpa [stateCoordinate] using measurable_before a hT hW j
    · simpa [stateCoordinate] using measurable_after a hT hW j
  have a6 (p : Pt) : Measurable fun v => Ok T (W v) a p := by
    rcases p with ⟨j, q⟩ | q
    · exact (a1 j).and ((a2 j).and measurable_const)
    · exact measurable_const
  have a7 (j : ℕ) (post : Bool) (p k : Pt) : Measurable fun v => Btw T (W v) a j post p k :=
    (a6 k).and ((le (measurable_co a hT hW p) (measurable_co a hT hW k)).and (le (measurable_co a hT hW k) (a5 j post)))
  have ab {f : X → ℝ} (hf : Measurable f) (c : ℝ) : Measurable fun v => |c - f v| := by
    simpa [Real.norm_eq_abs] using (measurable_const.sub hf).norm
  refine measurableSet_setOfPred.2 (.exists fun j => .exists fun post => .exists fun p => .exists fun N => ?_)
  refine (a1 j).and ((a2 j).and ((lt (ab (a3 j) x) measurable_const).and ((lt (ab (a4 j post) l) measurable_const).and ((a7 j post p p).and
    (.forall fun k => (a7 j post p k).imp ((Measurable.forall fun k' => (a7 j post p k').imp
      (lt (measurable_ht a hT hW k) ((measurable_ht a hT hW k').add_const _))).imp ((lt (ab (measurable_ht a hT hW k) y) measurable_const).and
        (lt (hQ.dist (OnePoint.continuous_coe.measurable.comp (measurable_wi a hT hW k))) measurable_const))))))))
end
end CriticalFK.P2010
