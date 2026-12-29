import CriticalFK.P187Good

/-! Both conclusions of Lemma 5.14 on a good sample. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {D : Type} {β : S07.Branch D}
  {r : ℕ → OccurrenceReadout}

/-- Without a jump on a side its two copies are one point of the contour. -/
lemma copies_eq (a : S07.Side) {t : ℝ≥0}
    (h : S07.sidePath (S07.branchPath β) a t = S07.sideLeft (S07.branchPath β) a t)
    (p q : Bool) : stateCoordinate (S07.branchPath β) a t p =
      stateCoordinate (S07.branchPath β) a t q := by
  have h1 : S07.contourAfter (S07.branchPath β) a t = S07.contourBefore (S07.branchPath β) a t := by
    have : S07.durationAt (S07.branchPath β) a t = fun _ => 0 := by
      funext n
      unfold S07.durationAt
      split_ifs with hj
      · exact absurd (sub_eq_zero.2 h) (P183.isJump_of_enum hj).2.2
      · rfl
    rw [S07.contourAfter, this]; simp
  cases p <;> cases q <;> simp [stateCoordinate, h1]

lemma loc_of_proposes {i : ℕ → ℕ} {o : ℕ → F14.Occurrence} {z : ℂ}
    (hz : Proposes b P r β i o z) : ∃ t : ℝ≥0,
      (t : ℝ≥0∞) < (S07.branchPath β).1 ∧
      ∀ (U : Ultrafilter ℕ) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0), (U : Filter ℕ) ≤ atTop → t < H →
        FR U P b r β H l → ∃ p a h, Loc U P b r H l i o t p a h ∧ z = Bstate β (cs a) t p h := by
  obtain ⟨t, post, a, h, h1, h2, h3, h4, h5, h6, h7, ⟨c, h8, h9⟩, h10⟩ := hz
  refine ⟨t, h1, fun U H l hU hH F => ?_⟩
  obtain ⟨p, hp⟩ := F.exists_at hH (h6.mono_left hU)
  refine ⟨p, a, h, ⟨hp, hU h5, h7.mono_left hU⟩, ?_⟩
  have h11 : stateHeight (S07.branchPath β) (cs a) t post =
      stateHeight (S07.branchPath β) (cs a) t p := by
    refine tendsto_nhds_unique (h9.mono_left hU) ((F.at_limit hp a).congr' ?_)
    filter_upwards [hU h8] with n hn
    rw [sd, ← ht_eq hn]; simp
  rw [h10]
  by_cases hpq : post = p
  · rw [hpq]
  have h12 : S07.sidePath (S07.branchPath β) (cs a) t = S07.sideLeft (S07.branchPath β) (cs a) t := by
    cases post <;> cases p <;> simp_all [stateHeight]
  rw [Bstate, Bstate, copies_eq (cs a) h12 post p]

/-- Spatial consistency for the whole sequence. -/
theorem Good.consistent (G : Good P b r β) {i j : ℕ → ℕ} {o q : ℕ → F14.Occurrence} {z w : ℂ}
    (hz : Proposes b P r β i o z) (hw : Proposes b P r β j q w)
    (hv : ∀ᶠ n in atTop, (r n).vertex (i n) (o n) = (r n).vertex (j n) (q n)) : z = w := by
  obtain ⟨t, ht, h1⟩ := loc_of_proposes hz
  obtain ⟨s, hs, h2⟩ := loc_of_proposes hw
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (show ((max t s : ℝ≥0) : ℝ≥0∞) < (S07.branchPath β).1 by
      rcases max_choice t s with h | h <;> rw [h] <;> assumption)
  have h3 : max t s < H := by exact_mod_cast h3
  obtain ⟨l, K⟩ := G.hyp hU h4
  obtain ⟨p, a, h, L, rfl⟩ := h1 U H l hU ((le_max_left _ _).trans_lt h3) K.F
  obtain ⟨p', a', h', L', rfl⟩ := h2 U H l hU ((le_max_right _ _).trans_lt h3) K.F
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => le_total (i n) (j n)) with h5 | h5
  · exact same_times K L L' h5 (hU hv)
  · exact (same_times K L' L h5 (hU (hv.mono fun n hn => hn.symm))).symm

lemma floor_count {P : ℝ} (hP : 1 < P) (h : ℝ≥0) :
    ⌊(h : ℝ) * F05.peelingTime P⌋₊ = count P h := by
  have hp := time_pos hP
  refine le_antisymm ((le_count hP).2 ?_) (Nat.le_floor ?_)
  · rw [← NNReal.coe_le_coe, coe_tm hP, div_le_iff₀ hp]
    exact Nat.floor_le (by positivity)
  · have := (le_count hP).1 (le_refl (count P h))
    rwa [← NNReal.coe_le_coe, coe_tm hP, div_le_iff₀ hp] at this

/-- A vertex which stays in every compact piece has a position at every later time. -/
lemma late_position (G : Good P b r β) {i : ℕ → ℕ} {o : ℕ → F14.Occurrence} {z : ℂ}
    (hz : Proposes b P r β i o z)
    (hp : Persists b P r β (fun n => (r n).vertex (i n) (o n))) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < (S07.branchPath β).1 ∧ ∀ s : ℝ≥0, t < s →
      (s : ℝ≥0∞) < (S07.branchPath β).1 → ∃ a p h, 0 ≤ h ∧ (p = false → 0 < s) ∧
        h ≤ stateHeight (S07.branchPath β) (cs a) s p ∧ z = Bstate β (cs a) s p h := by
  obtain ⟨t, ht, h1⟩ := loc_of_proposes hz
  refine ⟨t, ht, fun s hts hs => ?_⟩
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have h3 : s < H := by exact_mod_cast h3
  obtain ⟨l, K⟩ := G.hyp hU h4
  obtain ⟨p, a, h, L, rfl⟩ := h1 U H l hU (hts.trans h3) K.F
  obtain ⟨p', hat⟩ := at_rat K.F h3
  obtain ⟨o', a', h', L', -, e⟩ := follow K.F K.hb K.hr K.hS L hat
    ((le_of_clock hts L.1.2.1 hat.2.1).mono fun n hn => hn.le) (by
      filter_upwards [hU (hp s hs)] with n ⟨q, h5, h6⟩
      rw [floor_count (G.one n)] at h5 h6
      exact ⟨q, h5, h6⟩)
  exact ⟨a', p', h', (L'.range K.F).1, hat.pos, (L'.range K.F).2, e⟩

/-- Terminal consistency for the whole sequence. -/
theorem Good.terminal (G : Good P b r β) {i : ℕ → ℕ} {o : ℕ → F14.Occurrence} {z : ℂ}
    (hz : Proposes b P r β i o z)
    (hp : Persists b P r β (fun n => (r n).vertex (i n) (o n))) :
    z = β.parent.chart β.parent.target := by
  have hb := G.hb
  set v := S07.branchPath β
  obtain ⟨t, ht, h1⟩ := late_position G hz hp
  set T := v.1.toNNReal
  have hT : (T : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hb.1.2.1.ne
  have htT : t < T := by rw [← hT] at ht; exact_mod_cast ht
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htT⟩
  let V : Ultrafilter ℝ≥0 := Ultrafilter.of (𝓝[<] T)
  have hV : (V : Filter ℝ≥0) ≤ 𝓝[<] T := Ultrafilter.of_le _
  have hper : Tendsto (fun s : ℝ≥0 => (v.2.val s).1 + (v.2.val s).2) (𝓝[<] T) (𝓝 0) := hb.1.2.2.1
  have hside : ∀ a s, S07.sidePath v a s ≤ (v.2.val s).1 + (v.2.val s).2 := by
    intro a s
    have e1 := P183.sidePath_nonneg hb.1 .left s
    have e2 := P183.sidePath_nonneg hb.1 .right s
    simp only [S07.sidePath, S07.coordinate] at e1 e2
    cases a <;> simp only [S07.sidePath, S07.coordinate] <;> linarith
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] T, ∀ a p, (p = false → 0 < s) →
      stateHeight v a s p ≤ ε := by
    intro ε hε
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htT).1
      (hper.eventually (gt_mem_nhds hε))
    filter_upwards [Ioo_mem_nhdsLT hu] with s hs a p _
    have e : ∀ c ∈ Ioo u T, S07.sidePath v a c ≤ ε := fun c hc =>
      (hside a c).trans (le_of_lt (hsub hc))
    cases p with
    | true => simpa [stateHeight] using e s hs
    | false =>
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨u, hs.1⟩
      simp only [stateHeight, Bool.false_eq_true, ite_false]
      refine le_of_tendsto (P183.tendsto_sideLeft v a s) ?_
      filter_upwards [Ioo_mem_nhdsLT hs.1] with c hc using e c ⟨hc.1, hc.2.trans hs.2⟩
  have hdata : ∀ᶠ s in 𝓝[<] T, ∃ x : F14.Side × Bool × ℝ, 0 ≤ x.2.2 ∧ (x.2.1 = false → 0 < s) ∧
      x.2.2 ≤ stateHeight v (cs x.1) s x.2.1 ∧ z = Bstate β (cs x.1) s x.2.1 x.2.2 ∧
      (s : ℝ≥0∞) < v.1 := by
    filter_upwards [Ioo_mem_nhdsLT htT] with s hs
    have hs' : (s : ℝ≥0∞) < v.1 := by rw [← hT]; exact_mod_cast hs.2
    obtain ⟨a, p, h, e1, e2, e3, e4⟩ := h1 s hs.1 hs'
    exact ⟨(a, p, h), e1, e2, e3, e4, hs'⟩
  let x : ℝ≥0 → F14.Side × Bool × ℝ := fun s => if h : ∃ x : F14.Side × Bool × ℝ, 0 ≤ x.2.2 ∧
      (x.2.1 = false → 0 < s) ∧ x.2.2 ≤ stateHeight v (cs x.1) s x.2.1 ∧
      z = Bstate β (cs x.1) s x.2.1 x.2.2 ∧ (s : ℝ≥0∞) < v.1 then h.choose else (.left, true, 0)
  have hx : ∀ᶠ s in 𝓝[<] T, 0 ≤ (x s).2.2 ∧ ((x s).2.1 = false → 0 < s) ∧
      (x s).2.2 ≤ stateHeight v (cs (x s).1) s (x s).2.1 ∧
      z = Bstate β (cs (x s).1) s (x s).2.1 (x s).2.2 ∧ (s : ℝ≥0∞) < v.1 := by
    filter_upwards [hdata] with s hs
    simp only [x, hs, dite_true]
    exact hs.choose_spec
  have hh0 : Tendsto (fun s => (x s).2.2) V (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hV hx, hV (hsmall (ε / 2) (half_pos hε))] with s e1 e2
    have := e1.2.2.1.trans (e2 _ _ e1.2.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg e1.1]; linarith
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ s in V, (x s).1 = a := by
    by_cases h : ∀ᶠ s in V, (x s).1 = .left
    · exact ⟨_, h⟩
    · refine ⟨.right, (Ultrafilter.eventually_not.2 h).mono fun n hn => ?_⟩
      cases h : (x n).1
      · exact absurd h hn
      · rfl
  set E := S07.contourEnd v (cs a)
  have hmem : ∀ᶠ s in V, stateCoordinate v (cs a) s (x s).2.1 ∈ Icc 0 E := by
    filter_upwards [hV hx] with s e1
    have := P183.coordinate_mem hb (cs a) (x s).2.1 e1.2.2.2.2
    exact ⟨zero_le_one.trans this.1, this.2.le⟩
  obtain ⟨u, hu, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := E)).ultrafilter_le_nhds
    (V.map fun s => stateCoordinate v (cs a) s (x s).2.1) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]; exact hmem)
  have hlim : Tendsto (fun s => stateCoordinate v (cs a) s (x s).2.1) V (𝓝 u) := hlim
  have hu0 := P183.height_nonneg hb.1 (cs a) hu.1
  have hD := P183.D5_B_of D β hb
  let pt : BranchPrefixDomain β (cs a) := ⟨(u, 0), hu.1, hu.2, le_rfl, hu0⟩
  let f : ℝ≥0 → BranchPrefixDomain β (cs a) := fun s =>
    if h : 0 ≤ stateCoordinate v (cs a) s (x s).2.1 ∧ stateCoordinate v (cs a) s (x s).2.1 ≤ E ∧
      0 ≤ (x s).2.2 ∧ (x s).2.2 ≤ S07.contourHeight v (cs a) (stateCoordinate v (cs a) s (x s).2.1)
    then ⟨(stateCoordinate v (cs a) s (x s).2.1, (x s).2.2), h⟩ else pt
  have hf : ∀ᶠ s in V, (f s).val = (stateCoordinate v (cs a) s (x s).2.1, (x s).2.2) := by
    filter_upwards [hV hx, hmem, ha] with s e1 e2 e3
    have h : 0 ≤ stateCoordinate v (cs a) s (x s).2.1 ∧ stateCoordinate v (cs a) s (x s).2.1 ≤ E ∧
      0 ≤ (x s).2.2 ∧
      (x s).2.2 ≤ S07.contourHeight v (cs a) (stateCoordinate v (cs a) s (x s).2.1) := by
      refine ⟨e2.1, e2.2, e1.1, ?_⟩
      rw [P183.height_state hb (cs a) _ e1.2.2.2.2 e1.2.1, ← e3]
      exact e1.2.2.1
    simp only [f, h, and_self, dite_true]
  have hfl : Tendsto f V (𝓝 pt) := by
    rw [tendsto_subtype_rng]
    exact (hlim.prodMk_nhds hh0).congr' (hf.mono fun s hs => hs.symm)
  have hend := ((hD.2.1 (cs a)).tendsto pt).comp hfl
  have hzz : branchPrefixMap β (cs a) pt = β.parent.chart β.parent.target :=
    hD.2.2.1 (cs a) u hu.1 hu.2 hu0
  rw [← hzz]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hend
  filter_upwards [hf, hV hx, ha] with s e1 e2 e3
  rw [e2.2.2.2.1, e3, Function.comp_apply, branchPrefixMap, e1, Bstate]

end CriticalFK.P187
