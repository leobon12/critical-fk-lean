import CriticalFK.P2005Fan
import CriticalFK.P1860Chain
import CriticalFK.P1553Trans
import CriticalFK.P1855Geo

/-! P2005, part 5 (deterministic): **`P1553.Finish` for one exploration** whose callers have good branches (`Fan`, `P1860.NiceFan`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open CriticalFK.I01
open S07 P1862 P1552 P1553
open K13 (Data Met)

/-! ### Paths -/

theorem icc_right {u L : ℝ≥0} (h : u < L) : Icc 0 L ∈ 𝓝[>] u :=
  mem_of_superset (Ioo_mem_nhdsGT h) fun _ hx => ⟨zero_le, hx.2.le⟩

section path
variable {v : CornerPath} {a : S07.Side}

/-- The side is bounded away from 0 up to every time before the end. -/
theorem side_floor (hR : CornerRegular v) (a : S07.Side) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < v.1) : 0 < sInf (sidePath v a '' Iic u) := by
  have hpos : ∀ s ≤ u, 0 < sidePath v a s := fun s hs => by
    have := hR.2.2.2.1 s (lt_of_le_of_lt (by exact_mod_cast hs) hu)
    cases a
    exacts [this.1, this.2]
  have hne : (sidePath v a '' Iic u).Nonempty := ⟨_, u, self_mem_Iic, rfl⟩
  have hb : BddBelow (sidePath v a '' Iic u) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg hR a r⟩
  refine lt_of_le_of_ne (le_csInf hne (by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg hR a r)) fun h0 => ?_
  -- times at which the side is small
  have hex : ∀ n : ℕ, ∃ s ∈ Iic u, sidePath v a s < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne (show sInf (sidePath v a '' Iic u) < 1 / ((n : ℝ) + 1) by rw [← h0]; positivity)
    exact ⟨s, hs, h⟩
  choose s hs hlt using hex
  have hK : IsCompact (Icc (0 : ℝ≥0) u) := isCompact_Icc
  obtain ⟨t, ht, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => ⟨zero_le, hs n⟩
  have hsmall : Tendsto (fun n => sidePath v a (s (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => P1904.side_nonneg hR a _) (fun n => (hlt (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hcad := P142.cadlag_side v a
  by_cases hf : ∃ᶠ n in atTop, s (φ n) < t
  · have h0t : 0 < t := by obtain ⟨n, hn⟩ := hf.exists; exact pos_of_gt hn
    have h1 : 0 < sideLeft v a t := hR.2.2.2.2.1 a t h0t (lt_of_le_of_lt (by exact_mod_cast ht.2) hu)
    have h2 : ∀ᶠ r in 𝓝[<] t, sideLeft v a t / 2 < sidePath v a r := (hcad.tendsto_nhdsLT_leftLim t).eventually (lt_mem_nhds (half_lt_self h1))
    have h3 : ∀ᶠ n in atTop, s (φ n) < t → sideLeft v a t / 2 < sidePath v a (s (φ n)) := hlim.eventually (eventually_nhdsWithin_iff.1 h2)
    have h4 : ∀ᶠ n in atTop, sidePath v a (s (φ n)) < sideLeft v a t / 2 := hsmall.eventually (gt_mem_nhds (half_pos h1))
    obtain ⟨n, n1, n2, n3⟩ := (hf.and_eventually (h3.and h4)).exists
    exact absurd (n2 n1) (not_lt.2 n3.le)
  · have h1 : ∀ᶠ n in atTop, t ≤ s (φ n) := (not_frequently.1 hf).mono fun n hn => not_lt.1 hn
    have h2 : Tendsto (sidePath v a) (𝓝[≥] t) (𝓝 (sidePath v a t)) := continuousWithinAt_Ioi_iff_Ici.1 (hcad.isRightContinuous t)
    have h3 : Tendsto (fun n => sidePath v a (s (φ n))) atTop (𝓝 (sidePath v a t)) := h2.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, h1⟩)
    exact (hpos t ht.2).ne (tendsto_nhds_unique hsmall h3)

end path

/-! ### One caller -/

section caller
variable {r : P1832.Tour} {n : ℕ}

theorem height_eq (r : P1832.Tour) (n j i : ℕ) (σ : S07.Side) : P1553.height r.2 n j σ i = between (marks r n) j σ i := by cases σ <;> rfl

theorem jump_iff {j : ℕ} {σ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life r.2 n j) :
    jump r.2 n j σ u ≠ 0 ↔ IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) (u, σ) := ⟨fun h => ⟨h0, hu, h⟩, fun h => h.2.2⟩

theorem piece_eq {j : ℕ} {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D} (h : Piece (marks r n) (P1862.height r n) (filling r n) j e k) :
    piece r.2 n j e.2 e.1 = (K13.quantum r.2.1 n).embed '' S10.childDomain k := by
  have h1 : jumpComponent (K13.branchOf r.2.1 n j) e.1 e.2 = some k := h.2
  unfold P1552.piece; rw [h1]; rfl

/-- The remnant contains the closed piece of every later jump. -/
theorem piece_sub {j : ℕ} {u : ℝ≥0} {e : ℝ≥0 × S07.Side} (h : u < e.1) (hj : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) e) :
    closure (piece r.2 n j e.2 e.1) ⊆ remnant r.2 n j u :=
  closure_mono fun _ hz => mem_iUnion₂.2 ⟨e, ⟨h, hj.2.1, hj.2.2⟩, hz⟩

variable (F : Fan (marks r n) (P1862.height r n) (filling r n)) (N : P1860.NiceFan r.2.1 n)
include F

theorem touches {j : ℕ} {e : ℝ≥0 × S07.Side} (hj : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) e) :
    track r.2 n j e.1 ∈ closure (piece r.2 n j e.2 e.1) := by
  obtain ⟨k, hk⟩ := P229.component_some (F.matched j) hj
  obtain ⟨m, hm, ht, -⟩ := P229.component_mem hk
  rw [piece_eq (e := e) ⟨hj, hk⟩]
  have h1 := (F.run j).root m k hm
  rw [ht] at h1
  exact image_closure_subset_closure_image (K13.quantum r.2.1 n).continuous_embed (mem_image_of_mem _ h1)

theorem track_cont (j : ℕ) : ContinuousOn (track r.2 n j) {u | (u : ℝ≥0∞) < life r.2 n j} := by
  have hN := F.run j
  have hl : (((br (marks r n) (P1862.height r n) (filling r n) j).exploration.lifetime).toNNReal : ℝ≥0∞) = life r.2 n j := ENNReal.coe_toNNReal hN.dies.ne
  have h1 := (K13.quantum r.2.1 n).continuous_embed.comp_continuousOn hN.trunk.1
  refine (h1.mono fun u hu => ⟨zero_le, ?_⟩).congr fun u hu => ?_
  · have h2 : (u : ℝ≥0∞) < life r.2 n j := hu
    rw [← hl] at h2; exact (ENNReal.coe_lt_coe.1 h2).le
  · exact congrArg _ (completedTrunk_before (br (marks r n) (P1862.height r n) (filling r n) j) u hu).symm

theorem around {j : ℕ} {u x : ℝ≥0} (hux : u ≤ x) (hx : (x : ℝ≥0∞) < life r.2 n j) : track r.2 n j x ∈ remnant r.2 n j u := by
  refine isClosed_closure.closure_subset (mem_closure_iff_nhds.2 fun O hO => ?_)
  have h1 : ∀ᶠ s in 𝓝[>] x, track r.2 n j s ∈ O ∧ (s : ℝ≥0∞) < life r.2 n j := by
    have ho : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < life r.2 n j} := isOpen_lt ENNReal.continuous_coe continuous_const
    exact ((((track_cont F j).continuousAt (ho.mem_nhds hx)).eventually hO).and (ho.mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_of_pos_right x one_pos)).1 h1
  obtain ⟨t', t1, t2⟩ := exists_between (show x < t from ht)
  obtain ⟨s, s1, s2⟩ := P472.jumps_dense (F.clock j) .left t1 (hs ⟨t1, t2⟩).2
  exact ⟨_, (hs ⟨s1.1, s1.2.trans t2⟩).1, piece_sub (e := (s, .left)) (hux.trans_lt s1.1) s2 (touches F s2)⟩

theorem joined {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) : IsPreconnected (remnant r.2 n j u) := by
  let I : Set (ℝ≥0 × S07.Side) := {e | u < e.1 ∧ IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) e}
  let A : Set Sph := track r.2 n j '' {s | u < s ∧ (s : ℝ≥0∞) < life r.2 n j}
  have hoc : OrdConnected {s : ℝ≥0 | u < s ∧ (s : ℝ≥0∞) < life r.2 n j} :=
    ⟨fun a ha b hb s hs => ⟨ha.1.trans_le hs.1, lt_of_le_of_lt (by exact_mod_cast hs.2) hb.2⟩⟩
  have hA : IsPreconnected A := hoc.isPreconnected.image _ ((track_cont F j).mono fun s hs => hs.2)
  have hAR : A ⊆ remnant r.2 n j u := by rintro _ ⟨s, hs, rfl⟩; exact around F hs.1.le hs.2
  have hpc : ∀ e ∈ I, IsPreconnected (closure (piece r.2 n j e.2 e.1)) := fun e he => by
    obtain ⟨k, hk⟩ := P229.component_some (F.matched j) he.2
    obtain ⟨m, hm, -⟩ := P229.component_mem hk
    rw [piece_eq (e := e) ⟨he.2, hk⟩]
    exact ((F.inside j e k ⟨he.2, hk⟩).1.image _ (K13.quantum r.2.1 n).continuous_embed.continuousOn).closure
  obtain ⟨s₀, s1, s2⟩ : ∃ s : ℝ≥0, u < s ∧ (s : ℝ≥0∞) < life r.2 n j := by
    obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hu
    exact ⟨s, by exact_mod_cast h1, h2⟩
  have hB : IsPreconnected (A ∪ ⋃ e ∈ I, closure (piece r.2 n j e.2 e.1)) := by
    have e1 : A ∪ ⋃ e ∈ I, closure (piece r.2 n j e.2 e.1) = ⋃₀ (insert A ((fun e => A ∪ closure (piece r.2 n j e.2 e.1)) '' I)) := by
      ext z
      simp only [mem_union, mem_iUnion, mem_sUnion, mem_insert_iff, mem_image, exists_prop]
      constructor
      · rintro (h | ⟨e, he, h⟩)
        · exact ⟨A, .inl rfl, h⟩
        · exact ⟨_, .inr ⟨e, he, rfl⟩, .inr h⟩
      · rintro ⟨_, rfl | ⟨e, he, rfl⟩, h⟩
        · exact .inl h
        · exact h.imp id fun h => ⟨e, he, h⟩
    rw [e1]
    refine isPreconnected_sUnion (track r.2 n j s₀) _ ?_ ?_
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · exact ⟨s₀, ⟨s1, s2⟩, rfl⟩
      · exact .inl ⟨s₀, ⟨s1, s2⟩, rfl⟩
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · exact hA
      · exact hA.union _ ⟨e.1, ⟨he.1, he.2.2.1⟩, rfl⟩ (touches F he.2) (hpc e he)
  refine hB.subset_closure (union_subset hAR (iUnion₂_subset fun e he => piece_sub he.1 he.2)) (closure_mono fun z hz => ?_)
  obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
  exact .inr (mem_iUnion₂.2 ⟨e, ⟨he.1, pos_of_gt he.1, he.2.1, he.2.2⟩, subset_closure hz⟩)

theorem in_ball {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) :
    (br (marks r n) (P1862.height r n) (filling r n) j).exploration.geometry.trunk u ∈ closedBall (0 : ℂ) 1 := by
  set B := br (marks r n) (P1862.height r n) (filling r n) j with hB
  have hl : (B.exploration.lifetime.toNNReal : ℝ≥0∞) = life r.2 n j := ENNReal.coe_toNNReal (F.run j).dies.ne
  have huL : u < B.exploration.lifetime.toNNReal := by rw [← ENNReal.coe_lt_coe, hl]; exact hu
  have hc : Tendsto (completedTrunk B) (𝓝[>] u) (𝓝 (completedTrunk B u)) :=
    ((F.run j).trunk.1 u ⟨zero_le, huL.le⟩).mono_left (nhdsWithin_le_of_mem (CriticalFK.P2005.icc_right huL))
  rw [← completedTrunk_before B u hu]
  refine isClosed_closedBall.mem_of_frequently_of_tendsto ?_ hc
  refine (frequently_iff.2 fun {S} hS => ?_)
  obtain ⟨t, ht, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' huL).1 hS
  obtain ⟨t', t1, t2⟩ := exists_between (lt_min (show u < t from ht) huL)
  obtain ⟨s, s1, s2⟩ := P472.jumps_dense (F.clock j) .left t1 (show (t' : ℝ≥0∞) < _ by
    refine lt_of_lt_of_eq ?_ hl; exact_mod_cast t2.trans_le (min_le_right _ _))
  obtain ⟨k, hk⟩ := P229.component_some (F.matched j) s2
  obtain ⟨m, hm, he, -⟩ := P229.component_mem hk
  have h1 := (F.run j).root m k hm
  rw [he] at h1
  refine ⟨s, hs ⟨s1.1, s1.2.trans (t2.trans_le (min_le_left _ _))⟩, ?_⟩
  rw [completedTrunk_before B s s2.2.1]
  exact closure_minimal ((F.inside j _ k ⟨s2, hk⟩).2.1.trans ball_subset_closedBall) isClosed_closedBall h1

include N

theorem apart {j i : ℕ} (h1 : P1553.height r.2 n j .right i < side r.2 n j .right 0) (h2 : P1553.height r.2 n j .left i < side r.2 n j .left 0) :
    P1553.height r.2 n j .right i = 0 ∧ P1553.height r.2 n j .left i = 0 := by
  obtain ⟨s, hs, H⟩ := N.disk
  obtain ⟨e1, e2, e3⟩ := N.ends
  by_cases hij : i = j
  · subst hij
    rw [height_eq, height_eq]
    exact ⟨P1904.between_self (m := marks r n) hs H (e3 i).1 _, P1904.between_self (m := marks r n) hs H (e3 i).1 _⟩
  exfalso
  have a1 : side r.2 n j .right 0 = K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n j) (K13.source r.2.1 n) := N.right j
  have a2 : side r.2 n j .left 0 = K13.arc (K13.rim r.2.1 n) (K13.source r.2.1 n) (K13.target r.2.1 n j) := N.left j
  have a3 : P1553.height r.2 n j .right i = K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n j) (K13.target r.2.1 n i) := rfl
  have a4 : P1553.height r.2 n j .left i = K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n i) (K13.target r.2.1 n j) := rfl
  obtain ⟨b1, b2⟩ := P1860.arcs_of hs H (e3 j).1 e1 (e3 j).2 rfl
  obtain ⟨b3, b4⟩ := P1860.arcs_of hs H (e3 j).1 (e3 i).1 (fun k => hij (e2 k).symm) rfl
  rw [a1, a3] at h1
  rw [a2, a4] at h2
  change K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n j) (K13.source r.2.1 n) = _ at b1
  change K13.arc (K13.rim r.2.1 n) (K13.source r.2.1 n) (K13.target r.2.1 n j) = _ at b2
  change K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n j) (K13.target r.2.1 n i) = _ at b3
  change K13.arc (K13.rim r.2.1 n) (K13.target r.2.1 n i) (K13.target r.2.1 n j) = _ at b4
  rw [b1, b3] at h1
  rw [b2, b4] at h2
  linarith

theorem below {j i : ℕ} {σ : S07.Side} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) (h : ∀ x ≤ u, P1553.height r.2 n j σ i < side r.2 n j σ x) :
    P1553.height r.2 n j σ i < sInf (side r.2 n j σ '' Iic u) := by
  obtain ⟨s, hs, H⟩ := N.disk
  have hbd : ∀ (a : S07.Side) (S : Set ℝ≥0), BddBelow (side r.2 n j a '' S) := fun a S =>
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (F.corner j) a r⟩
  by_cases hij : i = j
  · subst hij
    rw [height_eq, P1904.between_self (m := marks r n) hs H (N.ends.2.2 i).1]
    exact side_floor (F.corner i) σ hu
  obtain ⟨e, hj, h1, h2⟩ := F.stay i j hij
  by_cases hσ : e.2 = σ
  · subst hσ
    have hlt : u < e.1 := by
      by_contra k
      exact absurd (h e.1 (not_lt.1 k)) (not_lt.2 h1.le)
    refine lt_of_lt_of_le h2 (csInf_le_csInf (hbd _ _) ⟨_, u, self_mem_Iic, rfl⟩ (image_mono fun x hx => lt_of_le_of_lt hx hlt))
  · exfalso
    have h3 : P1553.height r.2 n j e.2 i < side r.2 n j e.2 0 := lt_of_lt_of_le h2 (csInf_le (hbd _ _) ⟨0, hj.1, rfl⟩)
    have h4 := h 0 zero_le
    have h5 : P1553.height r.2 n j e.2 i = 0 := by
      generalize e.2 = a at hσ h3 ⊢
      cases a <;> cases σ
      · exact absurd rfl hσ
      · exact (apart F N h4 h3).2
      · exact (apart F N h3 h4).1
      · exact absurd rfl hσ
    have h6 := P1904.side_nonneg (F.corner j) e.2 e.1
    exact absurd (lt_of_le_of_lt h6 h1) (not_lt.2 h5.le)

theorem arrives (j : ℕ) : Tendsto (track r.2 n j) (𝓝[<] (life r.2 n j).toNNReal) (𝓝 (aim r.2 n j)) := by
  have hN := F.run j
  set B := br (marks r n) (P1862.height r n) (filling r n) j with hB
  have hl : (B.exploration.lifetime.toNNReal : ℝ≥0∞) = B.exploration.lifetime := ENNReal.coe_toNNReal hN.dies.ne
  have h1 := (K13.quantum r.2.1 n).continuous_embed.continuousAt.comp_continuousWithinAt (hN.trunk.1 _ (right_mem_Icc.2 zero_le))
  have h2 : completedTrunk B B.exploration.lifetime.toNNReal = K13.target r.2.1 n j := completedTrunk_after _ _ hl.ge
  have h3 : Tendsto ((K13.quantum r.2.1 n).embed ∘ completedTrunk B) (𝓝[<] B.exploration.lifetime.toNNReal) (𝓝 ((K13.quantum r.2.1 n).embed (K13.target r.2.1 n j))) := by
    rw [← h2]
    exact h1.mono_left (nhdsWithin_mono _ fun u hu => ⟨zero_le, le_of_lt hu⟩)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h4 : (u : ℝ≥0∞) < B.exploration.lifetime := by rw [← hl]; exact_mod_cast hu
  exact congrArg (K13.quantum r.2.1 n).embed (completedTrunk_before B u h4)

theorem avoids (hC : InjOn (K13.quantum r.2.1 n).embed (closure IGBlueprint.D)) {j i : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) :
    track r.2 n j u ≠ aim r.2 n i := by
  have hN := F.run j
  have hcl : closure IGBlueprint.D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
  intro h
  have h1 := hC (hcl ▸ in_ball F hu) (hcl ▸ mem_closedBall_zero_iff.2 (N.ends.2.2 i).1.le) h
  set B := br (marks r n) (P1862.height r n) (filling r n) j with hB
  change B.exploration.geometry.trunk u = K13.target r.2.1 n i at h1
  rw [← completedTrunk_before B u hu] at h1
  by_cases hij : i = j
  · subst hij
    have hl : (B.exploration.lifetime.toNNReal : ℝ≥0∞) = B.exploration.lifetime := ENNReal.coe_toNNReal hN.dies.ne
    have h2 : completedTrunk B B.exploration.lifetime.toNNReal = K13.target r.2.1 n i := completedTrunk_after _ _ hl.ge
    have hlt : u < B.exploration.lifetime.toNNReal := by rw [← ENNReal.coe_lt_coe, hl]; exact hu
    exact hlt.ne (hN.trunk.2 ⟨zero_le, hlt.le⟩ (right_mem_Icc.2 zero_le) (h1.trans h2.symm))
  · exact F.avoid i j hij u hu h1

omit N in
theorem zero (j : ℕ) (σ : S07.Side) : Tendsto (side r.2 n j σ) (𝓝[<] (life r.2 n j).toNNReal) (𝓝 0) := by
  have h1 : F04.ApproachesCorner (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) := (F.corner j).2.2.1
  have h0 := fun a t => P1904.side_nonneg (F.corner j) a t
  refine squeeze_zero (fun t => h0 σ t) (fun t => ?_) h1
  have h2 := h0 .left t
  have h3 := h0 .right t
  cases σ
  · exact le_add_of_nonneg_right h3
  · exact le_add_of_nonneg_left h2

end caller

/-! ### The visits -/

/-- How a visit begins: with a whole disk, or with a piece which carries its goal. -/
def Begins (r : P1832.Tour) (W : K13.Visit) : Prop :=
  (W.start = 0 ∧ W.part = ball 0 1) ∨ ∃ j e k, Piece (marks r W.caller) (P1862.height r W.caller) (filling r W.caller) j e k ∧
    ¬ 0 < sideJump (branchPath (br (marks r W.caller) (P1862.height r W.caller) (filling r W.caller) j)) e.2 e.1 ∧
    Stay (marks r W.caller) (P1862.height r W.caller) (filling r W.caller) j e W.goal ∧ W.start = e.1 ∧ W.part = S10.childDomain k

theorem begins {r : P1832.Tour} {V : Visits} (h : K13.IsTour r.2 V) (a : S12.Address) : Begins r (V a) := by
  rcases P1553.root_or_kid a with (rfl | rfl) | ⟨b, i, rfl⟩
  · exact .inl ⟨h.blue.start, h.blue.part⟩
  · exact .inl ⟨h.red.start, h.red.part⟩
  obtain ⟨e, he, c, hc, hW⟩ := h.children b i
  change Begins r (V (K13.kid b i))
  have hp : Piece (marks r (V b).caller) (P1862.height r (V b).caller) (filling r (V b).caller) (V b).goal e c := ⟨he.1.1, hc⟩
  generalize V (K13.kid b i) = W at hW ⊢
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n, -, hE⟩ := hW; exact .inl ⟨hE.start, hE.part⟩
  · have hS := (stays_iff (r := r) (V := V b) (e := e) (i := sInf {i | (V b).Stays r.2.1 e i})).1 (Nat.sInf_mem h2)
    generalize sInf {i | (V b).Stays r.2.1 e i} = g at hW hS
    subst hW
    exact .inr ⟨(V b).goal, e, c, hp, h1, hS, rfl, rfl⟩
  · obtain ⟨n, -, hE⟩ := hW; exact .inl ⟨hE.start, hE.part⟩

/-- **`P1553.Finish`**, from the branches of the callers. -/
theorem finish_of {w : Full} {V : Visits} (hT : P1552.Tour w V) (hC : ∀ n, Met w.2.1 n → InjOn (K13.quantum w.2.1 n).embed (closure IGBlueprint.D))
    (hF : ∀ n, Met w.2.1 n → Fan (marks (w.1.1, w.2) n) (P1862.height (w.1.1, w.2) n) (filling (w.1.1, w.2) n))
    (hN : ∀ n, Met w.2.1 n → P1860.NiceFan w.2.1 n) : P1553.Finish w V := by
  set r : P1832.Tour := (w.1.1, w.2) with hr
  have hm : ∀ a, Met w.2.1 (V a).caller := P1855.visit_met (r := r) hT.1
  have hv : ∀ n, Visited V n → Met w.2.1 n := by rintro _ ⟨a, rfl⟩; exact hm a
  refine ⟨fun a => ?_, fun a => ?_, fun n hn j => ((hF n (hv n hn)).run j).dies, fun n hn j => arrives (r := r) (hF n (hv n hn)) (hN n (hv n hn)) j,
    fun n hn j i u hu => avoids (r := r) (hF n (hv n hn)) (hN n (hv n hn)) (hC n (hv n hn)) hu, fun n hn j σ u hu => ?_,
    fun n hn j σ => zero (r := r) (hF n (hv n hn)) j σ, fun n hn j σ u h0 hu hj => touches (r := r) (hF n (hv n hn)) (e := (u, σ)) ⟨h0, hu, hj⟩,
    fun n hn j u hu => joined (r := r) (hF n (hv n hn)) hu, fun n hn j u x hux hx => around (r := r) (hF n (hv n hn)) hux hx,
    fun n hn j σ i u hu h => below (r := r) (hF n (hv n hn)) (hN n (hv n hn)) hu h, fun n hn j i h1 h2 => apart (r := r) (hF n (hv n hn)) (hN n (hv n hn)) h1 h2⟩
  · -- the pieces fill the cell
    have F := hF _ (hm a)
    have hcore : P598.core .marks w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := (hT.2 a).2.1
    rw [hcore]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨z, hz, rfl⟩
    refine mem_closure_iff.2 fun O hO hzO => ?_
    have hO' : IsOpen ((K13.quantum w.2.1 (V a).caller).embed ⁻¹' O) := hO.preimage (K13.quantum w.2.1 (V a).caller).continuous_embed
    have key : ∀ e k v, Piece (marks r (V a).caller) (P1862.height r (V a).caller) (filling r (V a).caller) (V a).goal e k →
        v ∈ (K13.quantum w.2.1 (V a).caller).embed ⁻¹' O → v ∈ S10.childDomain k → (V a).start < e.1 →
        (O ∩ ⋃ i ∈ {i : ℝ≥0 × S07.Side | (V a).start < i.1 ∧ (i.1 : ℝ≥0∞) < life w.2 (V a).caller (V a).goal ∧
          jump w.2 (V a).caller (V a).goal i.2 i.1 ≠ 0}, piece w.2 (V a).caller (V a).goal i.2 i.1).Nonempty := fun e k v hk h1 h2 h3 =>
      ⟨_, h1, mem_iUnion₂.2 ⟨e, ⟨h3, hk.1.2.1, hk.1.2.2⟩, by rw [piece_eq (r := r) hk]; exact mem_image_of_mem _ h2⟩⟩
    rcases begins (r := r) hT.1 a with ⟨h1, h2⟩ | ⟨j, e, k, hk, hn, hS, h1, h2⟩
    · obtain ⟨e, k, hk, v, v1, v2⟩ := F.fills (V a).goal _ hO' ⟨z, hzO, h2 ▸ hz⟩
      exact key e k v hk v1 v2 (h1 ▸ hk.1.1)
    · obtain ⟨-, i2, i3⟩ := F.inside j e k hk
      rw [h2] at hz
      obtain ⟨e', k', hk', v, ⟨v1, v2⟩, v3⟩ := F.fills (V a).goal _ (hO'.inter i3) ⟨z, ⟨hzO, hz⟩, i2 hz⟩
      refine key e' k' v hk' v1 v3 (h1 ▸ ?_)
      by_contra hle
      exact disjoint_left.1 ((F.early _ j e k hk hn hS).2 e' k' hk' (not_lt.1 hle)) v3 v2
  · have F := hF _ (hm a)
    rcases begins (r := r) hT.1 a with ⟨h1, -⟩ | ⟨j, e, k, hk, hn, hS, h1, -⟩
    · rw [h1]; exact (F.run (V a).goal).born
    · rw [h1]; exact (F.early _ j e k hk hn hS).1
  · have := ((hF n (hv n hn)).corner j).2.2.2.1 u hu
    cases σ
    exacts [this.1, this.2]

end CriticalFK.P2005
