import CriticalFK.P1905
import CriticalFK.P2037Stay
import CriticalFK.P2005Tour

/-! P1991: **which targets lie on a piece**, for one fresh disk (`Rim`, `rim_ae`, `Rim.stays`, `Rim.gone`, `Rim.arc`): a target stays on a negative piece exactly if it lies in its closure; at the
separation of i and j (`P2037.Split`) the target i leaves the rim of the branch j; around a target which stays a whole arc of the circle belongs to the piece. From P1905 (`on_rim`, `rim_height`) and
P2037 (`Split`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S07 P1862
open S10 (MarkSample heightGap childDomain)
open S05 (rawCut rationalPoint parentTrace targetComponent bornRegion birthTime PinchDisk)
open K13 (arc)
open P1905 (hgt lab low)
open P2037 (Split gm)

/-- The goal of a branch is away from the disks which it cuts off. -/
theorem goal_off {d : S05.MarkedD} {g : S05.Geometry} (hd : P112.Marks d) (hg : P103.Tame g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    d.2 ∉ closure (bornRegion d g (rationalPoint n)) := by
  intro k
  obtain ⟨-, h1, -, h2, -⟩ := P149.rawCut_component_data hx
  have hdis := P149.bornRegion_off_target h1 h2
  set s := (birthTime d g (rationalPoint n)).toNNReal
  have hK : IsCompact (parentTrace d g '' Icc 0 s) := isCompact_Icc.image (P103.parentTrace_continuous d hg)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl d.2 (by rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg t ht)
  obtain ⟨e, he, her⟩ := P212.target_close hd hg s hr
  have hT := (P112.target_spec hd hg s).1
  have hO : ball d.2 r ∩ IGBlueprint.D ⊆ targetComponent d g s :=
    P112.comp_max hT (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected) (fun z hz => ⟨hz.2, fun h => hb hz.1 h⟩) ⟨her, (P112.comp_sub hT he).1⟩ he
  obtain ⟨b, hb1, hb2⟩ := Metric.mem_closure_iff.1 k r hr
  exact disjoint_left.1 hdis hb1 (hO ⟨by rwa [mem_ball, dist_comm], (P112.comp_sub (P149.bornRegion_component h1) hb1).1⟩)

/-- What is used of the branches of one fresh disk. -/
structure Rim (m : MarkSample) (c : ℝ) (J : Fld dWin) : Prop where
  split : ∃ τ, Split m c J τ
  full : ∀ j, ∃ H g, br m c J j = cutReadout 2 (P1904.mark j m,g) ∧ P472.Full4 H (P1904.mark j m) g ∧ Polarity (branchPath (br m c J j))
  off : ∀ i j, j ≠ i → ∀ s : ℝ≥0, (s : ℝ≥0∞) < (branchPath (br m c J j)).1 → completedTrunk (br m c J j) s ≠ m.2.2 i
  own : ∀ j e k, Piece m c J j e k → m.2.2 j ∉ closure (childDomain k)
  zero : ∀ j, (branchPath (br m c J j)).2.val 0 = P1860.sides (P1904.mark j m)
  len : ∃ s, 0 < s ∧ S04.CircleLength (m.1.2.2 : Measure ℂ) s
  circle : ∀ j, ‖m.2.2 j‖ = 1
  src : ‖m.2.1‖ = 1 ∧ ∀ j, m.2.2 j ≠ m.2.1
  inj : Function.Injective m.2.2
  dense : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closure (range m.2.2)

theorem rim_ae (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) (hf : S44.Q13_fork) (h6 : S07.P5_7a) (q6 : S44.CriticalReadout_measurable)
    (q7 : S44.Q17_law) : OnFresh Rim := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have hfull := P1905.cuts_ae hL h6 (R := fun p => ∃ H g, P114.Same p.2 g ∧ P472.Full4 H p.1 g ∧ Polarity (branchPath (cutReadout 2 (p.1,g)))) (fun ρ hρ => by
    filter_upwards [P472.ae_full4 (P474.critMap_exists_of h5) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) hd hc q6 q7 hρ, hc ρ hρ]
      with p ⟨H, g, hs, E⟩ hc
    have e : cutReadout 2 p = cutReadout 2 (p.1,g) := P472.same_run hs
    have hP := hc.2.1
    rw [e] at hP
    exact ⟨H, g, hs, E, hP⟩) P hP c
  have := hP.1
  have := P475.level_prob (c * heightGap)
  filter_upwards [P2037.fan_ae h5 hx hd hc hf P hP c, hfull, Measure.quasiMeasurePreserving_fst.ae (ordinary hL hP).2] with w F G o
  refine ⟨F.exists_split, fun j => ?_, fun i j hij s hs => ?_, fun j e k hk => ?_, fun j => (F.solid j).fine.zero, F.len, F.circle, ⟨(F.marks 0).1, fun j => (F.marks j).2.2.symm⟩, F.inj, fun z hz => ?_⟩
  · obtain ⟨H, g, hs, E, hP⟩ := G j
    have e : br w.1 c w.2 j = cutReadout 2 (P1904.mark j w.1,g) := P472.same_run (d := P1904.mark j w.1) hs
    exact ⟨H, g, e, E, by rw [e]; exact hP⟩
  · rw [completedTrunk_before _ _ hs]
    exact F.trunk_ne hij s hs
  · obtain ⟨n, x, hx, -, -, -, h⟩ := F.of_piece j hk.2
    show _ ∉ closure (k.chart '' ball 0 1)
    rw [h]
    exact goal_off (F.marks j) (F.fair j).1 hx
  · have h1 : (z : Sph) ∈ closure (range fun n => pt (w.1.2.2 n)) := by
      rw [o.2.2.2, P212.frontier_onSphere]; exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    have h2 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image (range w.1.2.2)
    rw [h2, mem_preimage, ← range_comp]; exact h1

namespace Rim
variable {m : MarkSample} {c : ℝ} {J : Fld dWin} (R : Rim m c J)
include R

/-- A target which is met on one side is not met on the other. -/
theorem other {i j : ℕ} (hij : j ≠ i) {σ σ' : S07.Side} (hne : σ' ≠ σ) (h : between m j σ i < sidePath (branchPath (br m c J j)) σ 0) :
    sidePath (branchPath (br m c J j)) σ' 0 < between m j σ' i := by
  obtain ⟨s, hs, H⟩ := R.len
  have a1 := P1860.arcs_of hs H (R.circle i) (R.circle j) (fun e => hij (R.inj e).symm) rfl
  have a2 := P1860.arcs_of hs H R.src.1 (R.circle j) (R.src.2 j).symm rfl
  have h0 := R.zero j
  have l : sidePath (branchPath (br m c J j)) .left 0 = arc (m.1.2.2 : Measure ℂ) m.2.1 (m.2.2 j) := congrArg Prod.fst h0
  have r : sidePath (branchPath (br m c J j)) .right 0 = arc (m.1.2.2 : Measure ℂ) (m.2.2 j) m.2.1 := congrArg Prod.snd h0
  cases σ <;> cases σ'
  · exact absurd rfl hne
  · rw [l] at h; rw [r]
    replace h : arc (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j) < _ := h
    show _ < arc (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i)
    rw [a1.1, a2.1] at h; rw [a1.2, a2.2]; linarith
  · rw [r] at h; rw [l]
    replace h : arc (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i) < _ := h
    show _ < arc (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j)
    rw [a1.2, a2.2] at h; rw [a1.1, a2.1]; linarith
  · exact absurd rfl hne

theorem corner (j : ℕ) : CornerRegular (branchPath (br m c J j)) := by obtain ⟨τ, S⟩ := R.split; exact S.corner j

/-- The points of the circle which are jumped over lie on the piece. -/
theorem reach {j : ℕ} {t : ℝ≥0} {σ : S07.Side} {k : PinchDisk S05.D} (hk : Piece m c J j (t,σ) k) (hn : sideJump (branchPath (br m c J j)) σ t < 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hne : z ≠ m.2.2 j) (h1 : sidePath (branchPath (br m c J j)) σ t < hgt (m.1.2.2 : Measure ℂ) (m.2.2 j) σ z)
    (h2 : hgt (m.1.2.2 : Measure ℂ) (m.2.2 j) σ z < low (branchPath (br m c J j)) σ t) : z ∈ closure (childDomain k) := by
  obtain ⟨H, g, e, E, hP⟩ := R.full j
  obtain ⟨hj, hc⟩ := hk
  rw [e] at hj hc hn h1 h2 hP
  exact (P1905.on_rim E hP hj hn.asymm hc hz hne h1 h2).1

/-- **A target stays on a piece exactly if it lies on its rim.** -/
theorem stays {j : ℕ} {t : ℝ≥0} {σ : S07.Side} {k : PinchDisk S05.D} (hk : Piece m c J j (t,σ) k) (hn : sideJump (branchPath (br m c J j)) σ t < 0) (i : ℕ) :
    Stay m c J j (t,σ) i ↔ m.2.2 i ∈ closure (childDomain k) := by
  obtain ⟨τ, S⟩ := R.split
  have be : ∀ a, between m j a i = hgt (m.1.2.2 : Measure ℂ) (m.2.2 j) a (m.2.2 i) := fun a => by cases a <;> rfl
  constructor
  · intro h
    have hij := (S.of_stay j i _ hk.1 h).1
    refine R.reach hk hn (R.circle i) (fun e => hij (R.inj e).symm) ?_ ?_
    · rw [← be]; exact h.1
    · rw [← be]; exact h.2
  · intro h
    have hij : j ≠ i := by rintro rfl; exact R.own j _ k hk h
    obtain ⟨σ₀, j1, j2, j3⟩ := S.stay j i hij
    have key : sidePath (branchPath (br m c J j)) σ t ≤ between m j σ i ∧ ∀ s < t, between m j σ i ≤ sidePath (branchPath (br m c J j)) σ s := by
      have hoff := R.off i j hij
      obtain ⟨H, g, e, E, hP⟩ := R.full j
      obtain ⟨hj, hc⟩ := hk
      rw [be]
      rw [e] at hj hc hn hP hoff ⊢
      exact P1905.rim_height E hP hj hn.asymm hc (R.circle i) (fun e => hij (R.inj e).symm) h hoff
    have hb : ∀ a T, BddBelow (sidePath (branchPath (br m c J j)) a '' Iio T) := fun a T => ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (S.corner j) a r⟩
    have lo : ∀ s < τ j i, between m j σ₀ i < sidePath (branchPath (br m c J j)) σ₀ s := fun s hs => j3.2.trans_le (csInf_le (hb _ _) ⟨s, hs, rfl⟩)
    have hσ : σ = σ₀ := by
      by_contra hne
      have := R.other hij hne (lo 0 (S.pos j i hij))
      exact absurd (key.2 0 hk.1.1) (not_le.2 this)
    subst hσ
    have ht : t = τ j i := by
      rcases lt_trichotomy t (τ j i) with k | k | k
      · exact absurd key.1 (not_le.2 (lo t k))
      · exact k
      · exact absurd (key.2 _ k) (not_le.2 j3.1)
    rw [ht]; exact j3

/-- **A target leaves the rim by a jump over it.** -/
theorem gone (i j : ℕ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < (branchPath (br m c J j)).1) :
    (∀ a, sInf (sidePath (branchPath (br m c J j)) a '' Iic u) ≤ between m j a i) ↔
      ∃ t ≤ u, ∃ σ, IsJump (branchPath (br m c J j)) (t,σ) ∧ sideJump (branchPath (br m c J j)) σ t < 0 ∧ Stay m c J j (t,σ) i := by
  obtain ⟨τ, S⟩ := R.split
  have hb : ∀ a, BddBelow (sidePath (branchPath (br m c J j)) a '' Iic u) := fun a => ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (S.corner j) a r⟩
  constructor
  · intro h
    have hij : j ≠ i := by
      rintro rfl
      obtain ⟨s, hs, H⟩ := R.len
      have h1 := h .left
      rw [P1904.between_self hs H (R.circle j)] at h1
      have h2 := P2005.side_floor (S.corner j) .left hu
      exact absurd h1 (not_le.2 h2)
    obtain ⟨σ, j1, j2, j3⟩ := S.stay j i hij
    refine ⟨τ j i, ?_, σ, j1, j2, j3⟩
    by_contra k
    have h1 : sInf (sidePath (branchPath (br m c J j)) σ '' Iio (τ j i)) ≤ sInf (sidePath (branchPath (br m c J j)) σ '' Iic u) :=
      csInf_le_csInf ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (S.corner j) σ r⟩ ⟨_, u, self_mem_Iic, rfl⟩ (image_mono fun r hr => lt_of_le_of_lt hr (not_le.1 k))
    exact absurd (h σ) (not_le.2 (j3.2.trans_le h1))
  · rintro ⟨t, ht, σ, j1, j2, j3⟩ a
    have hij := (S.of_stay j i _ j1 j3).1
    by_cases ha : a = σ
    · subst ha; exact (csInf_le (hb a) ⟨t, ht, rfl⟩).trans j3.1.le
    · have h0 : between m j σ i < sidePath (branchPath (br m c J j)) σ 0 :=
        j3.2.trans_le (csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (S.corner j) σ r⟩ ⟨0, j1.1, rfl⟩)
      exact (csInf_le (hb a) ⟨0, mem_Iic.2 zero_le, rfl⟩).trans (R.other hij ha h0).le

/-- **Around a target which stays, an arc of the circle belongs to the piece.** -/
theorem arc_in {i j : ℕ} {t : ℝ≥0} {σ : S07.Side} {k : PinchDisk S05.D} (hk : Piece m c J j (t,σ) k) (hn : sideJump (branchPath (br m c J j)) σ t < 0) (hS : Stay m c J j (t,σ) i) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, ‖z‖ = 1) ∧ m.2.2 i ∉ K ∧ ∀ z, ‖z‖ = 1 → z ∉ K → z ∈ closure (childDomain k) := by
  obtain ⟨τ, S⟩ := R.split
  obtain ⟨M, hM, H⟩ := R.len
  have hij := (S.of_stay j i _ hk.1 hS).1
  set ν : Measure ℂ := (m.1.2.2 : Measure ℂ)
  set y := m.2.2 j with hy
  have hy1 := R.circle j
  set p := sidePath (branchPath (br m c J j)) σ t with hp
  set l := low (branchPath (br m c J j)) σ t with hl
  have be : between m j σ i = hgt ν y σ (m.2.2 i) := by cases σ <;> rfl
  have h1 : p < hgt ν y σ (m.2.2 i) := by rw [← be]; exact hS.1
  have h2 : hgt ν y σ (m.2.2 i) < l := by rw [← be]; exact hS.2
  have p0 : 0 ≤ p := P1904.side_nonneg (S.corner j) σ t
  refine ⟨lab ν M y σ '' (Icc 0 p ∪ Icc l M), ((isCompact_Icc.union isCompact_Icc).image (P1905.lab_cont hM H hy1 σ)), ?_, ?_, fun z hz hzK => ?_⟩
  · rintro _ ⟨q, -, rfl⟩; exact P1905.lab_unit hy1 σ q
  · rintro ⟨q, hq, e⟩
    have hne : m.2.2 i ≠ y := fun e => hij (R.inj e).symm
    obtain ⟨g1, -⟩ := P1905.lab_hgt hM H hy1 σ (R.circle i) hne
    by_cases hq0 : q ∈ Ioo 0 M
    · have := P1905.hgt_lab hM H hy1 σ hq0
      rw [e] at this
      rcases hq with h | h
      · linarith [h.2]
      · linarith [h.1]
    · have h3 : q = 0 ∨ q = M := by
        have a0 : 0 ≤ q := hq.elim (fun h => h.1) fun h => by linarith [h.1]
        have a1 : q ≤ M := hq.elim (fun h => by linarith [h.2, g1.2]) fun h => h.2
        by_contra hcon
        push Not at hcon
        exact hq0 ⟨lt_of_le_of_ne a0 (Ne.symm hcon.1), lt_of_le_of_ne a1 hcon.2⟩
      refine hne (e.symm.trans ?_)
      unfold lab
      refine P472.label_int ν y ?_
      rcases h3 with rfl | rfl
      · split_ifs <;> simp
      · split_ifs
        · rw [div_self hM.ne']; simp
        · rw [neg_div, div_self hM.ne']; simp
  · have hne : z ≠ y := fun e => hzK ⟨0, .inl ⟨le_rfl, p0⟩, by
      rw [e]; unfold lab; exact P472.label_int ν y (by split_ifs <;> simp)⟩
    obtain ⟨g1, g2⟩ := P1905.lab_hgt hM H hy1 σ hz hne
    refine R.reach hk hn hz hne ?_ ?_
    · by_contra h; exact hzK ⟨_, .inl ⟨g1.1.le, not_lt.1 h⟩, g2⟩
    · by_contra h; exact hzK ⟨_, .inr ⟨not_lt.1 h, g1.2.le⟩, g2⟩
end Rim

end CriticalFK.P1991
#print axioms CriticalFK.P1991.rim_ae
#print axioms CriticalFK.P1991.Rim.arc_in
