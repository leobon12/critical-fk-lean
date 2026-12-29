import CriticalFK.P1702Pin
import CriticalFK.P1702Sides

/-! P1729: the darts of the cut map which the callers and the central panel use, and the finite central ring uniformly near the labels
of the rooted blue disk. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1729
open ST1 S03 S48 I01 P1378 P1637 P1702 P1176

/-- The two flags of one ring position lie in one triangle. -/
theorem pair_triangle {n : ℕ+} {M : Decorated n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} (e : TutteSide M ≃ RingDart D E)
    (hn : ∀ a, e (tutteNext M a) = ringNext w D E (e a))
    {j : Fin (k + l)} {u v : ST1.Flag n} (hu : e (.inl u) = .inr (j, w.val j)) (hv : e (.inl v) = .inr (j, !w.val j)) :
    triangleOf M v = triangleOf M u := by
  have h := hn (.inl u)
  have h1 : ringNext w D E (.inr (j, w.val j)) = .inr (j, !w.val j) := by
    have h2 : ringNext w D E (.inr (j, w.val j)) =
      if w.val j = w.val j then .inr (j, !w.val j) else (ringBase w D E j).getD (.inr (j, w.val j)) := rfl
    rw [h2, ite_eq_left rfl]
  rw [hu, h1, ← hv] at h
  have h := e.injective h
  by_cases h2 : P70.firstFlag M u
  · rw [P70.tutteNext_first M _ h2] at h
    rw [← Sum.inl.inj h]; exact P70.triangleOf_seam M u
  · rw [P70.tutteNext_second M _ h2] at h
    cases h

theorem cnt_le {k l : ℕ} (w : RingWord k l) (m : ℕ) : cnt w.val m ≤ k := by
  conv_rhs => rw [← w.property]
  exact Finset.card_le_card fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩

/-- **The cut with the darts of the callers**: positions of the central panel, cells of the two roots. -/
theorem cut_data {z : PalmSample} (h : FiniteGood z) : ∃ (c : P191.CutCode)
    (e : TutteSide (representative (P1656.markedOf z).1.2.1) ≃ RingDart c.2.2.1 c.2.2.2),
    CutDarts (P1656.markedOf z) z.2.2 c e ∧ c.1 = (palmBlue z, palmRed z) ∧
    (∀ v i b, e (.inl v) = .inr (i, b) → ∀ p, ∃ m < palmBlue z, |(m : ℝ) - wordRank c.2.1 i true| ≤ 1 ∧
      flagInclusion (representative z.2.1.1.1).1.val v p ∈ (centralPanel z).slice m (m + 1)) ∧
    ∀ side, ∃ d, finiteCaller z (sideAddress side []) = some d ∧ ∀ u a, e (.inl u) = sideDart c side a →
      ∀ p, flagInclusion (representative z.2.1.1.1).1.val u p ∈ d.disk.cell := by
  obtain ⟨pair, hp⟩ := h.cut
  have hp0 := hp
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with hex
  cases Option.some.inj hp
  obtain ⟨g1, g2, g3, g4⟩ := hex.choose_spec
  have hb := h.blue
  refine ⟨⟨(palmBlue z, palmRed z), q⟩, hex.choose, ⟨h.bit, Nat.add_pos_left hb _, rfl, rfl, g1, g2, g3, g4⟩, rfl, fun v i b hv p => ?_, fun side => ?_⟩
  · refine ⟨cnt q.1.val (i.val + 1) - 1, ?_, ?_, ?_⟩
    · have h1 : cnt q.1.val (i.val + 1) ≤ palmBlue z := cnt_le q.1 (i.val + 1)
      omega
    · change |((cnt q.1.val (i.val + 1) - 1 : ℕ) : ℝ) - (cnt q.1.val i.val : ℕ)| ≤ 1
      have h1 := cnt_succ q.1.val i
      rw [h1]
      split_ifs
      · simp
      · rcases Nat.eq_zero_or_pos (cnt q.1.val i.val) with h2 | h2
        · rw [h2]; simp
        · rw [Nat.add_zero, Nat.cast_sub h2]; simp
    obtain ⟨u, hu⟩ := (g3 (hex.choose.symm (.inr (i, q.1.val i)))).2 (by rw [Equiv.apply_symm_apply]; trivial)
    have hu' : hex.choose (.inl u) = .inr (i, q.1.val i) := by rw [← hu, Equiv.apply_symm_apply]
    have ht : triangleOf (representative z.2.1.1.1) v = triangleOf (representative z.2.1.1.1) u := by
      by_cases hbq : b = q.1.val i
      · subst hbq
        exact congrArg _ (Sum.inl.inj (hex.choose.injective (hv.trans hu'.symm)))
      · have : b = !q.1.val i := by revert hbq; cases b <;> cases q.1.val i <;> simp
        rw [this] at hv
        exact pair_triangle hex.choose g2 hu' hv
    refine mem_iUnion₂.2 ⟨v, ?_, p, rfl⟩
    have key : ∃ i' : Fin (centralPanel z).length, (centralPanel z).baseIndex i' = cnt q.1.val (i.val + 1) - 1 ∧ (centralPanel z).flag i' = some u := by
      have e : centralPanel z = ⟨palmBlue z + palmRed z, palmBlue z, (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
          (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
          (fun i => (S03.ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
        unfold centralPanel
        dsimp only
        rw [show selectedCut (markedLoop z) (palmBlue z) (palmRed z) = some q from hq]
        exact dite_eq_left hex
      rw [e]
      refine ⟨i, ?_, ?_⟩
      · change ((List.ofFn q.1.val).take (i.val+1)).count true - 1 = _
        rw [cnt_take q.1.val (i.val + 1) i.isLt]
      · change crossedFlag (hex.choose.symm (.inr (i, q.1.val i))) = _
        rw [← hu', Equiv.symm_apply_apply]; rfl
    obtain ⟨i', i1, i2⟩ := key
    exact ⟨i', by rw [i1], by rw [i1]; exact Nat.lt_succ_self _, u, i2, ht⟩
  · have hc : ∃ d, finiteCaller z (sideAddress side []) = some d ∧ ∀ u a, hex.choose (.inl u) =
        sideDart ⟨(palmBlue z, palmRed z), q⟩ side a → Sum.inl u ∈ range d.disk.dart := by
      cases side
      · refine ⟨_, by unfold finiteCaller; rw [hp0]; rfl, fun u a hu => ⟨a, ?_⟩⟩
        exact (Equiv.symm_apply_eq _).2 hu.symm
      · refine ⟨_, by unfold finiteCaller; rw [hp0]; rfl, fun u a hu => ⟨a, ?_⟩⟩
        exact (Equiv.symm_apply_eq _).2 hu.symm
    obtain ⟨d, h1, h2⟩ := hc
    exact ⟨d, h1, fun u a hu p => flag_cell h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, h1, h2 u a hu⟩) p⟩

section ready
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- The central loop of the sphere, by the fraction of its length. -/
def rim (Φ : FanSpace T Z) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y) (t : ℝ) : ST1.Sphere :=
  S08.closureExtension (e y false) ((Φ.rooted ((q y).2.2 false) []).label t)

theorem Ready.rooted (h : Ready Φ x q e y) : RegularDisk (Φ.rooted ((q y).2.2 false) []) :=
  rooted_regular h.start (h.regular false [])

theorem Ready.rim_modulus (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) : ∃ β > 0, ∀ s t, |s - t| < β →
    dist (rim Φ q e y s) (rim Φ q e y t) < ε := by
  obtain ⟨g, -, hg⟩ := h.upright
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  obtain ⟨β, hβ, h2⟩ := P495.reroot_label_modulus (h.regular false []) hδ
  have h3 : ∀ t, rim Φ q e y t = g (OnePoint.some ((P495.rerootDisk (T.disk (Φ.node ((q y).2.2 false) [])) (-Φ.marks ((q y).2.2 false) [] 0)).label t)) :=
    fun t => by
      have hm : (Φ.rooted ((q y).2.2 false) []).label t ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (P660.label_norm (Ready.rooted h) t).le
      unfold rim
      rw [ext_apply _ hm, hg, ← P660.rooted_eq h.start]
  exact ⟨β, hβ, fun s t hst => by rw [h3, h3]; exact h1 (h2 _ _ _ hst)⟩

theorem Ready.blue (h : Ready Φ x q e y) :
    Tendsto (fun j => (palmBlue (x.primary.finite j y) : ℝ) / x.primary.scale j) atTop (𝓝 (q y).2.1) :=
  P1178.blue_tendsto h.seen.2.2.2.2.1

theorem Ready.blue_large (h : Ready Φ x q e y) : Tendsto (fun j => (palmBlue (x.primary.finite j y) : ℝ)) atTop atTop := by
  refine ((Ready.blue h).pos_mul_atTop h.seen.2.2.1 h.seen.2.1).congr fun j => ?_
  exact div_mul_cancel₀ _ (h.seen.1 j).ne'

/-- **The finite central ring is uniformly near the labels.** -/
theorem Ready.ring_near (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ b < palmBlue (x.primary.finite j y),
    ∀ p ∈ (centralPanel (x.primary.finite j y)).slice b (b + 1),
      dist (x.primary.placement y j p) (rim Φ q e y ((b : ℝ) / palmBlue (x.primary.finite j y))) < ε := by
  have hr := h.seen.2.2.1
  obtain ⟨s, hs, hmesh⟩ := ((P1179.one_mesh_iff.1 h.mesh).2.2.1 (ε / 4) (by positivity)).1
  obtain ⟨β, hβ, hmod⟩ := Ready.rim_modulus h (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < min (β / 2) (s / (10 * (q y).2.1)) by positivity)
  set M : ℝ := (N : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  have hpin : ∀ m : ℕ, ∃ θ, m < N + 1 → θ ∈ Ioo ((m : ℝ) / M) ((m + 1) / M) ∧
      Pinned (fun j => x.primary.finite j y) (fun j => x.primary.placement y j) (ε / 4) θ (rim Φ q e y θ) := fun m => by
    by_cases hm : m < N + 1
    · have h1 : ((m : ℝ) + 1) / M ≤ 1 := by rw [div_le_one hM0, hM]; exact_mod_cast hm
      obtain ⟨θ, h2, h3⟩ := h.pinned (u := (m : ℝ) / M) (v := ((m : ℝ) + 1) / M) (by positivity)
        (by gcongr; linarith) h1 (show 0 < ε / 4 by positivity)
      exact ⟨θ, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose θ hθ using hpin
  have hall : ∀ᶠ j in atTop, ∀ m ∈ Finset.range (N + 1), ∃ b : ℕ, |(b : ℝ) / palmBlue (x.primary.finite j y) - θ m| < 1 / M ∧
      ∀ lo hi, lo ≤ b → b < hi → ∃ p ∈ (centralPanel (x.primary.finite j y)).slice lo hi,
        dist (x.primary.placement y j p) (rim Φ q e y (θ m)) < ε / 4 :=
    (Filter.eventually_all_finset _).2 fun m hm => (hθ m (Finset.mem_range.1 hm)).2 _ (by positivity)
  filter_upwards [hmesh, hall, (Ready.blue h).eventually (gt_mem_nhds (show (q y).2.1 < 2 * (q y).2.1 by linarith)),
    (Ready.blue_large h).eventually_gt_atTop M] with j m1 m2 m3 m4 b hb p hp
  set K : ℝ := (palmBlue (x.primary.finite j y) : ℝ) with hKd
  have hK : 0 < K := hM0.trans m4
  have hP : 0 < x.primary.scale j := h.seen.1 j
  rw [div_lt_iff₀ hP] at m3
  have hbK : (b : ℝ) < K := by rw [hKd]; exact_mod_cast hb
  -- the interval of the place
  let m := ⌊M * ((b : ℝ) / K)⌋₊
  have n1 : (m : ℝ) ≤ M * (b / K) := Nat.floor_le (by positivity)
  have n2 : M * (b / K) < m + 1 := Nat.lt_floor_add_one _
  have n3 : m < N + 1 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [← hM]
    exact mul_lt_of_lt_one_right hM0 ((div_lt_one hK).2 hbK)
  obtain ⟨t1, -⟩ := hθ m n3
  have n4 : (m : ℝ) / M ≤ b / K := by rw [div_le_iff₀ hM0]; linarith
  have n5 : (b : ℝ) / K < (m + 1) / M := by rw [lt_div_iff₀ hM0]; linarith
  have n6 : ((m : ℝ) + 1) / M = m / M + 1 / M := add_div _ _ _
  have n7 : |θ m - b / K| < 1 / M := by rw [abs_lt]; constructor <;> linarith [t1.1, t1.2]
  obtain ⟨b', e1, e2⟩ := m2 m (Finset.mem_range.2 n3)
  have hN1 := hN.trans_le (min_le_left _ _)
  have hN2 := hN.trans_le (min_le_right _ _)
  have e6 : |(b' : ℝ) / K - b / K| < 2 * (1 / M) := by
    have := abs_sub_le ((b' : ℝ) / K) (θ m) (b / K); linarith
  rw [← sub_div, abs_div, abs_of_pos hK, div_lt_iff₀ hK] at e6
  have e7 : 1 < 1 / M * K := by rw [one_div, inv_mul_eq_div, one_lt_div hM0]; exact m4
  have e8 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) ≤ s * x.primary.scale j := by
    have h2 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) = |(b' : ℝ) - b| + 1 := by
      push_cast
      rw [← max_sub_min_eq_abs]; ring_nf
    rw [h2]
    have h3 : 1 / M * K ≤ s / (10 * (q y).2.1) * (2 * (q y).2.1 * x.primary.scale j) := by gcongr
    have h4 : 5 * (s / (10 * (q y).2.1) * (2 * (q y).2.1 * x.primary.scale j)) = s * x.primary.scale j := by field_simp; ring
    have h5 : 0 < s * x.primary.scale j := by positivity
    linarith
  obtain ⟨p', p1, p2⟩ := e2 (min b b') (max b b' + 1) (min_le_right _ _) (Nat.lt_succ_of_le (le_max_right _ _))
  have e9 := m1 _ _ e8 _ (mem_image_of_mem _ (slice_mono _ (min_le_left _ _) (Nat.succ_le_succ (le_max_left _ _)) hp)) _ (mem_image_of_mem _ p1)
  have e10 := hmod (θ m) (b / K) (by linarith)
  change dist (x.primary.placement y j p) (x.primary.placement y j p') < ε / 4 at e9
  linarith [dist_triangle4 (x.primary.placement y j p) (x.primary.placement y j p') (rim Φ q e y (θ m)) (rim Φ q e y (b / K))]

end ready
end CriticalFK.P1729
#print axioms CriticalFK.P1729.cut_data
#print axioms CriticalFK.P1729.Ready.ring_near
