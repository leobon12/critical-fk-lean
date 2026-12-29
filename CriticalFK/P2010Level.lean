import CriticalFK.P2010Seen
import CriticalFK.P1419Site

/-! P2010, one level: in a frame which follows a comparison map all origins of frontier sides, up to `ε` before the end, are near a limit label. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2010
open S48 S08 S09 F14 P490

variable {Ω : Type} [MeasurableSpace Ω]

/-- The labels of one finite disk `x` with a frame `H`, against the sample `ω`. -/
def LevelSeen (T : TreeSpace Ω) (ω : Ω) (ε : ℝ) (x : FDisk) (b : SideLengths) (w : List Step) (H : Frame x.1) : Prop :=
  ∀ (i : ℕ) (o : Occurrence) d c, OccAt x b w i o d → beforeLengths b (asSequence w) i = some c →
    (i : ℝ) ≤ ((T.path ω).1.toReal - ε) * F05.peelingTime x.1.1 →
    Seen T ω (continuumSide o.side) ε (i / F05.peelingTime x.1.1) (o.height / x.1.1) (c.get o.side / x.1.1) (H.place (origin H.cap d))

variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem occ_fr {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {F : ChildFrames L} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ} {c E l}
    (S : Setup T ω L F J G U c E l) {n i : ℕ} {o : Occurrence} {d c'} (h : OccAt (L.x n) (L.split n) (L.word n) i o d)
    (hc : beforeLengths (L.split n) (asSequence (L.word n)) i = some c') :
    i ≤ (L.word n).length ∧ c' = c n i ∧ o.height ≤ (c n i).get o.side ∧ fr (J n) (L.word n) (c n) (E n) i o = origin (J n) d := by
  obtain ⟨c₁, l₁, E₁, h1, h2, h3, h4, h5⟩ := h
  have hi := S.alive (show P187.Alive _ _ i by unfold P187.Alive; rw [h1]; rfl)
  have h6 := (S.track n).lens hi
  obtain rfl := Option.some.inj (h1.symm.trans h6)
  obtain rfl := Option.some.inj (hc.symm.trans h1)
  have h7 := P489.run_unique h3 ((S.track n).run i hi)
  rw [h7] at h4
  obtain rfl : E n i = E₁ := by simpa using h4
  obtain ⟨a, h8, rfl⟩ := Option.map_eq_some_iff.1 h5
  have h9 := P187.valid_get.1 h2
  exact ⟨hi, rfl, h9, Front.fr_eq ⟨hi, h9, a, h8, rfl⟩⟩

/-- **One level.** -/
theorem level_seen (hL : Level T ω L) (hI : S07.IntrinsicClock (T.path ω)) {F : ChildFrames L} (H : ∀ n, Frame (L.x n).1)
    {G : ∀ n, Cap (H n).cap → ℂ} (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, LevelSeen T ω ε (L.x n) (L.split n) (L.word n) (H n) := by
  by_contra hcon
  obtain ⟨U, hU, hbad⟩ := P491.ultra hcon
  obtain ⟨c, E, l, S⟩ := exists_setup hL (fun n => (H n).exact) hG hU
  have hgeo := hL.2.2.2.1
  -- the bad occurrences
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ y : ℕ × Occurrence, (y.1 ≤ (L.word n).length ∧ y.2.height ≤ (c n y.1).get y.2.side ∧
      (y.1 : ℝ) ≤ ((T.path ω).1.toReal - ε) * F05.peelingTime (L.size n)) ∧
      ¬ Seen T ω (continuumSide y.2.side) ε (y.1 / F05.peelingTime (L.size n)) (y.2.height / L.size n) ((c n y.1).get y.2.side / L.size n)
        ((H n).place (fr (H n).cap (L.word n) (c n) (E n) y.1 y.2)) := by
    filter_upwards [hbad] with n hn
    unfold LevelSeen at hn
    push Not at hn
    obtain ⟨i, o, d, c', h1, h2, h3, h4⟩ := hn
    obtain ⟨k1, rfl, k3, k4⟩ := occ_fr S h1 h2
    exact ⟨(i, o), ⟨k1, k3, h3⟩, by rw [k4]; exact h4⟩
  have : Nonempty (ℕ × Occurrence) := ⟨(0, ⟨.left, 0⟩)⟩
  obtain ⟨y, hy⟩ := hex.choice
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ n in (U : Filter ℕ), (y n).2.side = a := by
    rcases U.em fun n => (y n).2.side = .left with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨.right, h1.mono fun n hn => by cases h2 : (y n).2.side <;> simp_all⟩
  set i : ℕ → ℕ := fun n => (y n).1
  set m : ℕ → ℕ := fun n => (y n).2.height
  have hm : P490.Ok L c U i a m := by
    filter_upwards [hy, ha] with n h1 h2 using ⟨h1.1.1, h2 ▸ h1.1.2.1⟩
  have htime : ∀ n, 0 < F05.peelingTime (L.size n) := fun n => P165.time_pos (P491.size_one hL n)
  have hτ : 0 < (T.path ω).1.toReal := ENNReal.toReal_pos hgeo.2.2.1.1.1.ne' (P489.life_ne hL)
  -- not late
  obtain ⟨t, p, hi⟩ : ∃ t p, Mid L (T.path ω) U l i t p := by
    refine (S.mid_or_late i).resolve_right fun hlate => ?_
    set r : ℝ := max 0 ((T.path ω).1.toReal - ε / 2)
    have hr : ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < (T.path ω).1 := by
      rw [← ENNReal.ofReal_toReal (P489.life_ne hL)]
      exact (ENNReal.ofReal_lt_ofReal_iff hτ).2 (max_lt hτ (by linarith))
    obtain ⟨n, h1, h2⟩ := ((hlate _ hr).and hy).exists
    rw [Real.coe_toNNReal _ (le_max_left _ _)] at h1
    have h3 := h1.trans h2.1.2.2
    have h4 := le_of_mul_le_mul_right h3 (htime n)
    have h5 := le_max_right 0 ((T.path ω).1.toReal - ε / 2)
    linarith
  obtain ⟨h', -, hh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := stateHeight (T.path ω) (continuumSide a) t p + 1)).ultrafilter_le_nhds
    (U.map fun n => (m n : ℝ) / L.size n) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      filter_upwards [hm, (S.mid_side hi a).eventually (gt_mem_nhds (lt_add_one _))] with n h1 h2
      exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast h1.2) (by positivity)).trans h2.le⟩)
  have hh : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h') := hh
  obtain ⟨h0, hle⟩ := S.height_le hi hm hh
  have hlab := S.label_limit hi hm hh
  have hplace : Tendsto (fun n => dist ((H n).place (vx L (fun n => (H n).cap) c E i a m n))
      (OnePoint.some (Bstate (T.branch ω) (continuumSide a) t p h') : ST3.Sphere)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hm, S.ultra (hH (δ / 2) (half_pos hδ)),
      Metric.tendsto_nhds.1 ((OnePoint.continuous_coe.tendsto _).comp hlab) (δ / 2) (half_pos hδ)] with n h1 h2 h3
    obtain ⟨d, -, h4⟩ := S.occ (o := ⟨a, m n⟩) h1.1 h1.2
    have h5 := h2 (vx L (fun n => (H n).cap) c E i a m n) (by
      unfold vx; rw [← h4]; exact P489.origin_side (H n).exact d)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h5 h3).trans_eq (add_halves δ))
  have near : ∀ {f : ℕ → ℝ} {z : ℝ}, Tendsto f U (𝓝 z) → ∀ᶠ n in (U : Filter ℕ), |f n - z| < ε := fun hf => Metric.tendsto_nhds.1 hf ε hε
  obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := (hy.and (ha.and ((near (S.mid_time hi)).and ((near hh).and ((near (S.mid_side hi a)).and
    (hplace.eventually (gt_mem_nhds hε))))))).exists
  refine n1.2 ?_
  have e : (y n).2 = ⟨a, m n⟩ := by rw [← n2]
  rw [e]
  exact seen_of hgeo hI hi.1 (Setup.mid_pos hi) h0 hle n3 n4 n5 n6

end CriticalFK.P2010
