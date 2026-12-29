import CriticalFK.P1172Resolve
import CriticalFK.P1172Moduli
import CriticalFK.P1172Events
import CriticalFK.P1172Fan
import CriticalFK.P1172Caller
import CriticalFK.P1172Fine
import CriticalFK.P658Final
import CriticalFK.P657Final
import CriticalFK.P652
import CriticalFK.P662
import CriticalFK.P656
import CriticalFK.P651
import CriticalFK.P483Uniform
import CriticalFK.P480Fresh
import CriticalFK.P483Tail
import CriticalFK.P660Length
import CriticalFK.P487
import CriticalFK.P483Area
import CriticalFK.P655Start
import CriticalFK.P660Plan
import CriticalFK.P489Main
import CriticalFK.P490
import CriticalFK.P491Near

/-! P1172, outline: rings, sweeps and ends of one disk from three gaps (`Gap1` moduli measurable, `Gap2` sweeps, `Gap3` rings of one level) and
`S48.FanMesh`. The gluing over the depth is `near_with`, the points are `points`, the callers `callerDarts`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1172
open S48 I01 S03 P660

/-- THE CHOSEN MODULI ARE MEASURABLE. Files: `P1172Defs` (`NodeMod`, `nodeS`, `Carry`, `mod`), `P1172Moduli`, `P1172Events` (style), `P472Tip`,
`P489Aper`, `P489Ball`, `P660Law`, `P754Meas`, `P488`, `P908Rim` and `P660Good` (jumps as measurable functions).
Proof. (1) For fixed `η, s` the set `{ω | NodeMod T ω η s}` is null-measurable for `T.law`. The jumps are listed by `S07.jumpEnumeration (T.path ω)`, times
and sizes measurable, so the clauses about jumps are countable intersections; a condition on a whole image is a condition on the images of a
countable dense set of the closed disc (all maps are continuous, `T.shut` is measurable at a fixed point). (2) The trunk clause: almost surely the
jump times are dense (`P472Links`, `jumps_dense`, with the intrinsic clock from `S07.P5_3`, `P488.path_law`), the trunk is continuous
(`P489Ball.trunk_continuous`) and at a jump
time it is the image of the label `0` (`P489Aper.trunk_jump`); so it is a countable intersection of measurable conditions. (3) The label clause: labels
rational, by continuity of the label map. (4) `nodeS` is an infimum over naturals of such sets, so it is a.e. measurable; the same for `Carry` (countably many
`m'`). (5) `mod Φ z a b m` by induction on `b`: composition with a function into a countable set. (6) Passage to `Φ.law`: the law of `Φ.node z a` is absolutely
continuous with respect to `T.law` (`P660.node_law`), and `P660.fan_good` gives the good event at all nodes; the reindexing by size of jumps is
measurable (`P908Rim`, `P912Rim`). Replace `T.law`-null sets by measurable ones with `toMeasurable`. -/
def Gap1 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → ∀ a n, AEMeasurable (fun z => modulus Φ z a n) Φ.law

/-- ONE LEVEL: WHAT IS TAKEN IN A SHORT TIME, OR AFTER A LATE TIME, IS SMALL (the text is `LevelSweeps` of `P1172Turn`). Files: `P490` (`exists_setup`),
`P490Contour`, `P490Escape`, `P490Setup` (`free_small`), `P491RingProbe` (`ultra`, `pick_dep`), `P489Aper` (`trunk_jump`), `P489Vals` (`trunk_image`),
`P482Outer` (`dist_coe_le`).
Proof. By contradiction: along a subsequence, then an ultrafilter `U`, there are families `B n`, sides `β n, β' n` in them and points of their cells, whose places
are more than `1 / (2 (m + 1))` apart. (1) `offDarts x b w l r`: each side lies in the boundary of the piece of a step `i` with `l ≤ i < r`, or is loose
there. `i n / (time scale)` converges along `U` to a time `t`, or is late (`P490Contour.mid_or_late`); for the two sides `|t - t'| ≤ s`. (2) Late: both places
converge to the target (the clause of `IsLevelMap` on late steps). (3) Time `t`, piece not a fixed jump: the piece is small by the clause on
small pieces, touches the frontier near the tip (`P490Escape.slot_piece`, `piece_front`; loose side: `loose_front`), so the place converges to the trunk at
`t` (`P490Contour.tip_label`). (4) Piece of a fixed jump `j`: the family allows it only if its size is `≤ s` in the limit, or its time is after `τ - s`;
the first clause of `NodeMod` gives an image of size `≤ rad m`, and it contains the trunk at the time of `j` (`P489Aper.trunk_jump`). (5) The trunk clause of
`NodeMod` bounds the trunk between `t` and `t'` by `rad m`. So the two limits are at distance `≤ 4 rad m` in the plane, hence `≤ 16 rad m = 1 / (4 (m + 1))` on
the sphere, a contradiction, with `FramesFollow` for the passage from `G n` to the frame. (6) `restDarts x b w i`: the same with `i ≤` step, `i` after `τ - s`. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ), IsLevelMap T ω L (fun n => (H n).cap) F G → FramesFollow H G →
        ∀ (m : ℕ) (s : ℝ), 0 < s → NodeMod T ω (rad m) s → ∀ᶠ n in atTop, ∀ B,
          SweepFamily (L.x n) (L.split n) (L.word n) (T.path ω).1.toReal s B → HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B

/-- ONE LEVEL: A SHORT SLICE OF A RING IS SMALL (the text is `LevelRings` of `P1172Turn`). Files: `P491RingConvergence`, `P491RingNumbers`
(`ring_parameter_limit`), `P491LevelRings` (`level_ring_segment_small`), `P491RingVertex` (`track_ring_flags_small`), `P491RingTail`, `P491RingProbe`, `P489Only`.
Proof. By contradiction along an ultrafilter as in the gap for sweeps: rings at steps `i n` with runs, slices `lo n, hi n` with
`(hi n - lo n) / q n * size ≤ s` up to the normalisation, and two sides in the slice with places more than `1 / (2 (m + 1))` apart.
(1) The step `i n` is a step with a new face. If along `U` it is not a fixed jump, the whole piece with its ring is small (clause of `IsLevelMap`
on small pieces), or late, and both places have the same limit. (2) If it is a fixed jump `j`: the piece read in `ringDarts` is the piece of `L`
(`P489Only.attach_unique`, `join_unique`, `run_unique`), the ring sizes divided by the scale converge, and the parameter `lo n / q n` converges to a label
`u`, the parameter of every side of the slice to a label `v` with `|u - v| * jumpSize j ≤ s` (`ring_parameter_limit`; the join `IsJoin` gives the places of the
sides on the ring in the order of the outer boundary). (3) A ring side at a parameter which converges to `v` has places converging to the image of
the label `v` of the child `j` (`P491RingConvergence`; the flags are small by the clause on flags, and by `level_ring_segment_small`). (4) The label clause
of `NodeMod` gives a distance `≤ rad m` between the images of `u` and `v`, so `≤ 2 rad m` between two sides, `≤ 8 rad m < 1 / (2 (m + 1))` on the
sphere, a contradiction. The case `|u - v|` near `1` (slice across the seam) does not occur, because a slice has `lo ≤ hi ≤ q`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ), IsLevelMap T ω L (fun n => (H n).cap) F G → FramesFollow H G →
        ∀ (m : ℕ) (s : ℝ), 0 < s → NodeMod T ω (rad m) s → ∀ᶠ n in atTop, ∀ B,
          RingFamily (L.x n) (L.split n) (L.word n) s B → HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B

theorem rawCoupling : P658.RawCoupling :=
  P909.Gap3_of P657.FanBranch_of P652.FanExists_of P662.FanJumpSizes_of P656.CallerExplores_of P651.RootsFree_of P483.TailSmall_of P660.ring_conc
    (P907.Gap1_of P657.FanBranch_of P656.CallerExplores_of P651.RootsFree_of P483.UniformStart_of P480.FiniteFresh_of P483.TailSmall_of P660.ring_conc
      P1062.Gap9_of)
    (P908.Gap2_of P651.RootsFree_of P662.FanJumpSizes_of)

theorem refineCoupling : P658.RefineCoupling :=
  P910.Gap4_of P657.FanBranch_of P651.RootsFree_of P662.FanJumpSizes_of P487.StepConsistency_of P483.StepArea_of

theorem fanStep : S48.FanStep :=
  P658.FanStep_of P657.FanBranch_of P652.FanExists_of P662.FanJumpSizes_of P656.CallerExplores_of P651.RootsFree_of P483.UniformStart_of
    P480.FiniteFresh_of P483.TailSmall_of P660.ring_conc P487.StepConsistency_of P483.StepArea_of P489.LevelMap_of P490.LevelLifts_of
    (P482.NearHomeomorphism_of P481.CapSphere_of) (P491.LevelNear_of P481.CapSphere_of) P655.FanMeasurable_of

section
variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- **Couplings near to one depth, with the estimates in the same frame.** -/
theorem near_coupled (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hΦ : IsFan Φ) (h0 : Φ.start = none)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, P191.CoupledUpTo ε (fanLaw k) Φ.law (NearWith Φ (FineAt DartFine Φ (modulus Φ)) (d + 1) ε) := by
  by_contra hcon
  have hf : ∀ N, ∃ k ≥ N, ¬ P191.CoupledUpTo ε (fanLaw k) Φ.law (NearWith Φ (FineAt DartFine Φ (modulus Φ)) (d + 1) ε) := by
    intro N
    by_contra! h
    exact hcon (eventually_atTop.2 ⟨N, h⟩)
  choose k hk hbad using hf
  have hkw : P658.Approaches Φ k (fun _ => none) := ⟨tendsto_atTop_mono hk tendsto_id, fun _ => h0⟩
  have hall : AllCoupled T d := fan_all P655.FanStart_of fanStep d
  obtain ⟨r, hr, Q₀, hQ₀, hR₀⟩ := rawCoupling Ω T d hall Z Φ hΦ k _ hkw
  obtain ⟨s, hs, hS⟩ := refineCoupling Ω Z T Φ hΦ d (k ∘ r) _ Q₀ (P658.approaches_subseq hkw hr) hQ₀ hR₀
  have hlaw := P658.sequenceLaw_sub hQ₀ s
  set Q := Q₀.map (P658.reindex s) with hQ
  have := hQ₀.1
  have := hlaw.1
  have hE (n : ℕ) : NullMeasurableSet {v : (ℕ → FanInput) × Z | NearWith Φ (FineAt DartFine Φ (modulus Φ)) (d + 1) ε (v.1 n) v.2} Q :=
    dart_events (f := fun v : (ℕ → FanInput) × Z => v.1 n) (g := Prod.snd) hΦ (h1 Ω Z T Φ hΦ) (by fun_prop) measurable_snd hlaw.2.2 (d + 1) hε
  have hgood : ∀ᵐ v ∂Q, ∀ᶠ n in atTop, NearWith Φ (FineAt DartFine Φ (modulus Φ)) (d + 1) ε (v.1 n) v.2 := by
    apply P192.ae_map_push (P658.measurable_reindex s)
    filter_upwards [hS] with v hv
    exact near_with P481.CapSphere_of P489.LevelMap_of P490.LevelLifts_of (P482.NearHomeomorphism_of P481.CapSphere_of)
      (P491.LevelNear_of P481.CapSphere_of) h2 h3 callerDarts (modGood hv.2.1.1) hv (Nat.succ_pos d) ε hε
  obtain ⟨n, hn⟩ := ((P492.measure_bad_tendsto hE hgood).eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  apply hbad (r (s n))
  have hm : Measurable (fun v : (ℕ → FanInput) × Z => (v.1 n, v.2)) := by fun_prop
  have hR1 : (Q.map fun v => (v.1 n, v.2)).map Prod.fst = fanLaw (k (r (s n))) := by
    rw [Measure.map_map measurable_fst hm]; exact hlaw.2.1 n
  have hR2 : (Q.map fun v => (v.1 n, v.2)).map Prod.snd = Φ.law := by
    rw [Measure.map_map measurable_snd hm]; exact hlaw.2.2
  refine ⟨Q.map fun v => (v.1 n, v.2), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, hR1, hR2, ?_⟩
  change (Q.map fun v => (v.1 n, v.2)) {v | NearWith Φ (FineAt DartFine Φ (modulus Φ)) (d + 1) ε v.1 v.2}ᶜ ≤ _
  rw [Measure.map_apply₀ hm.aemeasurable (dart_events (f := Prod.fst) (g := Prod.snd) hΦ (h1 Ω Z T Φ hΦ) measurable_fst measurable_snd hR2
    (d + 1) hε).compl]
  exact hn.le

/-- **One disk, with the estimates for the cells of sides.** -/
theorem dart_coupled (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hM : S48.FanMesh)
    (hΦ : IsFan Φ) (h0 : Φ.start = none) : DiskCoupled Φ (FineAt DartFine Φ (modulus Φ)) := by
  intro d ε hε
  obtain ⟨D, hD, δ, hδ, hδε, N, A, hA, hsmall, hres⟩ := uniform_frame hΦ
    (P913.resolution hM Ω Z T Φ hΦ h0 fun D => fan_all P655.FanStart_of fanStep D) (d + 1) hε (half_pos hε)
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  filter_upwards [near_coupled h1 h2 h3 hΦ h0 D hδ, eventually_ge_atTop N] with k ⟨Q, hprob, hfst, hsnd, hbad⟩ hk
  have hper : ∀ᵐ v ∂Q, v.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ P658.fanLaw_perimeter k)
  refine ⟨Q, hprob, hfst, hsnd, ?_⟩
  have hsub : {v | ¬ FullWith Φ (FineAt DartFine Φ (modulus Φ)) d ε v.1 v.2} ≤ᵐ[Q]
      {v | ¬ NearWith Φ (FineAt DartFine Φ (modulus Φ)) (D + 1) δ v.1 v.2} ∪ (Prod.snd ⁻¹' Aᶜ) := by
    filter_upwards [hper] with v hv
    intro hfull
    by_cases hn : NearWith Φ (FineAt DartFine Φ (modulus Φ)) (D + 1) δ v.1 v.2
    · refine .inr fun hz => hfull ?_
      obtain ⟨F, hF, g1, g2, g3⟩ := hn
      obtain ⟨g4, g5⟩ := hres v.2 hz v.1 (hv.symm ▸ hk) F hF g1 g2
      exact ⟨F, hF, g4, g5, P658.callersNear_mono hδ (by linarith) (by omega) g2, fineAt_mono hδ (by linarith) (by omega) g3⟩
    · exact .inl hn
  have hsecond : Q (Prod.snd ⁻¹' Aᶜ) = Φ.law Aᶜ := by rw [← hsnd, Measure.map_apply measurable_snd hA.compl]
  calc Q {v | ¬ FullWith Φ (FineAt DartFine Φ (modulus Φ)) d ε v.1 v.2}
      ≤ Q ({v | ¬ NearWith Φ (FineAt DartFine Φ (modulus Φ)) (D + 1) δ v.1 v.2} ∪ (Prod.snd ⁻¹' Aᶜ)) := measure_mono_ae hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (ε / 2) := add_le_add hbad (hsecond ▸ hsmall)
    _ = ENNReal.ofReal (δ + ε / 2) := (ENNReal.ofReal_add hδ.le (half_pos hε).le).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
end

theorem fine_all (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hM : S48.FanMesh) :
    FineCoupled AllFine :=
  points P481.CapSphere_of fun _ _ _ _ _ _ _ Φ hΦ h0 => ⟨modulus Φ, .of_forall fun _ _ _ => mod_pos .., dart_coupled h1 h2 h3 hM hΦ h0⟩

/-- A weaker clause. -/
theorem fineCoupled_mono {C C' : FineClause} (h : ∀ k x c place K τ s ε, C k x c place K τ s ε → C' k x c place K τ s ε)
    (H : FineCoupled C) : FineCoupled C' := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  obtain ⟨s, hs, hD⟩ := H Ω Z T Φ hΦ h0
  refine ⟨s, hs, fun d ε hε => (hD d ε hε).mono fun k hk => P660.CoupledUpTo.mono le_rfl ?_ hk⟩
  rintro x z ⟨F, g1, g2, g3, g4, g5⟩
  exact ⟨F, g1, g2, g3, g4, fun a ha hi n hn => (g5 a ha hi n hn).imp fun c hc => ⟨hc.1, h _ _ _ _ _ _ _ _ hc.2⟩⟩

theorem Gap1_plan (h1 : CriticalFK.P1172.Gap1) (h2 : CriticalFK.P1172.Gap2) (h3 : CriticalFK.P1172.Gap3)
    (hM : CriticalFK.S48.FanMesh) : CriticalFK.P660.Gap1 :=
  fun _ => fineCoupled_mono (fun _ _ _ _ _ _ _ _ h => h.1) (fine_all h1 h2 h3 hM)

theorem Gap2_plan (h1 : CriticalFK.P1172.Gap1) (h2 : CriticalFK.P1172.Gap2) (h3 : CriticalFK.P1172.Gap3)
    (hM : CriticalFK.S48.FanMesh) : CriticalFK.P660.Gap2 :=
  fun _ => fineCoupled_mono (fun _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩) (fine_all h1 h2 h3 hM)

theorem Gap3_plan (h1 : CriticalFK.P1172.Gap1) (h2 : CriticalFK.P1172.Gap2) (h3 : CriticalFK.P1172.Gap3)
    (hM : CriticalFK.S48.FanMesh) : CriticalFK.P660.Gap3 :=
  fun _ => fine_all h1 h2 h3 hM

end CriticalFK.P1172
