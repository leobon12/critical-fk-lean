import CriticalFK.P1656Stage

/-! P1656: `S09.MarkedComparison` is the same as countably many bounds for one sequence of placements; the choice of one
placement for each stage from finitely many bounds at a time. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1656
open I01 P1382 P1655

/-- One choice for all bounds. -/
theorem diagonal {F : ℕ → Type*} (P : ℕ → ∀ j, F j → Prop) (Q : ∀ j, F j → Prop) (h0 : ∀ j, ∃ f, Q j f)
    (h : ∀ k, ∀ᶠ j in atTop, ∃ f, Q j f ∧ ∀ m ≤ k, P m j f) :
    ∃ f : ∀ j, F j, (∀ j, Q j (f j)) ∧ ∀ m, ∀ᶠ j in atTop, P m j (f j) := by
  let R : ℕ → ℕ → Prop := fun j k => ∃ f, Q j f ∧ ∀ m ≤ k, P m j f
  have h1 : ∀ j, ∃ f, Q j f ∧ ∀ k ≤ j, R j k → ∀ m ≤ k, P m j f := fun j => by
    by_cases hj : ∃ k ≤ j, R j k
    · obtain ⟨k, hk, hR⟩ := hj
      obtain ⟨f, hf, hp⟩ := Nat.findGreatest_spec (P := R j) hk hR
      exact ⟨f, hf, fun k' hk' hR' m hm => hp m (hm.trans (Nat.le_findGreatest hk' hR'))⟩
    · obtain ⟨f, hf⟩ := h0 j
      exact ⟨f, hf, fun k hk hR => absurd ⟨k, hk, hR⟩ hj⟩
  choose f hf hp using h1
  refine ⟨f, hf, fun m => ?_⟩
  filter_upwards [h m, eventually_ge_atTop m] with j h2 h3 using hp j m h3 h2 m le_rfl

/-- A surface without randomness with given maps and placements. -/
def fake (l : PrimaryLimit) (S : S09.SphereMarked) (z : ℕ → PalmSample) (H : ∀ j, Place (z j)) : RawSurfaceData Unit where
  primary := { law := 0, scale := 0, finite := fun j _ => z j, limit := fun _ => l, placement := fun _ j => H j }
  sphere _ := S
  height _ := 0

theorem near_fake (l : PrimaryLimit) (S : S09.SphereMarked) (z : ℕ → PalmSample) (H : ∀ j, Place (z j)) (j : ℕ) {k : ℕ}
    (a : Fin k → ST3.Loop × ℝ) (ε : ℝ) : Near a ε (partOf (rawStage (fake l S z H) j ())) ↔
      NearF a ε (z j) fun c => ST3.loopOf (loopH (z j) (H j) c) := by
  have h : (fun c : Ring (z j) => ST3.loopOf (loopAt (z j) (partOf (rawStage (fake l S z H) j ())).2.2 c)) =
      fun c => ST3.loopOf (loopH (z j) (H j) c) := funext fun c =>
    P266.loop_of_trace (loopAt_spec (fake l S z H) () j c).1 (loopH_injective _ _ c)
      ((loopAt_spec (fake l S z H) () j c).2.trans (loopH_range (z j) (H j) c).symm)
  rw [← h]
  rfl

theorem weakly_iff {μ : ℕ → ProbabilityMeasure ST3.Sphere} {ν : ProbabilityMeasure ST3.Sphere} :
    S09.FiniteWeakly (fun j => (μ j : Measure ST3.Sphere)) (ν : Measure ST3.Sphere) ↔ Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · exact fun h f => h.2.2 f f.continuous f.isBounded_range
  · intro h
    refine ⟨fun j => inferInstance, inferInstance, fun f hf hb => ?_⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun x => hC _ (mem_range_self x))

theorem data_of_comparison (l : PrimaryLimit) {z : ℕ → PalmSample} {S : S09.SphereMarked}
    (h : S09.MarkedComparison (fun j => markedOf (z j)) S) :
    ∃ H : ∀ j, Place (z j), (∀ j, S09.PositivePlacement (markedOf (z j)).1 (H j)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, Mesh (z j) (H j) ε) ∧
      Tendsto (fun j => dataOf (z j) (H j)) atTop (𝓝 (limitData S)) ∧
      ∀ m : ℕ, ∃ q : Code, q.2 = m ∧ Reads (listOf q) (tol q) S.1 ∧
        ∀ᶠ j in atTop, NearF (listOf q) (tol q) (z j) fun c => ST3.loopOf (loopH (z j) (H j) c) := by
  obtain ⟨H, η, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have e : ∀ j, ST3.loopOf (η j) = ST3.loopOf (loopH (z j) (H j) (markedLoop (z j)).loop) := fun j =>
    P266.loop_of_trace (h5 j).1 (loopH_injective _ _ _) ((h5 j).2.trans (loopH_range _ _ _).symm)
  refine ⟨H, h1, h2, ?_, fun m => ?_⟩
  · refine (weakly_iff (μ := fun j => (dataOf (z j) (H j)).1) (ν := S.1.1.1.2).1 h3).prodMk_nhds (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_
      (Tendsto.prodMk_nhds ?_ h10))))
    · rw [tendsto_iff_dist_tendsto_zero]
      exact h6.congr fun j => congrArg (fun a => ST3.dLoop a S.2.1) (e j)
    · refine tendsto_pi_nhds.2 fun side => (h7 side).congr fun j => ?_
      rw [e j]
    · exact tendsto_pi_nhds.2 h8
    · exact tendsto_pi_nhds.2 h9
  · obtain ⟨q, hq, hr, hn⟩ := lists_of_comparison (fake l S z H) () h4 m
    exact ⟨q, hq, hr, hn.mono fun j hj => (near_fake l S z H j _ _).1 hj⟩

theorem comparison_of_data (l : PrimaryLimit) {z : ℕ → PalmSample} {S : S09.SphereMarked} (H : ∀ j, Place (z j))
    (h1 : ∀ j, S09.PositivePlacement (markedOf (z j)).1 (H j))
    (h2 : ∀ ε > 0, ∀ᶠ j in atTop, Mesh (z j) (H j) ε)
    (h3 : Tendsto (fun j => dataOf (z j) (H j)) atTop (𝓝 (limitData S)))
    (h4 : ∀ m : ℕ, ∃ q : Code, q.2 = m ∧ Reads (listOf q) (tol q) S.1 ∧
        ∀ᶠ j in atTop, NearF (listOf q) (tol q) (z j) fun c => ST3.loopOf (loopH (z j) (H j) c)) :
    S09.MarkedComparison (fun j => markedOf (z j)) S := by
  have a1 := h3.fst_nhds
  have a2 := h3.snd_nhds.fst_nhds
  have a3 := h3.snd_nhds.snd_nhds.fst_nhds
  have a4 := h3.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have a5 := h3.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have a6 := h3.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  refine ⟨H, fun j => loopH (z j) (H j) (markedLoop (z j)).loop, h1, h2,
    weakly_iff (μ := fun j => (dataOf (z j) (H j)).1) (ν := S.1.1.1.2).2 a1, ?_,
    fun j => ⟨loopH_injective _ _ _, loopH_range _ _ _⟩, tendsto_iff_dist_tendsto_zero.1 a2, tendsto_pi_nhds.1 a3,
    tendsto_pi_nhds.1 a4, tendsto_pi_nhds.1 a5, a6⟩
  refine comparison_of_lists (fake l S z H) () fun m => ?_
  obtain ⟨q, hq, hr, hn⟩ := h4 m
  exact ⟨q, hq, hr, hn.mono fun j hj => (near_fake l S z H j _ _).2 hj⟩

instance data_second : SecondCountableTopology Data := by
  have := P12.loop_secondCountable
  have := P10.sphere_secondCountable
  infer_instance

/-- **Passage of the comparison**: if the new maps have, from some stage on, every property `Has L` (L from a
countable basis) which the old maps have from some stage on, then they satisfy the comparison with the same limit. -/
theorem comparison_transfer (l : PrimaryLimit) {b : Set (Set Data)} (hb : TopologicalSpace.IsTopologicalBasis b)
    {z z' : ℕ → PalmSample} {S : S09.SphereMarked} (h : S09.MarkedComparison (fun j => markedOf (z j)) S)
    (ht : ∀ L : List (Code × Set Data), (∀ p ∈ L, p.2 ∈ b) → (∀ᶠ j in atTop, Has L (z j)) → ∀ᶠ j in atTop, Has L (z' j)) :
    S09.MarkedComparison (fun j => markedOf (z' j)) S := by
  obtain ⟨H, h1, h2, h3, h4⟩ := data_of_comparison l h
  choose q hq hr hn using h4
  obtain ⟨U, hU, hUb⟩ := (hb.nhds_hasBasis (a := limitData S)).exists_antitone_subbasis
  have g : ∀ m, ∀ᶠ j in atTop, Good (q m) (U m) (z j) (H j) := fun m => by
    filter_upwards [h2 _ (tol_pos (q m)), hn m, h3 (hUb.1.mem_of_mem trivial)] with j a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨K, k1, k2⟩ := diagonal (F := fun j => Place (z' j)) (fun m j f => Good (q m) (U m) (z' j) f)
    (fun j f => S09.PositivePlacement (markedOf (z' j)).1 f) (fun j => exists_positive (z' j)) fun k => by
      have a1 : ∀ᶠ j in atTop, Has ((List.range (k + 1)).map fun m => (q m, U m)) (z j) := by
        have : ∀ᶠ j in atTop, ∀ m ∈ Finset.range (k + 1), Good (q m) (U m) (z j) (H j) :=
          (Finset.eventually_all _).2 fun m _ => g m
        refine this.mono fun j hj => ⟨H j, h1 j, fun p hp => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
        exact hj m (Finset.mem_range.2 (List.mem_range.1 hm))
      refine (ht _ (fun p hp => ?_) a1).mono ?_
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
        exact (hU m).1
      · rintro j ⟨f, f1, f2⟩
        exact ⟨f, f1, fun m hm => f2 (q m, U m) (List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩)⟩
  refine comparison_of_data l K k1 (fun ε hε => ?_) ?_ fun m => ⟨q m, hq m, hr m, (k2 m).mono fun j hj => hj.2.1⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine (k2 m).mono fun j hj t p p' => (hj.1 t p p').trans ?_
    unfold tol
    rwa [hq m]
  · exact hUb.1.tendsto_right_iff.2 fun m _ => (k2 m).mono fun j hj => hj.2.2

end CriticalFK.P1656
