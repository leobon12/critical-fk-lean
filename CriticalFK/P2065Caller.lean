import CriticalFK.P2065Word
import CriticalFK.P2065First
import CriticalFK.P656Initial
import CriticalFK.P1982Tape
import CriticalFK.P1825Pair

/-! P2065: with probability at least `1/p` times the probability of the targeted exploration the fresh caller of a fixed disk of perimeter `p` starts at a
given slot, has the given target and makes the given steps. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2065
open I01 S03 S08 S48 P490 P656 P659 F14 P1498 P1829

theorem words_le {A B L : Type} [Countable L] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    (f : A → L) (g : B → L) (hg : ∀ w, MeasurableSet {b | g b = w}) (h : ∀ w, μ {a | f a = w} ≤ ν {b | g b = w}) (S : Set A) :
    μ S ≤ ν {b | ∃ a ∈ S, g b = f a} := by
  have h1 : S ⊆ ⋃ w ∈ f '' S, {a | f a = w} := fun a ha => mem_iUnion₂.2 ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
  have h2 : {b | ∃ a ∈ S, g b = f a} = ⋃ w ∈ f '' S, {b | g b = w} := by
    ext b; simp
  have hc : (f '' S).Countable := to_countable _
  rw [h2, measure_biUnion hc (fun w _ w' _ hne => Set.disjoint_left.2 fun b h3 h4 => hne (h3.symm.trans h4)) fun w _ => hg w]
  exact (measure_mono h1).trans ((measure_biUnion_le _ hc _).trans (ENNReal.tsum_le_tsum fun w => h _))

variable {k : ℕ} {M : ST1.F (ST4.size k)} {m : ST1.MarkTriple (ST1.representative M).1.val} {D : EmbeddedDisk (ST1.representative M)}

theorem fresh_source (u : Seeds) (b : Bool) : (freshCaller (sam m u) D b).sourceIndex = sl D.filling.1 (sourceSeed u D.key) := rfl

theorem fresh_target (hD : Function.Injective D.dart) {x : ℕ} (h1 : 1 ≤ x) (h2 : x < D.filling.1) {u : Seeds} (b : Bool)
    (h : Fst D.filling.1 x (targetSeed u D.key)) : (freshCaller (sam m u) D b).target (sam m u) =
      some (D.boundary[(sl D.filling.1 (sourceSeed u D.key) + x) % D.filling.1]'(by rw [boundary_length]; exact Nat.mod_lt _ (by omega))) := by
  have hp : 0 < D.filling.1 := by omega
  set s := sl D.filling.1 (sourceSeed u D.key) with hs
  have hl := boundary_length D
  have hsp : s < D.filling.1 := by rw [hs, sl_eq hp]; exact Nat.mod_lt _ hp
  have hat : ∀ j, (freshCaller (sam m u) D b).targetAt (sam m u) j =
      D.boundary[(sl D.filling.1 (targetSeed u D.key j) + s) % D.filling.1]? := by
    intro j
    have hL : (D.boundary.rotate s).length = D.filling.1 := by rw [List.length_rotate, hl]
    have hj : sl D.filling.1 (targetSeed u D.key j) < D.filling.1 := by rw [sl_eq hp]; exact Nat.mod_lt _ hp
    change (do let i ← cyclicSlot (D.boundary.rotate s).length (targetSeed u D.key j); (D.boundary.rotate s)[i.val]? : Option ℕ) = _
    have : ∀ N, N = D.filling.1 → (do let i ← cyclicSlot N (targetSeed u D.key j); (D.boundary.rotate s)[i.val]? : Option ℕ) =
        (D.boundary.rotate s)[sl D.filling.1 (targetSeed u D.key j)]? := by
      rintro N rfl
      simp [sl, cyclicSlot, hp]
    rw [this _ hL, List.getElem?_rotate (by omega), hl]
  obtain ⟨j, h3, h4⟩ := h
  have hlt : (s + x) % D.filling.1 < D.boundary.length := by rw [hl]; exact Nat.mod_lt _ hp
  have hact : (freshCaller (sam m u) D b).active = D.boundary[s]'(by omega) := by
    change D.boundary[s]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hnd := boundary_nodup D hD
  have hT : (freshCaller (sam m u) D b).targetAt (sam m u) j = some (D.boundary[(s + x) % D.filling.1]) := by
    rw [hat, h3, Nat.add_comm x s, List.getElem?_eq_getElem hlt]
  have hne : D.boundary[(s + x) % D.filling.1] ≠ (freshCaller (sam m u) D b).active := by
    rw [hact]
    intro hc
    have := (List.Nodup.getElem_inj_iff hnd).1 hc
    rcases Nat.lt_or_ge (s + x) D.filling.1 with h5 | h5
    · rw [Nat.mod_eq_of_lt h5] at this; omega
    · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)] at this; omega
  have he : ∃ j, ∃ t, (freshCaller (sam m u) D b).targetAt (sam m u) j = some t ∧ t ∈ (freshCaller (sam m u) D b).eligible ∧
      t ≠ (freshCaller (sam m u) D b).active := ⟨j, _, hT, List.getElem_mem hlt, hne⟩
  have hn : Nat.find he = j := by
    refine (Nat.find_eq_iff he).2 ⟨⟨_, hT, List.getElem_mem hlt, hne⟩, ?_⟩
    rintro i hi ⟨t, h5, -, h6⟩
    rw [hat, h4 i hi, Nat.zero_add, Nat.mod_eq_of_lt hsp, List.getElem?_eq_getElem (by omega)] at h5
    exact h6 (by rw [hact]; exact (Option.some.inj h5).symm)
  unfold FanCaller.target
  rw [dite_eq_left he, hn, hT]

/-- The state of the caller with source `s` and target `s + x`. -/
def st (D : EmbeddedDisk (ST1.representative M)) (s x : ℕ) : PeelState (ST1.representative M) :=
  ⟨D, frameAt D.boundary s ((s + x) % D.filling.1)⟩

theorem st_left {s x : ℕ} (hs : s < D.filling.1) (h1 : 1 ≤ x) (h2 : x < D.filling.1) : (st D s x).frame.lengths.left + 1 = x := by
  have hl := boundary_length D
  have hp : 0 < D.filling.1 := by omega
  have e : (s + D.filling.1 - (s + x) % D.filling.1) % D.filling.1 = D.filling.1 - x := by
    rcases Nat.lt_or_ge (s + x) D.filling.1 with h5 | h5
    · rw [Nat.mod_eq_of_lt h5, show s + D.filling.1 - (s + x) = D.filling.1 - x by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (a := s + x - D.filling.1) (by omega), show s + D.filling.1 - (s + x - D.filling.1) = (D.filling.1 - x) + D.filling.1 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [st, frameAt, SlotFrame.lengths, hl, Nat.mod_mod, e, List.length_reverse, List.length_drop, List.length_rotate]
  omega

theorem fresh_steps (hD : Function.Injective D.dart) {x : ℕ} (h1 : 1 ≤ x) (h2 : x < D.filling.1) {u : Seeds} (b : Bool)
    (h : Fst D.filling.1 x (targetSeed u D.key)) : callerSteps (sam m u) (freshCaller (sam m u) D b) =
      wd m (seedOf (signs u)) (6*(k+1)+1) (st D (sl D.filling.1 (sourceSeed u D.key)) x) := by
  have hT := fresh_target (m := m) hD h1 h2 b h
  have hi : D.boundary.idxOf (D.boundary[(sl D.filling.1 (sourceSeed u D.key) + x) % D.filling.1]'(by rw [boundary_length]; exact Nat.mod_lt _ (by omega))) =
      (sl D.filling.1 (sourceSeed u D.key) + x) % D.filling.1 := (boundary_nodup D hD).idxOf_getElem _ _
  unfold callerSteps callerTrace
  rw [hT]
  dsimp only
  unfold routeTrace
  rw [P1982.trace_same (y := ⟨M, m⟩) (u := u) (v := seedOf (signs u)) fun i => (sign_seedOf _ i).symm]
  exact congrArg (fun i => wd m (seedOf (signs u)) (6*(k+1)+1) ⟨D, frameAt D.boundary (sl D.filling.1 (sourceSeed u D.key)) i⟩) hi

theorem st_valid (hD : Function.Injective D.dart) {s x : ℕ} (hs : s < D.filling.1) (h1 : 1 ≤ x) (h2 : x < D.filling.1) :
    (st D s x).Valid ∧ ∀ (F : Filling) (r : DiskDart F.2 ≃ DiskDart D.filling.2), S48.IsReroot F D.filling s r → Rooted (st D s x) F r := by
  have h := choice_prob D.key hs h1 h2 (W := univ) .univ
  have hp0 : (0 : ℝ≥0∞) < seedsLaw {u | signs u ∈ univ ∧ sl D.filling.1 (sourceSeed u D.key) = s ∧ Fst D.filling.1 x (targetSeed u D.key)} := by
    refine lt_of_lt_of_le ?_ h
    rw [measure_univ, mul_one]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  obtain ⟨u, -, hu, hf⟩ := nonempty_of_measure_ne_zero hp0.ne'
  let m : ST1.MarkTriple (ST1.representative M).1.val := ST1.cornerMarks _
  have hT := fresh_target (m := m) hD h1 h2 true hf
  have hv := fresh_valid (x := sam m u) D hD true
  have hi := (boundary_nodup D hD).idxOf_getElem ((s + x) % D.filling.1) (by rw [boundary_length]; exact Nat.mod_lt _ (by omega))
  subst hu
  refine ⟨?_, fun F r hr => ?_⟩
  · have := caller_initial hv hT
    change (PeelState.mk D (frameAt D.boundary _ (D.boundary.idxOf _))).Valid at this
    rw [hi] at this; exact this
  · have := caller_initial_root hv hT hr
    change Rooted (PeelState.mk D (frameAt D.boundary _ (D.boundary.idxOf _))) F r at this
    rw [hi] at this; exact this

/-- The caller with source `s` and target `s + x` runs one of the words of `G`; read from the numbers. -/
def Ev (m : ST1.MarkTriple (ST1.representative M).1.val) (D : EmbeddedDisk (ST1.representative M)) (F : Filling) (s x : ℕ) (G : Set (List Bool)) : Set Seeds :=
  {u | signs u ∈ {q | ∃ c ∈ G, wd m (seedOf q) (6*(k+1)+1) (st D s x) = tw (Nat.card (DiskDart F.2) + 1) F x c} ∧
    sl D.filling.1 (sourceSeed u D.key) = s ∧ Fst D.filling.1 x (targetSeed u D.key)}

theorem words_meas (F : Filling) (s x : ℕ) (G : Set (List Bool)) :
    MeasurableSet {q | ∃ c ∈ G, wd m (seedOf q) (6*(k+1)+1) (st D s x) = tw (Nat.card (DiskDart F.2) + 1) F x c} := by
  have : {q | ∃ c ∈ G, wd m (seedOf q) (6*(k+1)+1) (st D s x) = tw (Nat.card (DiskDart F.2) + 1) F x c} =
    ⋃ c ∈ G, {q | wd m (seedOf q) (6*(k+1)+1) (st D s x) = tw (Nat.card (DiskDart F.2) + 1) F x c} := by ext q; simp
  rw [this]; exact .biUnion (to_countable _) fun c _ => wd_measurable m _ _ _

theorem ev_meas (F : Filling) (s x : ℕ) (G : Set (List Bool)) : MeasurableSet (Ev m D F s x G) := by
  have hm : Measurable fun u : Seeds => targetSeed u D.key := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hs : Measurable fun u : Seeds => sourceSeed u D.key := measurable_pi_apply _
  exact (signs_measurable (words_meas F s x G)).inter (((sl_measurable _).comp hs (measurableSet_singleton s)).inter (hm (fst_measurable _ _)))

/-- One target. -/
theorem caller_one (hD : Function.Injective D.dart) (hl : Located D) {s x : ℕ} (hs : s < D.filling.1) (h1 : 1 ≤ x) (h2 : x < D.filling.1)
    {F : Filling} {r : DiskDart F.2 ≃ DiskDart D.filling.2} (hr : S48.IsReroot F D.filling s r) (G : Set (List Bool)) :
    (D.filling.1 : ℝ≥0∞)⁻¹ * (((D.filling.1 - 1 : ℕ) : ℝ≥0∞)⁻¹ * tape (diskLoops F.2) G) ≤
      seedsLaw (Ev m D F s x G) := by
  obtain ⟨hv, hR⟩ := st_valid hD hs h1 h2
  have hcard : Fintype.card (DiskDart F.2) < 6*(k+1)+1 := by
    rw [Fintype.card_congr r]
    have hh := Fintype.card_le_of_injective D.dart hD
    rw [P70.tutteSide_card] at hh
    exact Nat.lt_succ_of_le hh
  have hw : tape (diskLoops F.2) G ≤ signLaw {q | ∃ c ∈ G, wd m (seedOf q) (6*(k+1)+1) (st D s x) = tw (Nat.card (DiskDart F.2) + 1) F x c} := by
    refine words_le _ _ _ _ (wd_measurable m _ _) (fun w => ?_) G
    have := word_law m (6*(k+1)+1) (st D s x) F r (Nat.card (DiskDart F.2) + 1) _ hv hl (hR F r hr) hcard (by rw [Nat.card_eq_fintype_card]; omega) le_rfl w
    rwa [st_left hs h1 h2] at this
  exact le_trans (by gcongr) (choice_prob D.key hs h1 h2 (words_meas F s x G))

theorem below_prod {A : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] (n : ℕ) (hn : 0 < n) (μ : Measure A) [SFinite μ] (G : Set (ℕ × A)) :
    ((uniformBelow n).prod μ) G = ∑ v ∈ Finset.range n, (n : ℝ≥0∞)⁻¹ * μ {a | (v, a) ∈ G} := by
  rw [Measure.prod_apply (MeasurableSet.of_discrete), uniformBelow, ite_eq_right hn.ne', S20.uniformOn, lintegral_smul_measure, lintegral_finsetSum_measure,
    Finset.card_range, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lintegral_dirac]; rfl

/-- **The root caller and the targeted exploration.** -/
theorem caller_bound (hD : Function.Injective D.dart) (hl : Located D) (b : Bool) {s : ℕ} (hs : s < D.filling.1) (hp : 2 ≤ D.filling.1)
    {F : Filling} {r : DiskDart F.2 ≃ DiskDart D.filling.2} (hr : S48.IsReroot F D.filling s r) (G : Set (ℕ × List Bool)) :
    (D.filling.1 : ℝ≥0∞)⁻¹ * ((uniformBelow (D.filling.1 - 1)).prod (tape (diskLoops F.2))) G ≤
      seedsLaw {u | (freshCaller (sam m u) D b).sourceIndex = s ∧ ∃ v c, (v, c) ∈ G ∧ v + 1 < D.filling.1 ∧
        (freshCaller (sam m u) D b).target (sam m u) = D.boundary[(s + (v + 1)) % D.filling.1]? ∧ ((freshCaller (sam m u) D b).target (sam m u)).isSome ∧
        callerSteps (sam m u) (freshCaller (sam m u) D b) = tw (Nat.card (DiskDart F.2) + 1) F (v + 1) c} := by
  rw [below_prod _ (by omega), Finset.mul_sum]
  let E : ℕ → Set Seeds := fun v => Ev m D F s (v + 1) {c | (v, c) ∈ G}
  have h1 : ∀ v ∈ Finset.range (D.filling.1 - 1), (D.filling.1 : ℝ≥0∞)⁻¹ * (((D.filling.1 - 1 : ℕ) : ℝ≥0∞)⁻¹ * tape (diskLoops F.2) {c | (v, c) ∈ G}) ≤
      seedsLaw (E v) := fun v hv => by
    rw [Finset.mem_range] at hv
    exact caller_one hD hl hs (by omega) (by omega) hr _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← measure_biUnion_finset (fun v _ v' _ hne => Set.disjoint_left.2 fun u h3 h4 => hne ?_) fun v _ => ev_meas _ _ _ _]
  · refine measure_mono (iUnion₂_subset fun v hv => ?_)
    rintro u ⟨⟨c, hc, h5⟩, h4, h3⟩
    rw [Finset.mem_range] at hv
    have h6 := fresh_target (m := m) hD (by omega) (by omega) b h3
    refine ⟨h4, v, c, hc, by omega, ?_, by rw [h6]; rfl, ?_⟩
    · rw [h6, ← List.getElem?_eq_getElem, h4]
    · rw [fresh_steps hD (by omega) (by omega) b h3, h4, h5]
  · have := fst_unique (by omega) (by omega) h3.2.2 h4.2.2
    omega

end CriticalFK.P2065
