import CriticalFK.P1166Plan
import CriticalFK.P1197
import CriticalFK.P1139Surround

/-! Sums over the walls of a system. On valid systems they only depend on the set of
walls which occur; a local observable, summed over a window on the event that a wall
surrounds the window, only depends on the walls in a finite disk. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1243
open S10 P203 P1084 P1166

/-- Sum over the occupied slots. -/
def cnt (S : WallSystem) (f : S10.Wall → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, if (S n).isSome then f (selectedWall S n) else 0

/-- Same walls in the disk of index `m`. -/
def Agree (m : ℕ) (S T : WallSystem) : Prop :=
  ∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((m : ℝ) + 1) → (Occurs S W ↔ Occurs T W)

theorem cnt_eq {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (f : S10.Wall → ℝ≥0∞) :
    cnt S f = ∑' W : S10.Wall, if Occurs S W then f W else 0 := by
  let e : {n : ℕ | (S n).isSome} → {W : S10.Wall | Occurs S W} := fun n =>
    ⟨selectedWall S n, n, occupied_selectedWall n.2⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have h1 : selectedWall S a = selectedWall S b := congrArg Subtype.val h
      exact Subtype.ext (hS.2.1 a b _ _ (occupied_selectedWall a.2) (occupied_selectedWall b.2)
        (congrArg Wall.loop h1))
    · rintro ⟨W, n, hn⟩
      refine ⟨⟨n, by simp [hn]⟩, Subtype.ext ?_⟩
      change selectedWall S n = W
      rw [selectedWall, hn, Option.getD_some]
  have h1 : cnt S f = ∑' n : {n : ℕ | (S n).isSome}, f (selectedWall S n) := by
    refine Eq.trans ?_ (tsum_subtype {n : ℕ | (S n).isSome} fun n => f (selectedWall S n)).symm
    refine tsum_congr fun n => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : (∑' W : {W : S10.Wall | Occurs S W}, f W) =
      ∑' W : S10.Wall, if Occurs S W then f W else 0 := by
    refine (tsum_subtype {W : S10.Wall | Occurs S W} f).trans (tsum_congr fun W => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  rw [h1, ← h2]
  exact (Equiv.ofBijective e he).tsum_eq fun W : {W : S10.Wall | Occurs S W} => f W

theorem cnt_congr {p : Bool} {m : ℕ} {S T : WallSystem} (hS : ValidSystem p S)
    (hT : ValidSystem p T) (h : Agree m S T) {f g : S10.Wall → ℝ≥0∞}
    (hf : ∀ W : S10.Wall, ¬ W.loop.trace ⊆ S43.disk ((m : ℝ) + 1) → f W = 0 ∧ g W = 0)
    (hfg : ∀ W, Occurs S W → f W = g W) : cnt S f = cnt T g := by
  rw [cnt_eq hS, cnt_eq hT]
  refine tsum_congr fun W => ?_
  by_cases hW : W.loop.trace ⊆ S43.disk ((m : ℝ) + 1)
  · by_cases ho : Occurs S W
    · rw [ite_eq_left ho, ite_eq_left ((h W hW).1 ho), hfg W ho]
    · rw [ite_eq_right ho, ite_eq_right (fun hn => ho ((h W hW).2 hn))]
  · rw [(hf W hW).1, (hf W hW).2]
    simp

theorem measurable_cnt {f : WallSystem × S10.Wall → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun S : WallSystem => cnt S fun W => f (S, W) :=
  Measurable.tsum fun n => Measurable.ite (measurableSet_wallSlot n)
    (hf.comp (measurable_id.prodMk (measurable_selectedWall n))) measurable_const

theorem cnt_add (S : WallSystem) (f g : S10.Wall → ℝ≥0∞) :
    cnt S (fun W => f W + g W) = cnt S f + cnt S g := by
  unfold cnt
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  split_ifs <;> simp

theorem cnt_mono (S : WallSystem) {f g : S10.Wall → ℝ≥0∞} (h : ∀ W, f W ≤ g W) :
    cnt S f ≤ cnt S g :=
  ENNReal.tsum_le_tsum fun n => by split_ifs; exacts [h _, le_rfl]

theorem cnt_ne_zero (S : WallSystem) (f : S10.Wall → ℝ≥0∞) :
    cnt S f ≠ 0 ↔ ∃ W, Occurs S W ∧ f W ≠ 0 := by
  unfold cnt
  rw [ne_eq, ENNReal.tsum_eq_zero, not_forall]
  constructor
  · rintro ⟨n, hn⟩
    split_ifs at hn with h
    · exact ⟨_, ⟨n, occupied_selectedWall h⟩, hn⟩
    · exact (hn rfl).elim
  · rintro ⟨W, ⟨n, hn⟩, hW⟩
    refine ⟨n, ?_⟩
    simpa [hn, selectedWall] using hW

theorem cnt_indicator (S : WallSystem) {B : Set S10.Wall} (hB : MeasurableSet B) :
    cnt S (B.indicator fun _ => 1) = wallCounting S B := by
  simp only [wallCounting, Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  split_ifs
  · rw [Measure.dirac_apply' _ hB]; rfl
  · rfl

/-- The Campbell formula for functions of the system and the wall. -/
theorem lintegral_campbell {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem))
    {f : WallSystem × S10.Wall → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x.1.2, x.2) ∂(Measure.sum fun n : ℕ => (P.restrict {x | (x.2 n).isSome}).map
      fun x => (x, selectedWall x.2 n)) = ∫⁻ x, cnt x.2 (fun W => f (x.2, W)) ∂P := by
  have hG : Measurable fun x : (X × WallSystem) × S10.Wall => f (x.1.2, x.2) :=
    hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hs (n : ℕ) : Measurable fun x : X × WallSystem =>
      if (x.2 n).isSome then f (x.2, selectedWall x.2 n) else 0 :=
    Measurable.ite (measurableSet_slot n) (hG.comp (measurable_slotGraph n)) measurable_const
  rw [lintegral_sum_measure]
  unfold cnt
  rw [lintegral_tsum fun n => (hs n).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hG (measurable_slotGraph n), ← lintegral_indicator (measurableSet_slot n)]
  refine lintegral_congr fun x => ?_
  simp only [indicator_apply, mem_ofPred_eq]

theorem multiplicity_eq {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (V : ST3.NonconstantLoop) : (unmarked S).multiplicity V =
      if ∃ W, Occurs S W ∧ W.loop = V.val then 1 else 0 := by
  have h := valid_enumerates_unmarked hS V
  apply ENat.natCast_inj.mp
  rw [h]
  split_ifs with hex
  · obtain ⟨W, ⟨n, hn⟩, hW⟩ := hex
    have hs : {j | ∃ U, S j = some U ∧ U.loop = V.val} = {n} := by
      ext j
      refine ⟨fun ⟨U, hj, hU⟩ => hS.2.1 j n U W hj hn (hU.trans hW.symm), fun hj => ?_⟩
      have hj' : j = n := hj
      exact ⟨W, hj' ▸ hn, hW⟩
    rw [hs, encard_singleton, Nat.cast_one]
  · have hs : {j | ∃ U, S j = some U ∧ U.loop = V.val} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun j ⟨U, hj, hU⟩ => hex ⟨U, ⟨j, hj⟩, hU⟩
    rw [hs, encard_empty, Nat.cast_zero]

theorem unmarked_simple {p : Bool} {S : WallSystem} (hS : ValidSystem p S) :
    (unmarked S).IsSimpleDisjoint := by
  have key (i : ST3.Occurrence (unmarked S)) :
      i.val.2 = 0 ∧ ∃ W, Occurs S W ∧ W.loop = i.val.1.val := by
    have h := i.property
    rw [multiplicity_eq hS] at h
    split_ifs at h with hex
    · exact ⟨by omega, hex⟩
    · exact absurd h (Nat.not_lt_zero _)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨-, W, hW, he⟩ := key i
    change i.val.1.val.IsSimple
    rw [← he]
    exact (hS.1 W hW).1.1
  · obtain ⟨hi, W, hW, he⟩ := key i
    obtain ⟨hj, U, hU, hf⟩ := key j
    change Disjoint i.val.1.val.trace j.val.1.val.trace
    rw [← he, ← hf]
    refine hS.2.2.2 W U hW hU fun hWU => hij ?_
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (hi.trans hj.symm))
    rw [← he, ← hf, hWU]

/-- `LocalObservable` with values in any type. -/
def LocalObs {β : Type} (n : ℕ) (D : ST3.LoopCollection × S10.Wall → β) : Prop :=
  ∀ (m : ℕ) (Γ Δ : ST3.LoopCollection), n ≤ m → Γ.IsSimpleDisjoint → Δ.IsSimpleDisjoint →
    (∀ V : ST3.NonconstantLoop, V.val.trace ⊆ S43.disk ((m : ℝ) + 1) →
      Γ.multiplicity V = Δ.multiplicity V) →
    (∃ V : ST3.NonconstantLoop, Γ.multiplicity V ≠ 0 ∧ V.val.trace ⊆ S43.disk ((m : ℝ) + 1) ∧
      S43.disk ((n : ℝ) + 1) ⊆ offRegion V.val pole) →
    ∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → D (Γ, W) = D (Δ, W)

theorem LocalObs.comp {β γ : Type} {n : ℕ} {D : ST3.LoopCollection × S10.Wall → β}
    (h : LocalObs n D) (F : β → γ) : LocalObs n fun x => F (D x) :=
  fun m Γ Δ h1 h2 h3 h4 h5 W hW => congrArg F (h m Γ Δ h1 h2 h3 h4 h5 W hW)

/-- The walls in the disk of index `m` around the disk of index `n`. -/
def ring (n m : ℕ) : Set S10.Wall :=
  P1139.around ((n : ℝ) + 1) ∩ {W | W.loop.trace ⊆ S43.disk ((m : ℝ) + 1)}

theorem isOpen_disk (r : ℝ) : IsOpen (S43.disk r) :=
  OnePoint.isOpen_image_coe.2 Metric.isOpen_ball

theorem pole_notMem_disk (r : ℝ) : pole ∉ S43.disk r := by
  rintro ⟨w, _, hw⟩
  exact OnePoint.coe_ne_infty w hw

theorem measurableSet_ring (n m : ℕ) : MeasurableSet (ring n m) :=
  (P1139.measurableSet_around _).inter (measurableSet_wallTrace_subset_open (isOpen_disk _))

theorem ring_off {n m : ℕ} {W : S10.Wall} (hv : W.Valid) (hW : W ∈ ring n m) :
    S43.disk ((n : ℝ) + 1) ⊆ offRegion W.loop pole := by
  obtain ⟨⟨t, ht, hp⟩, htr⟩ := hW
  have h1 : pole ∈ W.side t.opp := by
    rcases P1087.univ_of_side hv t pole with h | h | h
    · exact (hp h).elim
    · exact h
    · exact (pole_notMem_disk _ (htr h)).elim
  rw [← (inner_side hv h1).2]
  rintro _ ⟨z, hz, rfl⟩
  have h2 := ht (Metric.ball_subset_closedBall hz)
  rw [P202.sw_eq hv, P206.points_side] at h2
  exact h2

/-- The local lower approximation of the sum of `g` over the window `B`. -/
def low (n m : ℕ) (B : Set S10.Wall) (g : ST3.LoopCollection × S10.Wall → ℝ≥0∞)
    (S : WallSystem) : ℝ≥0∞ :=
  if cnt S ((ring n m).indicator fun _ => 1) = 0 then 0
  else cnt S (B.indicator fun W => g (unmarked S, W))

theorem measurable_obs {B : Set S10.Wall} (hB : MeasurableSet B)
    {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : WallSystem × S10.Wall => B.indicator (fun W => g (unmarked x.1, W)) x.2 := by
  have h : Measurable fun x : WallSystem × S10.Wall => g (unmarked x.1, x.2) :=
    hg.comp ((measurable_unmarked.comp measurable_fst).prodMk measurable_snd)
  exact h.indicator (hB.preimage measurable_snd)

theorem measurable_low (n m : ℕ) {B : Set S10.Wall} (hB : MeasurableSet B)
    {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞} (hg : Measurable g) :
    Measurable (low n m B g) := by
  have h1 : Measurable fun S : WallSystem => cnt S ((ring n m).indicator fun _ => 1) :=
    measurable_cnt (f := fun x => (ring n m).indicator (fun _ => 1) x.2)
      ((measurable_const.indicator (measurableSet_ring n m)).comp measurable_snd)
  exact Measurable.ite (h1 (measurableSet_singleton 0)) measurable_const
    (measurable_cnt (measurable_obs hB hg))

theorem low_le (n m : ℕ) (B : Set S10.Wall) (g : ST3.LoopCollection × S10.Wall → ℝ≥0∞)
    (S : WallSystem) : low n m B g S ≤ cnt S (B.indicator fun W => g (unmarked S, W)) := by
  unfold low
  split_ifs
  exacts [zero_le, le_rfl]

/-- The approximation only reads the walls in the disk of index `m`. -/
theorem low_congr {p : Bool} {n m : ℕ} (hnm : n ≤ m) {B : Set S10.Wall}
    (hB : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞} (hg : LocalObs n g) {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem p T) (h : Agree m S T) :
    low n m B g S = low n m B g T := by
  have h1 : cnt S ((ring n m).indicator fun _ => 1) = cnt T ((ring n m).indicator fun _ => 1) :=
    cnt_congr hS hT h (fun W hW => by
      rw [indicator_of_notMem fun hr => hW hr.2]; exact ⟨rfl, rfl⟩) fun _ _ => rfl
  unfold low
  rw [← h1]
  split_ifs with h0
  · rfl
  obtain ⟨V, hV, hr⟩ := (cnt_ne_zero S _).1 h0
  have hr : V ∈ ring n m := by
    by_contra hn
    exact hr (indicator_of_notMem hn _)
  have hout (Γ : ST3.LoopCollection) (W : S10.Wall)
      (hW : ¬ W.loop.trace ⊆ S43.disk ((m : ℝ) + 1)) : B.indicator (fun W => g (Γ, W)) W = 0 :=
    indicator_of_notMem (fun hWB => hW ((hB W hWB).trans (disk_mono hnm))) _
  refine cnt_congr hS hT h (fun W hW => ⟨hout _ W hW, hout _ W hW⟩) fun W _ => ?_
  by_cases hWB : W ∈ B
  · rw [indicator_of_mem hWB, indicator_of_mem hWB]
    refine hg m _ _ hnm (unmarked_simple hS) (unmarked_simple hT) (fun U hU => ?_) ?_ W (hB W hWB)
    · rw [multiplicity_eq hS, multiplicity_eq hT]
      have : (∃ W, Occurs S W ∧ W.loop = U.val) ↔ ∃ W, Occurs T W ∧ W.loop = U.val :=
        exists_congr fun W => and_congr_left fun he => h W (he ▸ hU)
      simp only [this]
    · refine ⟨⟨V.loop, P38.simple_loop_positive_diameter (hS.1 V hV).1.1⟩, ?_, hr.2,
        ring_off (hS.1 V hV).1 hr⟩
      rw [multiplicity_eq hS, ite_eq_left ⟨V, hV, rfl⟩]
      exact one_ne_zero
  · rw [indicator_of_notMem hWB, indicator_of_notMem hWB]

/-- With a surrounding wall the approximation is exact from some index on. -/
theorem low_eventually {n : ℕ} {S : WallSystem} (hv : ∀ W, Occurs S W → W.Valid)
    (hav : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    (he : ∃ W s, Occurs S W ∧ pole ∉ W.side s ∧ S43.disk (((n + 1 : ℕ) : ℝ) + 1) ⊆ W.side s)
    (B : Set S10.Wall) (g : ST3.LoopCollection × S10.Wall → ℝ≥0∞) :
    ∀ᶠ m in atTop, low n m B g S = cnt S (B.indicator fun W => g (unmarked S, W)) := by
  obtain ⟨W, s, hW, hp, hs⟩ := he
  have hc : IsCompact W.loop.trace := P170.trace_isCompact W.loop
  obtain ⟨R, hR⟩ := ((OnePoint.isClosed_iff_of_notMem (hav W hW)).1 hc.isClosed).2.isBounded.subset_ball 0
  obtain ⟨M, hM⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop M] with m hm
  unfold low
  refine ite_eq_right ((cnt_ne_zero S _).2 ⟨W, hW, ?_⟩)
  have hr : W ∈ ring n m := by
    refine ⟨⟨s, fun z hz => ?_, hp⟩, fun y hy => ?_⟩
    · rw [P202.sw_eq (hv W hW), P206.points_side]
      refine hs (mem_image_of_mem _ ?_)
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      push_cast
      linarith
    · induction y using OnePoint.rec with
      | infty => exact (hav W hW hy).elim
      | coe z =>
        have h1 : (M : ℝ) ≤ m := by exact_mod_cast hm
        exact ⟨z, Metric.ball_subset_ball (by linarith) (hR hy), rfl⟩
  rw [indicator_of_mem hr]
  exact one_ne_zero

end CriticalFK.P1243
