import CriticalFK.P493Plan

/-! Gap 2 of the plan P493: child frames for all matched jumps at once. For each jump a sequence of frames is
chosen by itself; a step used by several jumps goes to the least of them. For each jump this is eventually the
jump itself, because distinct jumps eventually have distinct steps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P712
open S48 P493

theorem area_mono {D : S08.Filling} {F : Frame D} {y : LoopDisk} {R : Set ℂ} {ε η : ℝ}
    (h : AreaNear ε R F y) (he : ε ≤ η) : AreaNear η R F y := fun S hS =>
  (measure_mono (sdiff_subset_sdiff_right (Metric.thickening_mono he _))).trans <| (h S hS).trans <|
    add_le_add (measure_mono (Metric.thickening_mono he _)) (ENNReal.ofReal_le_ofReal he)

/-- The test of one frame: space with the family `K`, and the area if `A` holds. -/
def Test (K : Set (Set ℂ)) (A : Prop) (y : LoopDisk) (ε : ℝ) {D : S08.Filling} (F : Frame D) : Prop :=
  SpatialNear ε K F y ∧ (A → AreaNear ε ∅ F y)

theorem Test.mono {K : Set (Set ℂ)} {A : Prop} {y : LoopDisk} {ε η : ℝ} {D : S08.Filling} {F : Frame D}
    (h : Test K A y ε F) (he : ε ≤ η) : Test K A y η F :=
  ⟨spatial_mono h.1 he, fun hA => area_mono (h.2 hA) he⟩

theorem default_frame (hCap : CapSphere) (D : S08.Filling) (hp : 0 < D.1) : Nonempty (Frame D) := by
  obtain ⟨J, hJ⟩ := (hCap D hp).1
  obtain ⟨F, -, -⟩ := ((hCap D hp).2 J hJ).2.2.2
  exact ⟨F⟩

theorem child_filling {L : LevelData} {i n : ℕ} {P : Piece (L.x n).1}
    (h : (L.pieces n)[L.step i n]? = some P) : (L.child i n).1 = P.filling := by
  simp [LevelData.child, kid, h]

/-- Frames for the pieces of one jump, good for every `ε`. -/
theorem one_jump (hCap : CapSphere) (L : LevelData) (i : ℕ) (K : Set (Set ℂ)) (A : Prop) (y : LoopDisk)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ F : Frame (L.child i n).1, Test K A y ε F) :
    ∃ a : ∀ n, ∀ P, (L.pieces n)[L.step i n]? = some P → 0 < P.filling.1 → Frame P.filling,
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ P h hp, Test K A y ε (a n P h hp) := by
  have htest (m : ℕ) : ∀ᶠ n in atTop,
      ∃ a : ∀ P, (L.pieces n)[L.step i n]? = some P → 0 < P.filling.1 → Frame P.filling,
        ∀ j ≤ m, ∀ P h hp, Test K A y (1 / ((j : ℝ) + 1)) (a P h hp) := by
    filter_upwards [h (1 / ((m : ℝ) + 1)) (by positivity)] with n hn
    have hex : ∀ P, (L.pieces n)[L.step i n]? = some P → 0 < P.filling.1 →
        ∃ F : Frame P.filling, Test K A y (1 / ((m : ℝ) + 1)) F := by
      intro P hP _
      rw [← child_filling hP]
      exact hn
    choose a ha using hex
    exact ⟨a, fun j hj P hP hp => (ha P hP hp).mono
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1))⟩
  obtain ⟨a, ha⟩ := diagonal_choice
    (A := fun n => ∀ P, (L.pieces n)[L.step i n]? = some P → 0 < P.filling.1 → Frame P.filling)
    (fun n P _ hp => (default_frame hCap P.filling hp).some)
    (fun j n a => ∀ P h hp, Test K A y (1 / ((j : ℝ) + 1)) (a P h hp)) htest
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (ha m).mono fun n hn P hP hp => (hn P hP hp).mono hm.le

/-- Frames chosen for each jump by itself fit together. -/
theorem all_jumps (hCap : CapSphere) (L : LevelData) (S : ℕ → Prop)
    (hne : ∀ i l, S i → S l → i ≠ l → ∀ᶠ n in atTop, L.step i n ≠ L.step l n)
    (K : ℕ → Set (Set ℂ)) (A : ℕ → Prop) (y : ℕ → LoopDisk)
    (h : ∀ i, S i → ∀ ε > 0, ∀ᶠ n in atTop, ∃ F : Frame (L.child i n).1, Test (K i) (A i) (y i) ε F) :
    ∃ F : ChildFrames L, ∀ i, S i → ∀ ε > 0, ∀ᶠ n in atTop, ∀ P
      (h : (L.pieces n)[L.step i n]? = some P) (hp : 0 < P.filling.1),
        Test (K i) (A i) (y i) ε (F n _ P h hp) := by
  have h1 : ∀ i, ∃ a : ∀ n, ∀ P, (L.pieces n)[L.step i n]? = some P → 0 < P.filling.1 → Frame P.filling,
      S i → ∀ ε > 0, ∀ᶠ n in atTop, ∀ P h hp, Test (K i) (A i) (y i) ε (a n P h hp) := by
    intro i
    by_cases hi : S i
    · obtain ⟨a, ha⟩ := one_jump hCap L i (K i) (A i) (y i) (h i hi)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨fun n P _ hp => (default_frame hCap P.filling hp).some, fun hi' => (hi hi').elim⟩
  choose a ha using h1
  let F : ChildFrames L := fun n k P hP hp =>
    if H : ∃ i, S i ∧ L.step i n = k then
      a (Nat.find H) n P (by rw [(Nat.find_spec H).2]; exact hP) hp
    else (default_frame hCap P.filling hp).some
  refine ⟨F, fun i hi ε hε => ?_⟩
  have hless : ∀ᶠ n in atTop, ∀ l ∈ Finset.range i, S l → L.step l n ≠ L.step i n := by
    rw [Filter.eventually_all_finset]
    intro l hl
    by_cases hS : S l
    · exact (hne l i hS hi (Finset.mem_range.1 hl).ne).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hS h).elim
  filter_upwards [hless, ha i hi ε hε] with n hn hgood
  intro P hP hp
  have H : ∃ l, S l ∧ L.step l n = L.step i n := ⟨i, hi, rfl⟩
  have hfind : Nat.find H = i := by
    refine le_antisymm (Nat.find_min' H ⟨hi, rfl⟩) (not_lt.1 fun hlt => ?_)
    exact hn _ (Finset.mem_range.2 hlt) (Nat.find_spec H).1 (Nat.find_spec H).2
  have key : ∀ l (hl : l = i) (h' : (L.pieces n)[L.step l n]? = some P),
      Test (K i) (A i) (y i) ε (a l n P h' hp) := by
    rintro l rfl h'
    exact hgood P h' hp
  simp only [F, dite_eq_left H]
  exact key _ hfind _

theorem child_perimeter_atTop {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
    (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    Tendsto (fun n => (L.child j n).1.1) atTop atTop := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hj
  have hsize : Tendsto (fun n => (L.size n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL.1
  have hmul := (level_child_ratio hL hc).pos_mul_atTop (piece_perimeter_pos hL.2.2.2.1 hc) hsize
  refine tendsto_natCast_atTop_iff.1 (hmul.congr' ?_)
  filter_upwards [hL.1.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

theorem Gap2_of : CriticalFK.P493.Gap2 := by
  intro hCap hU Ω _ T ω L j hL hj hres hpinch
  obtain ⟨F, hF⟩ := all_jumps hCap L (fun i => (T.piece ω i).isSome)
    (fun i l hi hl hne => level_step_distinct hL hi hl hne)
    (fun i => if i = j then {Metric.closedBall 0 1} else ∅) (fun i => i ≠ j)
    (fun i => T.disk (T.shift i ω)) (by
      intro i hi ε hε
      by_cases hij : i = j
      · subst i
        filter_upwards [unpinched_spatial_eventually hCap hU (fun n => (L.child j n).1) _
          (hL.2.2.2.2.1 j) (child_perimeter_atTop hL hj) hpinch ε hε] with n hn
        obtain ⟨F, hF⟩ := hn
        exact ⟨F, by simpa using hF, fun h => (h rfl).elim⟩
      · filter_upwards [hres i hi hij ε hε] with n hn
        obtain ⟨F, hs, ha, -⟩ := hn
        exact ⟨F, by simpa [hij] using hs, fun _ => ha⟩)
  refine ⟨F, ⟨?_, fun i hi ε hε => (hF i hi ε hε).mono fun n hn P hP hp => (hn P hP hp).1⟩, ?_⟩
  · intro i C hC
    dsimp only at hC
    split_ifs at hC
    · rw [mem_singleton_iff.1 hC]
    · exact hC.elim
  · intro i hi hij
    exact ⟨near_area_tendsto fun ε hε => (hres i hi hij ε hε).mono fun n hn => fullNear_near hn,
      fun ε hε => (hF i hi ε hε).mono fun n hn P hP hp => (hn P hP hp).2 hij⟩

#print axioms Gap2_of
end CriticalFK.P712
