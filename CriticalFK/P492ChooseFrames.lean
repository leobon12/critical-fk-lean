import CriticalFK.P492Steps
import CriticalFK.P492NearMono

/-! One choice of child frames works at every precision and for every
numbered limit jump. Unmatched positive children use `CapSphere`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48

theorem choose_diagonal {A : ℕ → Type*} (a₀ : ∀ n, A n)
    {P : (q n : ℕ) → A n → Prop}
    (h : ∀ q, ∀ᶠ n in atTop, ∃ a, P q n a) :
    ∃ (a : ∀ n, A n) (q : ℕ → ℕ), Tendsto q atTop atTop ∧
      ∀ᶠ n in atTop, P (q n) n (a n) := by
  let q n := Nat.findGreatest (fun k => ∃ a, P k n a) n
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [h k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  let a n := if hh : ∃ a, P (q n) n a then hh.choose else a₀ n
  refine ⟨a, q, hq, (h 0).mono fun n hn => ?_⟩
  have hh : ∃ a, P (q n) n a := Nat.findGreatest_spec (P := fun k => ∃ a, P k n a) (Nat.zero_le n) hn
  dsimp [a]
  rw [dif_pos hh]
  exact hh.choose_spec

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem choose_childFrames (hcap : S48.CapSphere) (hL : Level T ω L) (d : ℕ)
    (hG : ∀ j, Her T d (T.shift j ω))
    (hn : ∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop,
      Near T d ε (L.child j n) (T.shift j ω)) :
    ∃ F : ChildFrames L,
      KidsNear T ω L F (fun j => cells T d (T.shift j ω)) ∧
      ∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
          TreeNear T ε d (P.filling, childTape (L.x n).2 (L.step j n))
            (fun a => (F n _ P h hp).place '' dartCell (F n _ P h hp).cap a)
              (T.shift j ω) id := by
  let F₀ : ChildFrames L := Classical.choice (childFrames_nonempty hcap L)
  let A n := ∀ (i : ℕ) (P : Piece (L.x n).1), (L.pieces n)[i]? = some P →
    0 < P.filling.1 → Frame P.filling
  let Body (ε : ℝ) (j n : ℕ) (P : Piece (L.x n).1) (F : Frame P.filling) :=
    SpatialNear ε (cells T d (T.shift j ω)) F (T.disk (T.shift j ω)) ∧
      TreeNear T ε d (P.filling, childTape (L.x n).2 (L.step j n))
        (fun a => F.place '' dartCell F.cap a) (T.shift j ω) id
  let Good (q n : ℕ) (F : A n) := ∀ j, j ≤ q → (T.piece ω j).isSome →
    ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      Body (1 / ((q : ℝ) + 1)) j n P (F _ P h hp)
  have hg (q : ℕ) : ∀ᶠ n in atTop, ∃ F : A n, Good q n F := by
    have hf : {j | j ≤ q ∧ (T.piece ω j).isSome}.Finite :=
      (finite_Iic q).subset fun j hj => hj.1
    filter_upwards [hf.eventually_all.2 (fun j hj => hn j hj.2 _ Nat.one_div_pos_of_nat),
      level_finite_inj hL q] with n hnear hinj
    have hex (i : ℕ) (P : Piece (L.x n).1) (hi : (L.pieces n)[i]? = some P)
        (hp : 0 < P.filling.1) : ∃ F : Frame P.filling,
        ∀ j, j ≤ q → (T.piece ω j).isSome → L.step j n = i →
          Body (1 / ((q : ℝ) + 1)) j n P F := by
      by_cases hh : ∃ j, j ≤ q ∧ (T.piece ω j).isSome ∧ L.step j n = i
      · obtain ⟨j, hj, hjp, hji⟩ := hh
        have hni := hnear j ⟨hj, hjp⟩
        rw [LevelData.child, kid, hji, hi] at hni
        simp only [Option.map_some, Option.getD_some] at hni
        obtain ⟨F, hs, ht⟩ := hni
        refine ⟨F, fun j' hj' hjp' hji' => ?_⟩
        have he : j' = j := hinj ⟨hj', hjp'⟩ ⟨hj, hjp⟩ (hji'.trans hji.symm)
        subst j'
        dsimp [Body]
        refine ⟨hs, ?_⟩
        rw [hji]
        exact ht
      · exact ⟨F₀ n i P hi hp, fun j hj hjp hji => (hh ⟨j, hj, hjp, hji⟩).elim⟩
    choose F hF using hex
    exact ⟨F, fun j hj hjp P h hp => hF _ P h hp j hj hjp rfl⟩
  obtain ⟨F, q, hq, hF⟩ := choose_diagonal F₀ hg
  have he : Tendsto (fun n => 1 / ((q n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  have hall (j : ℕ) (hj : (T.piece ω j).isSome) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
        Body ε j n P (F n _ P h hp) := by
    filter_upwards [hF, hq.eventually (eventually_ge_atTop j), he.eventually_lt_const hε]
      with n hfn hqn hen P h hp
    have hb := hfn j hqn hj P h hp
    exact ⟨spatialNear_mono hen.le hb.1, treeNear_mono hen.le (hG j) hb.2⟩
  exact ⟨F, ⟨fun j => cells_subset (hG j),
    fun j hj ε hε => (hall j hj ε hε).mono fun n hn P h hp => (hn P h hp).1⟩,
    fun j hj ε hε => (hall j hj ε hε).mono fun n hn P h hp => (hn P h hp).2⟩

#print axioms choose_childFrames
end CriticalFK.P492
