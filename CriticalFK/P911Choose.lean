import CriticalFK.P492ChooseFrames

/-! P911: one choice of child frames for a predicate at finitely many ranks, at every precision. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P911
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem choose_kids (hcap : S48.CapSphere) (hL : Level T ω L) {s : ℕ → ℕ} (hs : Function.Injective s)
    (hsome : ∀ i, (T.piece ω (s i)).isSome) {Q : ℝ → (i n : ℕ) → (P : Piece (L.x n).1) → Frame P.filling → Prop}
    (mono : ∀ {ε δ i n P F}, 0 < ε → ε ≤ δ → Q ε i n P F → Q δ i n P F)
    (h : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ∀ P, (L.pieces n)[L.step (s i) n]? = some P → 0 < P.filling.1 → ∃ F, Q ε i n P F) :
    ∃ F : ChildFrames L, ∀ i, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ P (hP : (L.pieces n)[L.step (s i) n]? = some P) (hp : 0 < P.filling.1), Q ε i n P (F n _ P hP hp) := by
  let F₀ : ChildFrames L := Classical.choice (P492.childFrames_nonempty hcap L)
  let A n := ∀ (i : ℕ) (P : Piece (L.x n).1), (L.pieces n)[i]? = some P → 0 < P.filling.1 → Frame P.filling
  let Good (q n : ℕ) (F : A n) := ∀ i, i ≤ q → ∀ P (hP : (L.pieces n)[L.step (s i) n]? = some P) (hp : 0 < P.filling.1),
    Q (1 / ((q : ℝ) + 1)) i n P (F _ P hP hp)
  have hg (q : ℕ) : ∀ᶠ n in atTop, ∃ F : A n, Good q n F := by
    have h1 : ∀ᶠ n in atTop, ∀ i ∈ Iic q, ∀ i' ∈ Iic q, i ≠ i' → L.step (s i) n ≠ L.step (s i') n :=
      (finite_Iic q).eventually_all.2 fun i _ => (finite_Iic q).eventually_all.2 fun i' _ => by
        by_cases hi : i = i'
        · exact Eventually.of_forall fun _ hn => (hn hi).elim
        · exact (P492.level_steps_ne hL (hs.ne hi) (hsome i) (hsome i')).mono fun _ hn _ => hn
    filter_upwards [(finite_Iic q).eventually_all.2 fun i _ => h i _ (Nat.one_div_pos_of_nat (n := q)), h1] with n hnear hinj
    have hex (m : ℕ) (P : Piece (L.x n).1) (hm : (L.pieces n)[m]? = some P) (hp : 0 < P.filling.1) : ∃ F : Frame P.filling,
        ∀ i, i ≤ q → L.step (s i) n = m → Q (1 / ((q : ℝ) + 1)) i n P F := by
      by_cases hh : ∃ i, i ≤ q ∧ L.step (s i) n = m
      · obtain ⟨i, hi, him⟩ := hh
        obtain ⟨F, hF⟩ := hnear i hi P (him ▸ hm) hp
        refine ⟨F, fun i' hi' him' => ?_⟩
        have he : i' = i := by
          by_contra hne
          exact hinj i' hi' i hi hne (him'.trans him.symm)
        exact he ▸ hF
      · exact ⟨F₀ n m P hm hp, fun i hi him => (hh ⟨i, hi, him⟩).elim⟩
    choose F hF using hex
    exact ⟨F, fun i hi P hP hp => hF _ P hP hp i hi rfl⟩
  obtain ⟨F, q, hq, hF⟩ := P492.choose_diagonal F₀ hg
  have he : Tendsto (fun n => 1 / ((q n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  refine ⟨F, fun i ε hε => ?_⟩
  filter_upwards [hF, hq.eventually (eventually_ge_atTop i), he.eventually_lt_const hε] with n hfn hqn hen P hP hp
  exact mono Nat.one_div_pos_of_nat hen.le (hfn i hqn P hP hp)

#print axioms choose_kids
end CriticalFK.P911
