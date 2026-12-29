import CriticalFK.P290Match

/-! P290, 26: along one good sample the Laplace functionals of the lists of pieces converge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per)
open MoT.S13V (PieceOn sumOf)

variable {γ : ℕ → ℝ} {M : ∀ n, NSet (γ n)} {M₂ : NSet 2} {p : ℕ → Cut} {p₀ : Cut}

theorem le_wt (z : ℝ≥0∞) : z ≤ wt z := self_le_add_left _ _

theorem per_ge (γ : ℝ) (t : Side) (h : HField) : len γ t h ≤ per γ h := by
  cases t
  · exact self_le_add_right _ _
  · exact self_le_add_left _ _

/-- Small perimeters: the sum is small. -/
theorem small_wt {c : ℝ} (hc : 0 < c) {z : ℝ≥0∞} (hz : z ≤ ENNReal.ofReal c) : z ≤ ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * wt z := by
  have hz' : z ≠ ⊤ := (hz.trans_lt ENNReal.ofReal_lt_top).ne
  calc z = z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * wt z := by
        refine mul_le_mul' ?_ (self_le_add_right _ _)
        rw [← ENNReal.ofReal_rpow_of_pos hc]
        exact ENNReal.rpow_le_rpow hz (by norm_num)

/-- One sample with the lists of one side. -/
structure Lists (γ : ℕ → ℝ) (p : ℕ → Cut) (p₀ : Cut) (s : Side) (d : ℕ → CutData) (d₀ : CutData) : Prop where
  of : ∀ n, LOf (γ n) s (p n) (d n)
  of₀ : LOf 2 s p₀ d₀

variable {s : Side} {d : ℕ → CutData} {d₀ : CutData}

/-- The entry `j` of the limit list has an entry in the lists for large `n`. -/
structure Track (γ : ℕ → ℝ) (p₀ : Cut) (s : Side) (d : ℕ → CutData) (d₀ : CutData) (ix : ℕ → ℕ → ℕ) : Prop where
  mem : ∀ j ∈ P290.occ d₀.out, ∀ᶠ n in atTop, ix n j ∈ P290.occ (d n).out
  inj : ∀ j ∈ P290.occ d₀.out, ∀ k ∈ P290.occ d₀.out, j ≠ k → ∀ᶠ n in atTop, ix n j ≠ ix n k
  ord : ∀ j ∈ P290.occ d₀.out, ∀ k ∈ P290.occ d₀.out, ∀ᶠ n in atTop, (lab d₀.out j < lab d₀.out k ↔ lab (d n).out (ix n j) < lab (d n).out (ix n k))
  state : ∀ j ∈ P290.occ d₀.out, Tendsto (fun n => state (γ n) (fieldAt (d n).out (ix n j))) atTop (𝓝 (S41.state 2 (fieldAt d₀.out j)))
  len : ∀ j ∈ P290.occ d₀.out, ∀ t, Tendsto (fun n => len (γ n) t (fieldAt (d n).out (ix n j))) atTop (𝓝 (S41.len 2 t (fieldAt d₀.out j)))

theorem exists_track (S : Smpl γ M M₂ p p₀) (L : Lists γ p p₀ s d d₀) : ∃ ix, Track γ p₀ s d d₀ ix := by
  have h1 : ∀ j, ∃ (q₁ : Piece) (Q : ℕ → Piece), j ∈ occ d₀.out → PieceOn p₀.2 s q₁ ∧ q₁.U = (d₀.piece j).U ∧ fd 2 p₀.1 q₁ ∈ M₂.N ∧ Close γ p p₀ s q₁ Q := fun j => by
    by_cases hj : j ∈ occ d₀.out
    · obtain ⟨q₁, Q, h⟩ := S.one (L.of₀.entry hj).1
      exact ⟨q₁, Q, fun _ => h⟩
    · exact ⟨default, fun _ => default, fun h => absurd h hj⟩
  choose q Q hq using h1
  let ix : ℕ → ℕ → ℕ := fun n j => if h : ∃ i ∈ occ (d n).out, ((d n).piece i).U = (Q j n).U then h.choose else 0
  have hix : ∀ j ∈ occ d₀.out, ∀ᶠ n in atTop, PieceOn (p n).2 s (Q j n) ∧ ix n j ∈ occ (d n).out ∧ ((d n).piece (ix n j)).U = (Q j n).U := fun j hj => by
    filter_upwards [(hq j hj).2.2.2.piece] with n hn
    have h := (L.of n).all hn
    refine ⟨hn, ?_⟩
    show (if h : ∃ i ∈ occ (d n).out, ((d n).piece i).U = (Q j n).U then h.choose else 0) ∈ _ ∧ ((d n).piece (if h : ∃ i ∈ occ (d n).out, ((d n).piece i).U = (Q j n).U then h.choose else 0)).U = _
    rw [dite_eq_left h]; exact h.choose_spec
  have hU : ∀ j ∈ occ d₀.out, ∀ k ∈ occ d₀.out, j ≠ k → (q j).U ≠ (q k).U := fun j hj k hk hjk h =>
    hjk (L.of₀.inj hj hk ((hq j hj).2.1.symm.trans (h.trans (hq k hk).2.1)))
  have fst : ∀ {γ : ℝ} {M : NSet γ} {c : Curve} (_ : Good c) {h : HField} {q q' : Piece}, PieceOn c s q → PieceOn c s q' → q.U = q'.U → fd γ h q' ∈ M.N →
      state γ (fd γ h q) = state γ (fd γ h q') ∧ ∀ t, len γ t (fd γ h q) = len γ t (fd γ h q') := fun {γ M c} hc {h q q'} h1 h2 h3 h4 => by
    obtain ⟨a, ha, -, e⟩ := dom_dil hc h1 h2 h3
    have g := M.reg _ h4
    rw [e]
    exact ⟨g.state_dil M.le ha, fun t => len_dil g.1 ha t⟩
  have e₀ : ∀ j ∈ occ d₀.out, state 2 (fieldAt d₀.out j) = state 2 (fd 2 p₀.1 (q j)) ∧ ∀ t, len 2 t (fieldAt d₀.out j) = len 2 t (fd 2 p₀.1 (q j)) := fun j hj => by
    obtain ⟨a, b, -⟩ := L.of₀.entry hj
    rw [b]; exact fst (M := M₂) S.good₀ a (hq j hj).1 (hq j hj).2.1.symm (hq j hj).2.2.1
  have e₁ : ∀ j ∈ occ d₀.out, ∀ᶠ n in atTop, state (γ n) (fieldAt (d n).out (ix n j)) = state (γ n) (fd (γ n) (p n).1 (Q j n)) ∧
      ∀ t, len (γ n) t (fieldAt (d n).out (ix n j)) = len (γ n) t (fd (γ n) (p n).1 (Q j n)) := fun j hj => by
    filter_upwards [hix j hj] with n hn
    obtain ⟨a, b, -⟩ := (L.of n).entry hn.2.1
    rw [b]; exact fst (M := M n) (S.out n).good a hn.1 hn.2.2 (S.inN n s _ hn.1)
  refine ⟨ix, fun j hj => (hix j hj).mono fun n hn => hn.2.1, fun j hj k hk hjk => ?_, fun j hj k hk => ?_, fun j hj => ?_, fun j hj t => ?_⟩
  · filter_upwards [hix j hj, hix k hk, (hq j hj).2.2.2.ne S (hq j hj).1 (hq k hk).1 (hq k hk).2.2.2 (hU j hj k hk hjk)] with n a b c e
    exact c (by rw [← a.2.2, ← b.2.2, e])
  · by_cases hjk : j = k
    · subst hjk; exact Eventually.of_forall fun n => iff_of_false (lt_irrefl _) (lt_irrefl _)
    have ta : ∀ {c : Curve} (_ : Good c) {q q' : Piece}, PieceOn c s q → PieceOn c s q' → q.U = q'.U → q.a .left = q'.a .left := fun {c} hc {q q'} h1 h2 h3 => by
      obtain ⟨-, -, -, -, -, h5, -⟩ := S13C0.determined (goodWalls_of hc (sideOf s)) h1 h2 h3 pole_half
      rw [h5]
    filter_upwards [hix j hj, hix k hk, (hq j hj).2.2.2.ord S (hq j hj).1 (hq k hk).1 (hq k hk).2.2.2 (hU j hj k hk hjk)] with n a b c
    rw [L.of₀.ord hj hk, (L.of n).ord a.2.1 b.2.1, ta S.good₀ (L.of₀.entry hj).1 (hq j hj).1 (hq j hj).2.1.symm, ta S.good₀ (L.of₀.entry hk).1 (hq k hk).1 (hq k hk).2.1.symm,
      ta (S.out n).good ((L.of n).entry a.2.1).1 a.1 a.2.2, ta (S.out n).good ((L.of n).entry b.2.1).1 b.1 b.2.2, c]
  · rw [(e₀ j hj).1]
    exact (hq j hj).2.2.2.state.congr' ((e₁ j hj).mono fun n hn => hn.1.symm)
  · rw [(e₀ j hj).2 t]
    exact ((hq j hj).2.2.2.len t).congr' ((e₁ j hj).mono fun n hn => (hn.2 t).symm)

theorem Track.inj_on {ix : ℕ → ℕ → ℕ} (T : Track γ p₀ s d d₀ ix) {J : Finset ℕ} (hJ : ∀ j ∈ J, j ∈ occ d₀.out) :
    ∀ᶠ n in atTop, InjOn (ix n) J := by
  have h : ∀ᶠ n in atTop, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ix n j ≠ ix n k := (Finset.eventually_all J).2 fun j hj => (Finset.eventually_all J).2 fun k hk => by
    by_cases hjk : j = k
    · exact Eventually.of_forall fun n h => absurd hjk h
    · exact (T.inj j (hJ j hj) k (hJ k hk) hjk).mono fun n h _ => h
  exact h.mono fun n h j hj k hk e => by_contra fun hjk => h j hj k hk hjk e

/-- Finite sums over an injection. -/
theorem sum_le {S : Set ℕ} {f : ℕ → ℝ≥0∞} {J : Finset ℕ} {i : ℕ → ℕ} (hi : InjOn i J) (hS : ∀ j ∈ J, i j ∈ S) : ∑ j ∈ J, f (i j) ≤ ∑' m, if m ∈ S then f m else 0 := by
  have h1 : ∑ j ∈ J, f (i j) = ∑ m ∈ J.image i, if m ∈ S then f m else 0 := by
    rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun j hj => (ite_eq_left (hS j hj)).symm
  rw [h1]; exact ENNReal.sum_le_tsum _

/-- The sum of the perimeters of the limit pieces is finite. -/
theorem Track.per_fin (S : Smpl γ M M₂ p p₀) (L : Lists γ p p₀ s d d₀) {ix : ℕ → ℕ → ℕ} (T : Track γ p₀ s d d₀ ix) :
    ∑' j, (if j ∈ occ d₀.out then per 2 (fieldAt d₀.out j) else 0) < ⊤ := by
  obtain ⟨R, hR, ev⟩ := S.bdd s
  refine lt_of_le_of_lt ?_ hR
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun K => ?_
  rw [← Finset.sum_filter]
  set J := K.filter (· ∈ occ d₀.out)
  have hJ : ∀ j ∈ J, j ∈ occ d₀.out := fun j hj => (Finset.mem_filter.1 hj).2
  have h1 : Tendsto (fun n => ∑ j ∈ J, per (γ n) (fieldAt (d n).out (ix n j))) atTop (𝓝 (∑ j ∈ J, per 2 (fieldAt d₀.out j))) :=
    tendsto_finsetSum _ fun j hj => (T.len j (hJ j hj) .left).add (T.len j (hJ j hj) .right)
  refine le_of_tendsto h1 ?_
  filter_upwards [ev, T.inj_on hJ, (Finset.eventually_all J).2 fun j hj => T.mem j (hJ j hj)] with n a b c
  refine le_trans (sum_le (f := fun m => per (γ n) (fieldAt (d n).out m)) b c) (le_trans (ENNReal.tsum_le_tsum fun m => ?_) (((L.of n).sum_wt (S.out n).good (S.inN n s)).symm.le.trans a))
  split_ifs
  · exact le_wt _
  · exact le_rfl

end CriticalFK.P290
