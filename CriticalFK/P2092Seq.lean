import CriticalFK.P2092Real
import CriticalFK.P1987Keys
import CriticalFK.P1986Defs
import CriticalFK.P1736

/-! P2092: charts x_i and keys k'_i with one typical limit of the scales. From some index on the keys k'_i give a blueprint (`Fit`), and equal
bridges of the x_i are equal in them. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

/-- The charts and the keys. -/
structure Tandem (c : FiniteChartCode) (Q Q' : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (s : ChartScales) : Prop where
  run : P1986.Run c Q M X s
  key : Tends c Q' K s
  sound : ∀ i, Sound c (K i)
  mine : ∀ i, Sound c (keyOf c (Q i) (M i) (X i))
  fine : ∀ i, KeyFine c (Q' i) (K i)
  real : ∀ i, c.Realized (X i) (Q i) (M i)
  quiet : ∀ᶠ i in atTop, ∀ j, |(keyDiscrepancy c (K i) j : ℝ)| ≤ Q' i ^ (5/8 : ℝ)
  free : ∀ v : Fin c.key.schema.chunks → ℤ, v ≠ 0 → ∀ q : ℤ, ∀ᶠ i in atTop, ∑ j, v j * keyDiscrepancy c (keyOf c (Q i) (M i) (X i)) j ≠ q

variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}

/-- The keys of the charts. -/
abbrev mineOf (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (i : ℕ) : RawChartKey c := keyOf c (Q i) (M i) (X i)

namespace Tandem
variable (H : Tandem c Q Q' M X K s)
include H

theorem own : Tends c Q (mineOf c Q M X) s := ⟨H.run.scale, H.run.one, H.run.typ, H.run.near⟩
theorem nodup : c.key.schema.first.Nodup := P1736.schema_nodup (H.real 0)
theorem duo (A : Set ℕ) : Duo (Group c A (mineOf c Q M X) K) := group_duo H.run.gen H.own H.key A

theorem bridge_tied (A : Set ℕ) {j a ε} (h : (requests c)[j]? = some (.bridge a ε)) :
    (fun i => val c (mineOf c Q M X i) (.bridge j), fun i => val c (K i) (.bridge j)) ∈ Group c A (mineOf c Q M X) K :=
  val_mem H.nodup A _ _ (P1960.bridge_mem h) nofun
theorem mark_tied (A : Set ℕ) {b n} (h : (b, n) ∈ c.key.marks) :
    (fun i => val c (mineOf c Q M X i) (.freshMark (Encodable.encode b) n), fun i => val c (K i) (.freshMark (Encodable.encode b) n)) ∈ Group c A (mineOf c Q M X) K :=
  val_mem H.nodup A _ _ (mark_in h) nofun
theorem outer_tied (A : Set ℕ) {j r} (h : (requests c)[j]? = some r) (hr : r.isChunk = true) (hA : chunkRank (requests c) j ∉ A) :
    (fun i => val c (mineOf c Q M X i) (.outer (chunkRank (requests c) j)), fun i => val c (K i) (.outer (chunkRank (requests c) j))) ∈ Group c A (mineOf c Q M X) K :=
  val_mem H.nodup A _ _ (P1960.outer_mem' h hr) fun k hk e => hA (by injection e with e; exact e ▸ hk)
theorem inner_tied (A : Set ℕ) {j r} (h : (requests c)[j]? = some r) (hr : r.isChunk = true) (hA : chunkRank (requests c) j ∈ A) :
    (fun i => val c (mineOf c Q M X i) (.outer (chunkRank (requests c) j)) + dsc c (mineOf c Q M X i) (chunkRank (requests c) j),
      fun i => val c (K i) (.outer (chunkRank (requests c) j)) + dsc c (K i) (chunkRank (requests c) j)) ∈ Group c A (mineOf c Q M X) K :=
  inner_mem H.nodup A _ _ (P1960.outer_mem' h hr) hA

/-- A lower bound which holds for all charts holds for the keys. -/
theorem bound_of {A : Set ℕ} {f f' : ℕ → ℤ} (h : (f, f') ∈ Group c A (mineOf c Q M X) K) (q : ℤ) (h0 : ∀ i, q ≤ f i) : ∀ᶠ i in atTop, q ≤ f' i :=
  ((H.duo A).le_of ((H.duo A).const q) h (Frequently.of_forall h0)).mono fun _ hi => hi.2

omit H in
theorem each_request {p : ℕ → ℕ → MosaicRequest → Prop} (h : ∀ j r, (requests c)[j]? = some r → ∀ᶠ i in atTop, p i j r) :
    ∀ᶠ i in atTop, ∀ j r, (requests c)[j]? = some r → p i j r := by
  have := (eventually_all_finset (l := atTop) (Finset.range (requests c).length) (p := fun j i => ∀ r, (requests c)[j]? = some r → p i j r)).2 fun j _ => by
    cases hr : (requests c)[j]? with
    | none => exact .of_forall fun i r h => by cases h
    | some r => exact (h j r hr).mono fun i hi r' h' => by cases h'; exact hi
  exact this.mono fun i hi j r hr => hi j (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) r hr

theorem small_sums : ∀ᶠ i in atTop, ∀ S ⊆ Finset.range (requests c).length, |((∑ j ∈ S, discOf c (K i) j : ℤ) : ℝ)| ≤ Q' i ^ (3/4 : ℝ) := by
  have h1 : ∀ᶠ i in atTop, ((requests c).length : ℝ) ≤ Q' i ^ (1/8 : ℝ) := ((tendsto_rpow_atTop (by norm_num)).comp H.key.scale).eventually_ge_atTop _
  filter_upwards [H.quiet, h1] with i hq hn S hS
  have hp : 0 < Q' i := by linarith [H.key.one i]
  have h3 : ∀ j ∈ S, |((discOf c (K i) j : ℤ) : ℝ)| ≤ Q' i ^ (5/8 : ℝ) := fun j _ => by
    unfold discOf
    split_ifs with h
    · exact hq _
    · simp only [Int.cast_zero, abs_zero]; positivity
  rw [Int.cast_sum]
  calc _ ≤ ∑ j ∈ S, |((discOf c (K i) j : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ S.card • Q' i ^ (5/8 : ℝ) := Finset.sum_le_card_nsmul _ _ _ h3
    _ ≤ Q' i ^ (1/8 : ℝ) * Q' i ^ (5/8 : ℝ) := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hn) (by positivity)
      exact_mod_cast (Finset.card_le_card hS).trans (Finset.card_range _).le
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- **The keys k'_i give blueprints.** -/
theorem fit : ∀ᶠ i in atTop, Fit c (Q' i) (K i) := by
  have hout := each_request (p := fun i j r => r.isChunk = true → 1 ≤ val c (K i) (.outer (chunkRank (requests c) j)) ∧
      0 ≤ val c (K i) (.outer (chunkRank (requests c) j)) + dsc c (K i) (chunkRank (requests c) j)) fun j r h => by
    by_cases hr : r.isChunk = true
    · filter_upwards [H.bound_of (H.outer_tied ∅ h hr (notMem_empty _)) 1 fun i => (own_slice H.run.sep (H.run.draft i) H.nodup h hr).1,
        H.bound_of (H.inner_tied univ h hr (mem_univ _)) 0 fun i => (own_slice H.run.sep (H.run.draft i) H.nodup h hr).2] with i h1 h2 _
      exact ⟨h1, h2⟩
    · exact .of_forall fun i h => (hr h).elim
  have hbr := each_request (p := fun i j r => (∃ a ε, r = .bridge a ε) → 0 ≤ val c (K i) (.bridge j)) fun j r h => by
    by_cases hr : ∃ a ε, r = .bridge a ε
    · obtain ⟨a, ε, rfl⟩ := hr
      exact (H.bound_of (H.bridge_tied ∅ h) 0 fun i => (own_bridge H.nodup h).2).mono fun i hi _ => hi
    · exact .of_forall fun i h => (hr h).elim
  have hma : ∀ᶠ i in atTop, ∀ p ∈ c.key.marks, 0 ≤ val c (K i) (.freshMark (Encodable.encode p.1) p.2) :=
    (eventually_all_finite (List.finite_toSet c.key.marks) (l := atTop) (p := fun p i => 0 ≤ val c (K i) (.freshMark (Encodable.encode p.1) p.2))).2
      fun p hp => H.bound_of (H.mark_tied ∅ (b := p.1) (n := p.2) hp) 0 fun i => own_mark H.nodup hp
  filter_upwards [hout, hbr, hma, H.small_sums] with i h1 h2 h3 h4
  exact ⟨H.key.one i, H.fine i, H.sound i, h1, fun j a ε h => h2 j _ h ⟨a, ε, rfl⟩, fun b n h => h3 (b, n) h, h4⟩

/-- **Equal bridges.** -/
theorem same : ∀ᶠ i in atTop, ∀ j j' a ε ε', (requests c)[j]? = some (.bridge a ε) → (requests c)[j']? = some (.bridge a ε') →
    designatedStep (X i) (Q i) (requests c) (M i) a j = designatedStep (X i) (Q i) (requests c) (M i) a j' →
    val c (K i) (.bridge j) = val c (K i) (.bridge j') := by
  have h := each_request (p := fun i j r => ∀ j' r', (requests c)[j']? = some r' → ∀ a ε ε', r = .bridge a ε → r' = .bridge a ε' →
      designatedStep (X i) (Q i) (requests c) (M i) a j = designatedStep (X i) (Q i) (requests c) (M i) a j' →
      val c (K i) (.bridge j) = val c (K i) (.bridge j')) fun j r hj => by
    refine each_request fun j' r' hj' => ?_
    by_cases hr : ∃ a ε ε', r = .bridge a ε ∧ r' = .bridge a ε'
    · obtain ⟨a, ε, ε', rfl, rfl⟩ := hr
      by_cases hf : ∃ᶠ i in atTop, designatedStep (X i) (Q i) (requests c) (M i) a j = designatedStep (X i) (Q i) (requests c) (M i) a j'
      · have e := hf.mono fun i hi => own_same (H.run.draft i) H.nodup hj hj' hi
        have D := H.duo ∅
        filter_upwards [D.le_of (H.bridge_tied ∅ hj) (H.bridge_tied ∅ hj') (e.mono fun i hi => hi.le),
          D.le_of (H.bridge_tied ∅ hj') (H.bridge_tied ∅ hj) (e.mono fun i hi => hi.ge)] with i h1 h2 _ _ _ _ _ _
        exact le_antisymm h1.2 h2.2
      · filter_upwards [not_frequently.1 hf] with i hi a' ε₁ ε₂ g1 g2 g3
        cases g1
        exact (hi g3).elim
    · exact .of_forall fun i a ε ε' g1 g2 => (hr ⟨a, ε, ε', g1, g2⟩).elim
  exact h.mono fun i hi j j' a ε ε' h1 h2 => hi j _ h1 j' _ h2 a ε ε' rfl rfl

end Tandem
end CriticalFK.P2092
