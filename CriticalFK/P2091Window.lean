import CriticalFK.P2091Near
import CriticalFK.P1960Defs

/-! P2091: the central ring of a blueprint: its inner length is the sum over the slices (`runs_sum`), so it lies in the central window (`window_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2091
open I01 P1402 P1893 P1987 P1923
open P1751 (requests)
open P1752 (outerOf pieceOf)

/-- A list which is cut along disjoint intervals in their order. -/
theorem cut_sum {S : Finset ℕ} {lo hi n : ℕ → ℕ} {z : ℕ → ℤ} (h1 : ∀ i ∈ S, lo i < hi i) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    {v : List ℕ} (h : ∀ j ∈ S, ((((v.drop (∑ i ∈ S.filter (fun i => hi i ≤ lo j), n i)).take (n j)).sum : ℕ) : ℤ) = z j) :
    (((v.take (∑ i ∈ S, n i)).sum : ℕ) : ℤ) = ∑ i ∈ S, z i := by
  have key : ∀ (N : ℕ) (T : Finset ℕ), T.card = N → T ⊆ S → (∀ i ∈ S, ∀ j ∈ T, lo i ≤ lo j → i ∈ T) →
      (((v.take (∑ i ∈ T, n i)).sum : ℕ) : ℤ) = ∑ i ∈ T, z i := by
    intro N
    induction N with
    | zero => intro T hT _ _; rw [Finset.card_eq_zero.1 hT]; simp
    | succ N ih =>
      intro T hT hS hlow
      obtain ⟨j, hj, hmax⟩ := T.exists_max_image lo (Finset.card_pos.1 (by omega))
      have e : S.filter (fun i => hi i ≤ lo j) = T.erase j := by
        ext i
        rw [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨g1, g2⟩
          have g3 := h1 i g1
          exact ⟨by rintro rfl; omega, hlow i g1 j hj (by omega)⟩
        · rintro ⟨g1, g2⟩
          refine ⟨hS g2, (h2 i (hS g2) j (hS hj) g1).resolve_right fun g3 => ?_⟩
          have := h1 j (hS hj); have := hmax i g2; omega
      have h3 := ih (T.erase j) (by rw [Finset.card_erase_of_mem hj, hT]; rfl) ((Finset.erase_subset _ _).trans hS) fun i hi k hk hik => by
        obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hk
        refine Finset.mem_erase.2 ⟨?_, hlow i hi k g2 hik⟩
        rintro rfl
        have g3 := hmax k g2
        have g4 := h1 k (hS g2)
        have g5 := h1 i hi
        rcases h2 k (hS g2) i hi g1 with g6 | g6 <;> omega
      have h4 := h j (hS hj)
      rw [e] at h4
      rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj, List.take_add, List.sum_append, Nat.cast_add, h3, h4]
  exact key _ S rfl Subset.rfl fun i hi _ _ _ => hi

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c}

theorem mem_mid {i : ℕ} : i ∈ midRing c ↔ ∃ t u, (requests c)[i]? = some (.central t u) := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨t, u, h⟩ := h
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1

/-- The inner length of the central ring. -/
theorem runs_sum (A : P865.Adm x P (requests c) m) {v : List ℕ} (H : RingDrawn c P m x k' (midRing c) v) :
    (v.sum : ℤ) = ∑ i ∈ midRing c, ((outerOf c k' i : ℤ) + discOf c k' i) := by
  let lo : ℕ → ℕ := fun i => (((requests c)[i]?).map fun r => (pieceOf c x P m i r).outerStart).getD 0
  let hi : ℕ → ℕ := fun i => (((requests c)[i]?).map fun r => (pieceOf c x P m i r).outerStop).getD 0
  have h0 := cut_sum (S := midRing c) (lo := lo) (hi := hi) (n := outerOf c k') (z := fun i => (outerOf c k' i : ℤ) + discOf c k' i) (v := v)
    (fun i hm => by
      obtain ⟨t, u, h⟩ := mem_mid.1 hm
      have := (A.valid i _ h).2.2.2
      rw [P562.readMosaicPiece_request] at this
      simp only [lo, hi, h, Option.map_some, Option.getD_some]
      exact this.2.2.2.2.2.2.1)
    (fun i hm j hm' hne => by
      obtain ⟨t, u, h⟩ := mem_mid.1 hm
      obtain ⟨t', u', h'⟩ := mem_mid.1 hm'
      have := A.separate _ _ _ _ h h' hne
      unfold MosaicPiece.Separate at this
      rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
      simp only [lo, hi, h, h', Option.map_some, Option.getD_some]
      exact this)
    fun j hm => by
      have e : ∑ i ∈ (midRing c).filter (fun i => hi i ≤ lo j), outerOf c k' i = cutOf c P m x k' (midRing c) j := by
        unfold cutOf
        refine Finset.sum_congr (Finset.filter_congr fun i hi' => ?_) fun _ _ => rfl
        obtain ⟨t, u, h⟩ := mem_mid.1 hi'
        obtain ⟨t', u', h'⟩ := mem_mid.1 hm
        simp [lo, hi, h, h']
      rw [e]; exact H.sums j hm
  rwa [← H.length, List.take_length] at h0

/-- The central window. -/
theorem window_ev {Q : ℕ → ℝ} {K : ℕ → RawChartKey c} {s : ChartScales} (hQ : ∀ i, 1 < Q i) (hl : Tendsto Q atTop atTop)
    (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (hpos : 0 < ∑ j ∈ midRing c, olim c s j)
    (hsmall : ∀ᶠ i in atTop, ∀ j, |(keyDiscrepancy c (K i) j : ℝ)| ≤ Q i ^ (5/8 : ℝ)) :
    ∀ᶠ i in atTop, ∀ v : List ℕ, v.length = ∑ j ∈ midRing c, outerOf c (K i) j →
      (v.sum : ℤ) = ∑ j ∈ midRing c, ((outerOf c (K i) j : ℤ) + discOf c (K i) j) → S03.centralWindow v.length v.sum := by
  set lam := ∑ j ∈ midRing c, olim c s j
  have hb : 0 < (lam / 2) ^ (3/4 : ℝ) := Real.rpow_pos_of_pos (half_pos hpos) _
  have h1 : Tendsto (fun i => ((midRing c).card : ℝ) * Q i ^ (-(1/8) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/8 by norm_num)).comp hl).const_mul ((midRing c).card : ℝ)
  filter_upwards [hsmall, h1.eventually_lt_const hb, (sum_lim hQ hK (midRing c)).eventually (lt_mem_nhds (half_lt_self hpos))] with i e1 e2 e3 v hv hs
  have hp : 0 < Q i := by linarith [hQ i]
  have h2 : ∀ j ∈ midRing c, |(discOf c (K i) j : ℝ)| ≤ Q i ^ (5/8 : ℝ) := fun j _ => by
    unfold discOf
    split_ifs with h
    · exact e1 _
    · simp only [Int.cast_zero, abs_zero]; positivity
  have h3 : (v.sum : ℝ) - v.length = ∑ j ∈ midRing c, (discOf c (K i) j : ℝ) := by
    have : (v.sum : ℤ) - v.length = ∑ j ∈ midRing c, discOf c (K i) j := by
      rw [hs, hv, Finset.sum_add_distrib]; push_cast; ring
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  unfold S03.centralWindow
  rw [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [lt_div_iff₀ hp, ← hv] at e3
  calc ((midRing c).card : ℝ) * Q i ^ (5/8 : ℝ) = ((midRing c).card : ℝ) * Q i ^ (-(1/8) : ℝ) * Q i ^ (3/4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp]; norm_num
    _ ≤ (lam / 2) ^ (3/4 : ℝ) * Q i ^ (3/4 : ℝ) := mul_le_mul_of_nonneg_right e2.le (by positivity)
    _ = (lam / 2 * Q i) ^ (3/4 : ℝ) := (Real.mul_rpow (by positivity) hp.le).symm
    _ ≤ (v.length : ℝ) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) e3.le (by norm_num)

end CriticalFK.P2091
