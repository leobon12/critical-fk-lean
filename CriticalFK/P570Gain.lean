import CriticalFK.P363Joining
import CriticalFK.P02Exhaustion
import CriticalFK.P382
import CriticalFK.S18DefsModification

/-! Pure lemmas for (9.11), p.170: certificates along a minimizing path, splicing of disjoint gains, and the number
of gains with one label. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570

/-- A minimizing path of the larger patch W that stays in U has the same arclength for the internal distance of U. -/
theorem arc_internal {O : Window} {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {W U : Set O} {p q : O}
    {L : ℝ} {γ : C(ℝ, O)} (hγ : S18.ArcGeodesic d W p q L γ) (hU : range γ ⊆ U) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ L) : P02.internalDistance d U (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
  let c : C(unitInterval, O) := ⟨fun a => γ (s + (t - s) * a.1), by fun_prop⟩
  have hc : ∀ a : unitInterval, s + (t - s) * a.1 ∈ Icc 0 L := fun a => by
    have h0 := a.2.1; have h1 := a.2.2
    constructor <;> nlinarith
  have h0c : c 0 = γ s := by
    show γ (s + (t - s) * ((0 : unitInterval) : ℝ)) = γ s
    simp
  have h1c : c 1 = γ t := by
    show γ (s + (t - s) * ((1 : unitInterval) : ℝ)) = γ t
    simp
  refine (iInf_le_of_le c (iInf_le_of_le h0c (iInf_le_of_le h1c
    (iInf_le_of_le (fun a => hU (mem_range_self _)) le_rfl)))).trans ?_
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun h0 => iSup_le fun h1 => ?_
  calc ∑ i ∈ Finset.range n, d (c (u i), c (u (i + 1)))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal ((t - s) * ((u (i + 1)).1 - (u i).1)) := by
        refine Finset.sum_le_sum fun i _ => ((hd.length _ _).symm.le.trans
          (P02.internalDistance_anti d (subset_univ W) _ _)).trans ?_
        rw [show c (u i) = γ (s + (t - s) * (u i).1) from rfl,
          show c (u (i + 1)) = γ (s + (t - s) * (u (i + 1)).1) from rfl, hγ.2.2.2.2.2.2.1 _ (hc _) _ (hc _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have : (u i).1 ≤ (u (i + 1)).1 := hu (Nat.le_succ i)
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
        ring
    _ = ENNReal.ofReal (t - s) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by linarith)
          (sub_nonneg.2 (hu (Nat.le_succ i) : (u i).1 ≤ (u (i + 1)).1)), ← Finset.mul_sum,
          Finset.sum_range_sub (fun i => (u i).1), h0, h1]
        simp

/-- Disjoint gains add up along the path. G is the certificate cost between two times. -/
theorem splice {ι : Type*} {G : ℝ → ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (tri : ∀ a b c, G a c ≤ G a b + G b c)
    (l r : ι → ℝ) (g : ι → ℝ≥0∞) (S : Finset ι) : ∀ L : ℝ, 0 ≤ L →
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ L → G s t ≤ ENNReal.ofReal (C * (t - s))) →
    (∀ i ∈ S, 0 ≤ l i ∧ l i < r i ∧ r i ≤ L ∧ G (l i) (r i) + g i ≤ ENNReal.ofReal (C * (r i - l i))) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) →
    G 0 L + ∑ i ∈ S, g i ≤ ENNReal.ofReal (C * L) := by
  induction S using Finset.induction_on_max_value l with
  | empty => intro L hL hG _ _; simpa using hG 0 L le_rfl hL le_rfl
  | insert a s ha hmax ih =>
    intro L hL hG hS hdis
    obtain ⟨h0, h1, h2, h3⟩ := hS a (Finset.mem_insert_self _ _)
    have hih := ih (l a) h0 (fun s t hs hst ht => hG s t hs hst (by linarith)) (fun i hi => by
      obtain ⟨k0, k1, k2, k3⟩ := hS i (Finset.mem_insert_of_mem hi)
      refine ⟨k0, k1, ?_, k3⟩
      by_contra hcon
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hle := hmax i hi
      obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min (not_le.1 hcon) h1)
      exact disjoint_left.1 (hdis i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) hne)
        ⟨hle.trans_lt hm1, hm2.trans_le (min_le_left _ _)⟩ ⟨hm1, hm2.trans_le (min_le_right _ _)⟩)
      (fun i hi j hj => hdis i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    calc G 0 L + (g a + ∑ i ∈ s, g i)
        ≤ (G 0 (l a) + (G (l a) (r a) + G (r a) L)) + (g a + ∑ i ∈ s, g i) :=
          add_le_add ((tri _ _ _).trans (add_le_add le_rfl (tri _ _ _))) le_rfl
      _ = (G 0 (l a) + ∑ i ∈ s, g i) + (G (l a) (r a) + g a) + G (r a) L := by ring
      _ ≤ ENNReal.ofReal (C * l a) + ENNReal.ofReal (C * (r a - l a)) + ENNReal.ofReal (C * (L - r a)) :=
          add_le_add (add_le_add hih h3) (hG _ _ (by linarith) h2 le_rfl)
      _ = ENNReal.ofReal (C * L) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC h0) (mul_nonneg hC (by linarith)),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC h0) (mul_nonneg hC (by linarith)))
              (mul_nonneg hC (by linarith))]
          congr 1; ring

/-- The number of intervals of one size, from bounded overlap in space and a bound for disjoint ones. -/
theorem label_gain {ι : Type*} (S : Finset ι) {M : ℕ} {B b gain tot : ℝ} (l r : ι → ℝ) (occ : ι → Set ℝ)
    (hB : 0 < B) (hb : 0 < b)
    (h : ∀ i ∈ S, l i ≤ r i ∧ r i - l i ≤ B ∧ MeasurableSet (occ i) ∧ occ i ⊆ Icc (l i) (r i) ∧
      ENNReal.ofReal b ≤ volume (occ i))
    (hM : ∀ t : ℝ, (S.filter (fun i => t ∈ occ i)).card ≤ M)
    (htot : ∀ S' ⊆ S, (∀ i ∈ S', ∀ j ∈ S', i ≠ j → Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) →
      (S'.card : ℝ) * gain ≤ tot) :
    (S.card : ℝ) * gain ≤ (2 * M * B / b + 1) * tot := by
  let e := S.equivFin.symm
  have hcard : ∀ t : ℝ, (Finset.univ.filter (fun i => t ∈ occ (e i).1)).card ≤ M := fun t => by
    refine le_trans (Finset.card_le_card_of_injOn (fun i => (e i).1) (fun i hi => ?_) ?_) (hM t)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(e i).2, (Finset.mem_filter.1 hi).2⟩)
    · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
  obtain ⟨-, Q, color, hQ, hcol⟩ := P382.U9_5d_of S.card M B b (fun i => l (e i).1) (fun i => r (e i).1)
    (fun i => occ (e i).1) hB hb (fun i => h _ (e i).2) hcard
  have htot0 : 0 ≤ tot := by simpa using htot ∅ (Finset.empty_subset _) (by simp)
  have hsum : S.card = ∑ q : Fin Q, (Finset.univ.filter (fun i => color i = q)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    simp
  rw [hsum]
  push_cast
  rw [Finset.sum_mul]
  calc ∑ q : Fin Q, ((Finset.univ.filter (fun i => color i = q)).card : ℝ) * gain ≤ ∑ _q : Fin Q, tot := by
        refine Finset.sum_le_sum fun q _ => ?_
        have := htot ((Finset.univ.filter (fun i => color i = q)).image fun i => (e i).1) (fun i hi => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact (e j).2) (fun i hi j hj hij => by
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
          exact hcol i' j' (fun h => hij (h ▸ rfl))
            ((Finset.mem_filter.1 hi').2.trans (Finset.mem_filter.1 hj').2.symm))
        rwa [Finset.card_image_of_injective _ fun i j hij => e.injective (Subtype.ext hij)] at this
    _ = Q * tot := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ htot0

end CriticalFK.P570
