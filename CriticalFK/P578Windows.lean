import CriticalFK.P578Sums

/-! Product lower bounds: the six windows of the main word, and one large step. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- Mass of the words of the length `n` in a set. -/
def massOf (S : List Move → Prop) : ℝ≥0∞ := ∑' w : List Move, if S w then wordMass w else 0

theorem mainWord_mass (R : PassageRecord) (A Gm Gp Z : List Move) :
    wordMass (mainWord R A Gm Gp Z) = wordMass (blockWord R.before) * wordMass (blockWord R.after) *
      (wordMass Gm * wordMass Gp) * (wordMass A * wordMass Z) := by
  simp only [mainWord, wordMass_append]; ring

theorem tsum_four (f g h k : List Move → ℝ≥0∞) (Ψ : List Move → List Move → ℝ≥0∞) :
    ∑' q : (List Move × List Move) × (List Move × List Move),
      f q.1.1 * g q.1.2 * (h q.2.1 * k q.2.2 * Ψ q.2.1 q.2.2) =
    (∑' u, f u) * (∑' u, g u) * ∑' u, ∑' v, h u * k v * Ψ u v := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  congr 1
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun u => ENNReal.tsum_mul_left

theorem words_lower {e : PassageCase} {r P : ℝ} {R : PassageRecord} {n : ℕ}
    (hn : n = leadLength e r + ((blockWord R.before).length + (innerCut e r + (innerCut e r +
      ((blockWord R.after).length + tailLength r)))))
    (Φ : List Move → ℝ≥0∞) (Ψ : List Move → List Move → ℝ≥0∞)
    (h : ∀ A Gm Gp Z, Windows e r P R A Gm Gp Z → Ψ A Z ≠ 0 →
      Ψ A Z ≤ Φ (mainWord R A Gm Gp Z) ∧ Wide e P (mainWord R A Gm Gp Z)) :
    wordMass (blockWord R.before) * wordMass (blockWord R.after) *
      (massOf (fun G => G.length = innerCut e r ∧ (∀ a, wsum G a = -R.mainOffsets 0 a) ∧
          Stays G ((e.regime.v : ℝ) / 20 * P)) *
        massOf (fun G => G.length = innerCut e r ∧ (∀ a, wsum G a = R.mainOffsets 1 a) ∧
          Stays G ((e.regime.v : ℝ) / 20 * P))) *
      ∑' A : List Move, ∑' Z : List Move,
        (if A.length = leadLength e r then wordMass A else 0) *
          (if Z.length = tailLength r then wordMass Z else 0) * Ψ A Z ≤
    ∑' W : List Move, (if W.length = n ∧ Wide e P W then wordMass W * Φ W else 0) := by
  unfold massOf
  rw [mul_assoc, ← tsum_four, ← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun q => ?_)
    (tsum_family_le
      (fun q : (List Move × List Move) × (List Move × List Move) =>
        Windows e r P R q.2.1 q.1.1 q.1.2 q.2.2)
      (fun q => mainWord R q.2.1 q.1.1 q.1.2 q.2.2) ?_
      (fun W => if W.length = n ∧ Wide e P W then wordMass W * Φ W else 0))
  · obtain ⟨⟨Gm,Gp⟩,A,Z⟩ := q
    dsimp only
    by_cases hw : Windows e r P R A Gm Gp Z
    · have hw' := hw
      obtain ⟨h1,h2,h3,h4⟩ := hw'
      rw [ite_eq_left hw, ite_eq_left h3, ite_eq_left h4, ite_eq_left h1, ite_eq_left h2]
      by_cases h0 : Ψ A Z = 0
      · simp [h0]
      · obtain ⟨h5,h6⟩ := h A Gm Gp Z hw h0
        have h7 : (mainWord R A Gm Gp Z).length = n := by
          simp only [mainWord, List.length_append, h1, h2, h3.1, h4.1, hn]
        rw [ite_eq_left ⟨h7,h6⟩, mainWord_mass]
        calc _ = wordMass (blockWord R.before) * wordMass (blockWord R.after) *
            (wordMass Gm * wordMass Gp) * (wordMass A * wordMass Z) * Ψ A Z := by ring
          _ ≤ _ := by gcongr
    · refine le_trans (le_of_eq ?_) (zero_le)
      by_cases h1 : A.length = leadLength e r
      · by_cases h2 : Z.length = tailLength r
        · by_cases h3 : Gm.length = innerCut e r ∧ (∀ a, wsum Gm a = -R.mainOffsets 0 a) ∧
            Stays Gm ((e.regime.v : ℝ) / 20 * P)
          · rw [ite_eq_right (fun h4 => hw ⟨h1,h2,h3,h4⟩ : ¬ (Gp.length = innerCut e r ∧
              (∀ a, wsum Gp a = R.mainOffsets 1 a) ∧ Stays Gp ((e.regime.v : ℝ) / 20 * P)))]
            ring
          · rw [ite_eq_right h3]; ring
        · rw [ite_eq_right h2]; ring
      · rw [ite_eq_right h1]; ring
  · rintro ⟨⟨Gm,Gp⟩,A,Z⟩ ⟨⟨Gm',Gp'⟩,A',Z'⟩ ⟨h1,h2,h3,h4⟩ ⟨k1,k2,k3,k4⟩ hh
    dsimp only at h1 h2 h3 h4 k1 k2 k3 k4 hh
    unfold mainWord at hh
    obtain ⟨e1,t1⟩ := List.append_inj hh (h1.trans k1.symm)
    obtain ⟨e2,t2⟩ := List.append_inj (List.append_cancel_left t1) (h3.1.trans k3.1.symm)
    obtain ⟨e3,t3⟩ := List.append_inj t2 (h4.1.trans k4.1.symm)
    have e4 := List.append_cancel_left t3
    subst e1 e2 e3 e4; rfl

/-- Words with one large step at any of `N` places. -/
theorem jump_lower {ρ : ℝ} (N : ℕ) (T : List Move → List Move → Move → Prop)
    (I : List Move → List Move → Move → ℝ≥0∞) (Ψ : List Move → ℝ≥0∞) (big : Move → Prop)
    (hT : ∀ u v m, T u v m → big m) (hbig : ∀ u, Stays u ρ → ∀ x ∈ u, ¬ big x)
    (hI : ∀ u v m, u.length + (v.length + 1) = N → Stays u ρ → Stays v ρ → T u v m →
      I u v m ≤ Ψ (u ++ m :: v))
    {s h : ℝ≥0∞} (hs : ∀ k ≤ N, s ≤ massOf fun w => w.length = k ∧ Stays w ρ)
    (hh : ∀ u v, Stays u ρ → Stays v ρ → u.length + (v.length + 1) = N →
      h ≤ ∑' m : Move, if T u v m then moveMass m * I u v m else 0) :
    N * (s * s) * h ≤ ∑' A : List Move, (if A.length = N then wordMass A else 0) * Ψ A := by
  refine le_trans ?_ (tsum_step_le big _)
  have h1 : ∀ u v : List Move, (if u.length < N ∧ Stays u ρ then wordMass u else 0) *
      ((if v.length = N - 1 - u.length ∧ Stays v ρ then wordMass v else 0) * h) ≤
      ∑' m : Move, (if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ v, ¬ big x) ∧ big m then
        (if (u ++ m :: v).length = N then wordMass (u ++ m :: v) else 0) * Ψ (u ++ m :: v)
          else 0) := by
    intro u v
    by_cases hu : u.length < N ∧ Stays u ρ
    · by_cases hv : v.length = N - 1 - u.length ∧ Stays v ρ
      · have hl : u.length + (v.length + 1) = N := by omega
        rw [ite_eq_left hu, ite_eq_left hv]
        refine (mul_le_mul_right (mul_le_mul_right (hh u v hu.2 hv.2 hl) _) _).trans ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun m => ?_
        by_cases ht : T u v m
        · rw [ite_eq_left ht, ite_eq_left ⟨hbig u hu.2, hbig v hv.2, hT u v m ht⟩,
            ite_eq_left (by simpa using hl), wordMass_append, wordMass_cons]
          calc _ = wordMass u * (moveMass m * wordMass v) * I u v m := by ring
            _ ≤ _ := by gcongr; exact hI u v m hl hu.2 hv.2 ht
        · rw [ite_eq_right ht]; simp
      · rw [ite_eq_right hv]; simp
    · rw [ite_eq_right hu]; simp
  refine le_trans ?_ (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v => h1 u v)
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have h2 : ∀ u : List Move, (if u.length < N ∧ Stays u ρ then wordMass u else 0) * (s * h) ≤
      (if u.length < N ∧ Stays u ρ then wordMass u else 0) *
        ((∑' v : List Move, if v.length = N - 1 - u.length ∧ Stays v ρ then wordMass v else 0) *
          h) := fun u => by
    gcongr
    exact (hs (N - 1 - u.length) (by omega)).trans (le_of_eq (tsum_congr fun w => by congr))
  refine le_trans ?_ (ENNReal.tsum_le_tsum h2)
  rw [ENNReal.tsum_mul_right]
  have h3 : ∀ u : List Move, (if u.length < N ∧ Stays u ρ then wordMass u else 0) =
      ∑ k ∈ Finset.range N, if u.length = k ∧ Stays u ρ then wordMass u else 0 := by
    intro u
    by_cases hu : u.length < N
    · rw [Finset.sum_eq_single u.length (fun k _ hk => ite_eq_right fun h => hk h.1.symm)
        (fun h => (h (Finset.mem_range.2 hu)).elim)]
      simp [hu]
    · rw [ite_eq_right fun h => hu h.1]
      refine (Finset.sum_eq_zero fun k hk => ite_eq_right fun h => hu ?_).symm
      rw [h.1]; exact Finset.mem_range.1 hk
  simp_rw [h3]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc N * (s * s) * h = (∑ k ∈ Finset.range N, s) * (s * h) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
        gcongr with k hk
        exact (hs k (Finset.mem_range.1 hk).le).trans (le_of_eq (tsum_congr fun w => by congr))

/-- A word inside a small box has no large step. -/
theorem step_small {u : List Move} {ρ : ℝ} (h : Stays u ρ) : ∀ x ∈ u,
    |((S08.forgetStep x.1).2 : ℝ)| ≤ 2 * ρ := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 hx
  have key : ∀ a, wsum (u.take (i+1)) a - wsum (u.take i) a =
      if (S08.forgetStep u[i].1).1 = (if a = 0 then .left else .right)
        then (S08.forgetStep u[i].1).2 else 0 := fun a => by
    rw [List.take_succ_eq_append_getElem hi, wsum_append]
    simp [wsum]
  have hb : ∀ a, |((wsum (u.take (i+1)) a - wsum (u.take i) a : ℤ) : ℝ)| ≤ 2 * ρ := fun a => by
    have h1 := abs_le.1 (h (i+1) hi a)
    have h2 := abs_le.1 (h i hi.le a)
    push_cast
    rw [abs_le]; constructor <;> linarith
  cases hs : (S08.forgetStep u[i].1).1
  · have := hb 0
    rw [key 0] at this
    simpa [hs] using this
  · have := hb 1
    rw [key 1] at this
    simpa [hs] using this

end CriticalFK.P578
