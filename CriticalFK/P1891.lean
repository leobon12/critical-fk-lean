import CriticalFK.P1752Plan
import CriticalFK.P1402Soft
import CriticalFK.P1891Rare

/-! P1891: `P1752.Gap1`. A nontrivial linear form of recorded outer counts has no atom at 0 in a limit law
of the scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1891
open I01 P1299 P1402 P1752 P1431 P1406

/-- Different slices have different ranks. -/
theorem rank_strict {q : MosaicRequests} {i j : ℕ} {a : MosaicRequest} (ha : q[i]? = some a)
    (hc : a.isChunk = true) (hij : i < j) : chunkRank q i < chunkRank q j := by
  have h1 : chunkRank q (i + 1) = chunkRank q i + 1 := by
    simp [chunkRank, List.take_add_one, ha, hc]
  have h2 : chunkRank q (i + 1) ≤ chunkRank q j :=
    ((List.take_sublist_take_left (l := q) (Nat.succ_le_of_lt hij)).filter _).length_le
  omega

theorem rank_inj {q : MosaicRequests} {i j : ℕ} {a b : MosaicRequest} (ha : q[i]? = some a)
    (hca : a.isChunk = true) (hb : q[j]? = some b) (hcb : b.isChunk = true)
    (h : chunkRank q i = chunkRank q j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (rank_strict ha hca h1).ne
  · exact h1
  · exact absurd h (rank_strict hb hcb h1).ne'

/-- Place of the outer count of request number j among the first-scale integers. -/
def place (c : FiniteChartCode) (j : ℕ) : ℕ :=
  c.key.schema.first.idxOf (.outer (chunkRank (P1752.reqs c) j))

/-- Coefficients of the form in the first-scale integers. -/
def coeff (c : FiniteChartCode) (J : Finset ℕ) (a : ℕ → ℝ) (k : Fin c.firsts) : ℝ :=
  ∑ j ∈ J, if place c j = k.1 then a j else 0

theorem form_eq (c : FiniteChartCode) (P : ℝ) (J : Finset ℕ) (a : ℕ → ℝ) (k : RawChartKey c) :
    ∑ j ∈ J, a j * oS c (keyScales c P k) j = (∑ i, coeff c J a i * (k.2.2.1 i : ℝ)) / P := by
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a j * (if h : place c j < c.firsts then (k.2.2.1 ⟨_, h⟩ : ℝ) / P else 0) = _
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨_, h⟩ : Fin c.firsts) (fun i _ hi => ?_) (by simp)]
    · simp [mul_div_assoc]
    · rw [ite_eq_right fun e => hi (Fin.ext e.symm), zero_mul]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp
    · rw [ite_eq_right fun e : place c j = i.1 => h (e.trans_lt i.2), zero_mul]

theorem Gap1_of : CriticalFK.P1752.Gap1 := by
  intro c hc _ P hP hlim J a hJ ⟨j₀, hj₀, ha₀⟩ R₀ hR
  have := hR.2.1
  have hmem : ∀ j ∈ J, S12.CoordinateKey.outer (chunkRank (P1752.reqs c) j) ∈ c.key.schema.first := by
    intro j hj
    obtain ⟨b, hb, hb'⟩ := hJ j hj
    exact outer_mem c ⟨_, rank_lt hb hb'⟩
  let k₀ : Fin c.firsts := ⟨place c j₀, List.idxOf_lt_length_iff.2 (hmem j₀ hj₀)⟩
  have hk : c.key.schema.first[k₀] = .outer (chunkRank (P1752.reqs c) j₀) :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hmem j₀ hj₀))
  have hb : coeff c J a k₀ = a j₀ := by
    unfold coeff
    rw [Finset.sum_eq_single j₀ (fun j hj hne => ite_eq_right fun e => hne ?_) (fun h => absurd hj₀ h)]
    · simp [k₀]
    · have h1 := (List.idxOf_inj (hmem j hj)).1 e
      obtain ⟨b, hb, hb'⟩ := hJ j hj
      obtain ⟨b₀, hb₀, hb₀'⟩ := hJ j₀ hj₀
      exact rank_inj hb (cut_chunk hb') hb₀ (cut_chunk hb₀') (by simpa using h1)
  have hb0 : coeff c J a k₀ ≠ 0 := by rw [hb]; exact ha₀
  have hle : R₀.real {s | ∑ j ∈ J, a j * oS c s j = 0} ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨M, hM, ev⟩ := small_of_free c hc (ε / 3) (by positivity)
    have hA : 0 < |coeff c J a k₀| := abs_pos.2 hb0
    let δ := ε / (3 * M) * |coeff c J a k₀|
    have hδ : 0 < δ := by positivity
    let O : Set ChartScales := {s | |∑ j ∈ J, a j * oS c s j| < δ}
    have hO : IsOpen O := isOpen_lt (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (oS_continuous j)).abs continuous_const
    refine (measureReal_mono (s₂ := O) fun s hs => ?_).trans (not_lt.1 fun hlt => ?_)
    · change |∑ j ∈ J, a j * oS c s j| < δ
      rw [show ∑ j ∈ J, a j * oS c s j = 0 from hs, abs_zero]; exact hδ
    · obtain ⟨j, h1, h2, h3⟩ := ((open_mass hR hO hlt).and ((hlim.eventually ev).and
        (hlim.eventually_ge_atTop (3 * M / ε)))).exists
      have hp : 0 < P j := by linarith [hP j]
      have := reference_probability c (P j)
      rw [map_measureReal_apply (measurable_of_countable _) hO.measurableSet] at h1
      refine absurd h1 (not_lt.2 ?_)
      have hsub : keyScales c (P j) ⁻¹' O ⊆ Prod.snd ⁻¹' thin c (coeff c J a) (δ * P j) := by
        intro k hk
        have h4 : |∑ i ∈ J, a i * oS c (keyScales c (P j) k) i| < δ := hk
        rw [form_eq, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at h4
        exact h4
      refine (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal hε.le
        ((h2 _ _ (by positivity) (thin_free_sum c (hP j) hδ.le _ k₀ hb0 hk)).trans
          (ENNReal.ofReal_le_ofReal ?_)))
      have e1 : δ / |coeff c J a k₀| = ε / (3 * M) := by simp only [δ]; field_simp
      have e2 : (P j)⁻¹ ≤ ε / (3 * M) := by
        rw [← inv_div]; exact inv_anti₀ (by positivity) h3
      have e3 : M * (ε / (3 * M)) = ε / 3 := by field_simp
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left e2 hM.le]
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle measureReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

#print axioms Gap1_of

end CriticalFK.P1891
