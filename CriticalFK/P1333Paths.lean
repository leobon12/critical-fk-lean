import CriticalFK.P1333Nuisance

/-! Paths which rest at z after time t. This is a closed condition in J1, and at t = 0 it leaves
only the zero path. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

abbrev planePoint (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.1, z.2]

/-- Starts at zero and equals z at positive times after time t. -/
def Rests (t : ℝ) (z : ℝ × ℝ) (p : S12.SidePath) : Prop :=
  p 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → t < u → p u = planePoint z

theorem right_zero (p : S12.SidePath) : ContinuousAt (fun s => p s) 0 := by
  have h := p.cadlag.isRightContinuous 0
  have h1 : Tendsto (fun s => p s) (𝓝[>] (0:ℝ≥0)) (𝓝 (p 0)) := h
  have h2 : Tendsto (fun s => p s) (𝓝[≥] (0:ℝ≥0)) (𝓝 (p 0)) := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨tendsto_pure_nhds _ _, h1⟩
  rwa [show Ici (0:ℝ≥0) = univ from eq_univ_of_forall fun u => mem_Ici.2 zero_le, nhdsWithin_univ] at h2

theorem rests_limit {t : ℕ → ℝ} {z : ℕ → ℝ × ℝ} {p : ℕ → S12.SidePath} {t₀ : ℝ} {z₀ : ℝ × ℝ}
    {p₀ : S12.SidePath} (ht : Tendsto t atTop (𝓝 t₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (hp : Tendsto p atTop (𝓝 p₀)) (h : ∀ n, Rests (t n) (z n) (p n)) : Rests t₀ z₀ p₀ := by
  constructor
  · have h1 := P443.tendsto_eval hp (e := fun _ => 0) tendsto_const_nhds (right_zero p₀)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h n).1.symm)
  · intro u hu0 hu
    have hz' : Tendsto (fun n => planePoint (z n)) atTop (𝓝 (planePoint z₀)) := by
      have : Continuous planePoint := by unfold planePoint; fun_prop
      exact (this.tendsto z₀).comp hz
    refine eq_of_forall_dist_le fun ε hε => ?_
    -- an open time interval around u on which all late paths are near z₀
    obtain ⟨a, ha, hau⟩ : ∃ a : ℝ≥0, t₀ < a ∧ a < u := by
      obtain ⟨b, hb, hbu⟩ := exists_between (max_lt hu (show (0:ℝ) < u by exact_mod_cast hu0))
      exact ⟨⟨b, (le_max_right _ _).trans hb.le⟩, (le_max_left _ _).trans_lt hb, hbu⟩
    have hc := GMCTilings.CadlagPath.isClosed_forall_Ioo a (u + 1)
      (Metric.isClosed_closedBall (x := planePoint z₀) (ε := ε))
    refine Metric.mem_closedBall.1 (hc.mem_of_tendsto hp ?_ u hau (by simp))
    filter_upwards [ht.eventually (gt_mem_nhds ha),
      hz'.eventually (Metric.closedBall_mem_nhds _ hε)] with n h1 h2 s hs _
    rw [(h n).2 s (zero_le.trans_lt hs) (h1.trans (by exact_mod_cast hs))]
    exact h2

theorem nilPath_apply (u : ℝ≥0) : nilPath u = 0 := by
  unfold nilPath stepWordPath GMCTilings.stepPath
  split_ifs <;> (ext i; fin_cases i <;> simp [GMCTilings.stepFun])

/-- Duration zero leaves only the zero path. -/
theorem rests_zero {t : ℝ} (ht : t ≤ 0) {z : ℝ × ℝ} {p : S12.SidePath} (h : Rests t z p) :
    p = nilPath := by
  have h1 : ∀ u : ℝ≥0, 0 < u → p u = planePoint z := fun u hu =>
    h.2 u hu (ht.trans_lt (by exact_mod_cast hu))
  have h2 : planePoint z = 0 := by
    have h3 : Tendsto (fun s => p s) (𝓝[>] (0:ℝ≥0)) (𝓝 (p 0)) := p.cadlag.isRightContinuous 0
    have h4 : Tendsto (fun s => p s) (𝓝[>] (0:ℝ≥0)) (𝓝 (planePoint z)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs using (h1 s hs).symm)
    rw [← h.1]; exact tendsto_nhds_unique h4 h3
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  refine Eq.trans ?_ (nilPath_apply u).symm
  rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
  · rw [← hu]; exact h.1
  · exact (h1 u hu).trans h2

/-- The path of a word rests at its endpoint after its duration. -/
theorem word_rests {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) :
    Rests ((w.length : ℝ) / F05.peelingTime P) (S12.scaledEndpoint P (wordEndpoint w))
      (stepWordPath P w) := by
  have hT := P1298.peelingTime_pos hP
  have h1 : 0 < Real.toNNReal (1 / F05.peelingTime P) := Real.toNNReal_pos.2 (by positivity)
  constructor
  · unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h1]
    ext i
    fin_cases i <;> simp [GMCTilings.stepFun]
  · intro u _ hu
    unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h1]
    dsimp only
    unfold GMCTilings.stepFun
    have hk : w.length ≤ ⌊u / Real.toNNReal (1 / F05.peelingTime P)⌋₊ := by
      refine Nat.le_floor ?_
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity), div_div_eq_mul_div, div_one]
      exact ((div_lt_iff₀ hT).1 hu).le
    simp only [List.take_of_length_le hk]
    rfl

end CriticalFK.P1333
