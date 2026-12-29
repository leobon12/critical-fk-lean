import CriticalFK.P471FixedShift

/-! Càdlàg extensions of the actual lengths on compact surviving intervals. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 S44

theorem fixed_length_extensions (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 p.1 p.2 →
        ∃ f : LengthPath, ∀ t ≤ T,
          f.val t = completedLengths p t := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hgood' : ∀ n, u < v n ∧ ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
      S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p)) :=
    fun n => ⟨(hgood n).1, ((hgood n).2.2).mono fun _ h => h.1⟩
  filter_upwards [fixed_local_shift hcrit hdense hpath happroach htransport
    hs hu hv hgood' c] with w hw
  change ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 (labelSample c u w).1
    (labelSample c u w).2 → _
  intro T hT
  obtain ⟨n, hn⟩ := (hw T hT).exists
  let e := pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2
  let q := s * (v n - u)
  let f : LengthPath := ⟨fun t => e.lengths.val t - (q, -q),
    e.lengths.property.sub IsCadlag.const⟩
  refine ⟨f, fun t ht => ?_⟩
  change e.lengths.val t - (q, -q) = _
  rw [hn t ht]
  ext <;> dsimp [q] <;> ring

/-- A finite endpoint limit is the only extra càdlàg condition beyond these
compact extensions. -/
theorem cadlag_killed_of_extensions {τ : ℝ≥0} {f : ℝ≥0 → ℝ × ℝ}
    (hlocal : ∀ T < τ, ∃ g : LengthPath, ∀ t ≤ T, g.val t = f t)
    (hend : Tendsto f (𝓝[<] τ) (𝓝 (0 : ℝ × ℝ))) :
    IsCadlag (fun t => if t < τ then f t else 0) := by
  let k := fun t => if t < τ then f t else (0 : ℝ × ℝ)
  have hnear {t : ℝ≥0} (ht : t < τ) :
      ∃ g : LengthPath, k =ᶠ[𝓝 t] g.val := by
    obtain ⟨T, htT, hT⟩ := exists_between ht
    obtain ⟨g, hg⟩ := hlocal T hT
    refine ⟨g, ?_⟩
    filter_upwards [Iio_mem_nhds htT] with r hr
    dsimp [k]
    rw [if_pos (hr.trans hT), hg r hr.le]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · by_cases ht : t < τ
    · obtain ⟨g, hg⟩ := hnear ht
      exact (g.property.isRightContinuous t).congr_of_eventuallyEq
        (hg.filter_mono nhdsWithin_le_nhds) hg.eq_of_nhds
    · have he : k =ᶠ[𝓝[>] t] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact if_neg (not_lt.2 ((not_lt.1 ht).trans hr.le))
      have hkt : k t = 0 := if_neg ht
      change Tendsto k (𝓝[>] t) (𝓝 (k t))
      rw [hkt]
      exact tendsto_const_nhds.congr' he.symm
  · rcases lt_trichotomy t τ with ht | rfl | ht
    · obtain ⟨g, hg⟩ := hnear ht
      obtain ⟨a, ha⟩ := g.property.tendsto_nhdsLT t
      exact ⟨a, ha.congr' (hg.filter_mono nhdsWithin_le_nhds).symm⟩
    · refine ⟨0, hend.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (if_pos ht).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with r hr
      exact (if_neg (not_lt.2 hr.le)).symm

/-- **The stored path consists of the completed lengths**, when these are càdlàg before the end, tend to 0 there, and are the raw splits at
almost every time. -/
theorem stored_eq_completed {d : MarkedD} {g : Geometry} (hfin : duration 2 d g < ⊤)
    (hlocal : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d g → ∃ f : LengthPath, ∀ t ≤ T, f.val t = completedLengths (d, g) t)
    (hae : ∀ᵐ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < duration 2 d g →
      completedLengths (d, g) r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal))
    (hend : Tendsto (completedLengths (d, g)) (𝓝[<] (duration 2 d g).toNNReal) (𝓝 0)) (t : ℝ≥0) :
    (pinchRun 2 d g).lengths.val t = if (t : ℝ≥0∞) < duration 2 d g then completedLengths (d, g) t else 0 := by
  have hi : ∀ r : ℝ≥0, (r : ℝ≥0∞) < duration 2 d g ↔ r < (duration 2 d g).toNNReal := fun r => by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin.ne]
  have hc := cadlag_killed_of_extensions (fun T hT => hlocal T ((hi T).2 hT)) hend
  simp only [← hi] at hc
  exact stored_of_cadlag hc hae t

#print axioms stored_eq_completed
#print axioms fixed_length_extensions
#print axioms cadlag_killed_of_extensions
end CriticalFK.P471
