import CriticalFK.P1386Main
import CriticalFK.P1384Budget
import CriticalFK.P542Gaps

/-! P1635: `P542.Gap4`. For every surface with exactly n edges the comparison charts converge, up to subsequences and a
conjugation, to a Möbius map: the tests of the maps of random size in the chart `marks` have the values of the round sphere
(`P1386.free_round`), and L7.27 carries these fixed values over (`P1386.round_transfer`). So the lengths in the chart
`sphere` are bounded below by one absolute constant, for all radii. No random Möbius map is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1635
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

/-- A test which forces a narrow ring is bounded below by the constant of the ratio 3/2. -/
theorem base_le_low {q k : ℕ} {z : ℂ} {s : ℝ} (hs : 0 < s) (h : Forces q k z s) :
    ENNReal.ofReal (P1384.base (3 / 2)) ≤ P1384.low P1384.base q k := by
  have hM : ST2.IsMobius (Homeomorph.refl ST2.Sphere) := P1386.const_limit.mobius
  refine le_iSup₂_of_le (Homeomorph.refl ST1.Sphere, z, s, 6 / 5, 9 / 5)
    ⟨hM, hs, by norm_num, by norm_num, h⟩ (le_of_eq ?_)
  change _ = ENNReal.ofReal (P1384.base ((9 / 5 : ℝ) / (6 / 5)))
  norm_num

/-- One sample: charts which converge to a Möbius map up to subsequences and conjugation have long tests. -/
theorem lower_of_near {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {N : ST1.Sphere ≃ₜ ST1.Sphere} (hN : ST2.IsMobius N)
    (hc : ∀ q k, ∃ L, Tendsto (fun j => extremalLength roundArea (testFam (f j) q k)) atTop (𝓝 L))
    (h : P1386.Near (fun j => N.symm.trans (f j)) (Homeomorph.refl _)) (q k : ℕ) :
    P1384.low P1384.base q k ≤ lower f q := by
  obtain ⟨s, hs, hu⟩ := h id strictMono_id
  have hM : ST2.IsMobius (Homeomorph.refl ST2.Sphere) := P1386.const_limit.mobius
  obtain ⟨L, hL⟩ := hc q k
  have key : ∀ g : ℕ → ST1.Sphere ≃ₜ ST1.Sphere, TendstoUniformly (fun n => g n) (Homeomorph.refl ST1.Sphere) atTop →
      (∀ n, extremalLength roundArea (testFam (N.trans (g n)) q k) = extremalLength roundArea (testFam (f (s n)) q k)) →
      P1384.low P1384.base q k ≤ L := by
    intro g hg he
    have h1 := ((P1384.rings_of_tendsto hM hg).comp hN).liminf q k
    simp only [he] at h1
    exact h1.trans_eq (hL.comp hs.tendsto_atTop).liminf_eq
  have hsym : ∀ n, N.trans (N.symm.trans (f (s n))) = f (s n) := fun n => by ext z; simp
  have hL' : P1384.low P1384.base q k ≤ L := by
    rcases hu with hu | hu
    · exact key (fun n => N.symm.trans (f (s n))) hu fun n => by rw [hsym]
    · refine key (fun n => (N.symm.trans (f (s n))).trans P703.conjSphere) hu fun n => ?_
      have e : N.trans ((N.symm.trans (f (s n))).trans P703.conjSphere) = (f (s n)).trans P703.conjSphere := by
        ext z; simp
      rw [e]
      exact P1386.val_conj (f (s n)) q k
  exact (hL'.trans_eq hL.liminf_eq.symm).trans (le_iSup (fun k => liminf (fun j =>
    extremalLength roundArea (testFam (f j) q k)) atTop) k)

/-- Exactly n edges: from the round values in the chart `marks` to the charts of the stages. -/
theorem unit_near {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface (.unit n) y) (hT : ∀ j, T.length 0 j = 1) (hl : HasSurfaceLimits y T)
    (h : ∀ᵐ ω ∂y.primary.law, P1386.IsRound (P1386.marksChart y ω)) :
    ∀ᵐ ω ∂y.primary.law, P1386.Near (P1386.marksChart y ω) (Homeomorph.refl _) := by
  filter_upwards [P1386.marks_conv hT hl, h, P703.surface_marks hy, P1386.places_tendsto hy] with ω h1 h2 h5 h6
  refine P1600.near_of_round
    (a := fun j i => S16.prescribedNormalization (y.sphere ω).1.2 (P1386.places y ω j i)) (fun i => ?_) (fun j i => ?_) h1 h2
  · have := ((S16.prescribedNormalization (y.sphere ω).1.2).continuous.tendsto _).comp (h6 i)
    rwa [P1386.prescribed_marks h5 i] at this
  · change primaryCoordinate y.primary ω j ((S16.prescribedNormalization _).symm (S16.prescribedNormalization _ _)) = _
    rw [Homeomorph.symm_apply_apply]; exact P1386.places_spec y ω j i

/-- **`P542.Gap4`** from named earlier statements. The constant c' is absolute. -/
theorem Gap4_of (hfam : CriticalFK.I01.SurfaceFamilyExists) (h27 : CriticalFK.I01.L7_27_actual)
    (h84 : CriticalFK.I01.C8_4b) (h82 : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) : CriticalFK.P542.Gap4 := by
  intro P T hP hlim hTp hT
  obtain ⟨Ω, m, -, w, r, hr, hw, hsc⟩ := hfam (fun _ => P) (fun _ => T) fun _ => ⟨hP, hlim, hTp⟩
  obtain ⟨hw1, hwT, hwl, -, -⟩ := hw 0
  have hT' : ∀ j, (T.restrict r).length 0 j = 1 := fun j => hT (r j)
  refine ⟨Ω, m, w 0, r, hr, hw1, (hsc 0).2, (hsc 0).1, hwl, fun _ _ => ⟨fun _ => P1384.base (3 / 2), fun R _ =>
    ⟨P1384.base_pos _ (by norm_num), ?_⟩⟩⟩
  intro n Ω' _ y hy hys hyl
  have hy' : IsSurface (.unit n) y := hy
  have h1 := P1386.round_transfer h27 (P589.FieldInputMeasurable_of hc) hw1 hy' hwT hT' hwl hyl ((hsc 0).1.trans hys.symm)
    (P1386.free_round h84 h82 hc hw1 (hsc 0).2 hwT hT' hwl)
  filter_upwards [unit_near hy' hT' hyl h1, surface_tendsto hT' hyl] with ω h2 h3
  rintro ⟨q, ⟨-, z, s, k, hz, hf⟩, hlt⟩
  rw [surface_lower _ _ hT'] at hlt
  exact absurd hlt (not_lt.2 ((base_le_low hz.1 hf).trans
    (lower_of_near (P1386.prescribed_mobius (y.sphere ω).1.2) h3 h2 q k)))

end CriticalFK.P1635
#print axioms CriticalFK.P1635.Gap4_of
