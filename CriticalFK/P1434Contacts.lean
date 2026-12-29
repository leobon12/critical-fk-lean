import CriticalFK.P1434Final
import CriticalFK.P1434Area
import CriticalFK.P1434Separation

/-! P1434: from large perimeters to definite areas, and the repaired `U10_10_nonconstant`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1434

/-- **Contacts with two loops with definite areas on both sides**, size by size. -/
theorem AreaContacts_of (hP : S19.P10_6) (hL : S19.L10_7) (h1 : S09.C5_19)
    (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) (h5 : S03.E3_1b) :
    AreaContacts := by
  intro K h hh η hη
  have hc := P1259.CentralExists_of h1 h2 h3 h4
  obtain ⟨ρ, hρ, hm⟩ := marks_central hc hP hL
    (A₀ := fun ρ p => Thin ρ (h/2) p) (fun θ hθ => thin_words (half_pos hh) hθ) K (η/3) (by positivity)
  obtain ⟨C, hC, hhigh⟩ := high_central hc hP hL K (η/3) (by positivity)
  set E := Real.exp (-(K+1:ℝ))
  have hE : 0 < E := Real.exp_pos _
  set α := ρ * E
  set β := max α (8*(ρ*C))
  have hα : 0 < α := by positivity
  obtain ⟨e, he, harea⟩ := areas_definite h5 hα (le_max_left α (8*(ρ*C))) (show 0 < η/3 by positivity)
  refine ⟨e, he, ?_⟩
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (budget_large (4/h) (by positivity))
  have hB := B_large (((p₀:ℝ) + 1) / E)
  filter_upwards [hm, hhigh, harea, (tendsto_add_atTop_nat 1).eventually hB] with n hm hhigh harea hB
  refine (measure_mono (t := {x | ∃ z ∈ P1259.sphereBalancedCodes x, (I01.originalTrunk x.1 z).band ≤ K ∧
        (S19.balancedSegment z.1).word ∈ Thin ρ (h/2) z.1.perimeter} ∪
      ({x | ∃ z ∈ P1259.sphereBalancedCodes x, (I01.originalTrunk x.1 z).band ≤ K ∧
        C * S03.B (n+1) < z.1.perimeter} ∪ {x | Lopsided α β e x.1.1})) ?_).trans ?_
  · rintro x ⟨i, hb, a, b, ha, hab, hbl, hno⟩
    obtain ⟨z, hz, hzi⟩ := List.mem_map.mp (List.getElem_mem (l := I01.sphereTrunks x) i.2)
    change (I01.sphereTrunks x)[i.1].band ≤ K at hb
    change b ≤ (I01.sphereTrunks x)[i.1].lifetime at hbl
    change ¬ P1434.AreaPair x (I01.sphereTrunks x)[i.1] a b _ at hno
    rw [← hzi] at hb hbl hno
    by_contra hout
    simp only [mem_union, not_or] at hout
    obtain ⟨o1, o2, o3⟩ := hout
    have hw : (S19.balancedSegment z.1).word ∉ Thin ρ (h/2) z.1.perimeter := fun h => o1 ⟨z, hz, hb, h⟩
    have hup : (z.1.perimeter : ℝ) ≤ C * S03.B (n+1) := by
      by_contra h; exact o2 ⟨z, hz, hb, not_le.1 h⟩
    have hpos := (P1253.sphere_good P503.DiskEncoding_of x z hz).2
    have hlev : S03.B (n+1) * E < z.1.perimeter := P1259.level_of_band (P1259.B_nonneg _) hpos hb
    have hB0 : 0 < S03.B (n+1) := lt_of_lt_of_le (by positivity) hB
    have hbig : 4 ≤ h * F14.segmentBudget z.1.perimeter := by
      have h5 : ((p₀:ℝ) + 1) < z.1.perimeter := ((div_le_iff₀ hE).1 hB).trans_lt hlev
      have h6 : p₀ ≤ z.1.perimeter := by
        have : (p₀:ℝ) ≤ z.1.perimeter := by linarith
        exact_mod_cast this
      have h7 := (div_le_iff₀ hh).1 (hp₀ _ h6)
      linarith
    obtain ⟨j, l, h5, h6, h7⟩ := two_of_not_thin ha hab hbl hbig hw
    obtain ⟨t, u, h8, s1, s2, c1, c2⟩ := two_loops P503.DiskEncoding_of x z hz h5 h6 h7
    -- the interfaces of size `ρ p` have definite areas
    have area : ∀ L, Sized (ST1.representative x.1.1) (ρ * z.1.perimeter) L →
        e ≤ S03.blueArea (ST1.representative x.1.1) L ∧
          S03.blueArea (ST1.representative x.1.1) L ≤ 1 - e := by
      intro L hs
      by_contra hc
      refine o3 ⟨L, (le_div_iff₀ hB0).2 (le_trans ?_ hs.1.1), (div_le_iff₀ hB0).2 (hs.1.2.trans ?_), hc⟩
      · calc α * S03.B (n+1) = ρ * (S03.B (n+1) * E) := by simp only [α]; ring
          _ ≤ _ := by gcongr
      · calc 8 * (ρ * z.1.perimeter) ≤ 8 * (ρ * (C * S03.B (n+1))) := by gcongr
          _ = 8*(ρ*C) * S03.B (n+1) := by ring
          _ ≤ β * S03.B (n+1) := by gcongr; exact le_max_right _ _
    obtain ⟨a1, a2⟩ := area _ s1
    obtain ⟨a3, a4⟩ := area _ s2
    exact hno ⟨t, u, ⟨h8, a1, a2, a3, a4⟩, c1, c2⟩
  · refine (measure_union_le _ _).trans ((add_le_add hm ((measure_union_le _ _).trans
      (add_le_add hhigh harea))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The corrected `I01.U10_10_nonconstant`, under the name of the repair. -/
theorem Nonconstant_of (hP : S19.P10_6) (hL : S19.L10_7) (h1 : S09.C5_19)
    (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) (h5 : S03.E3_1b)
    (h6 : I01.CommonExtractionExists) (h7 : I01.P8_5) (h8 : ST4.T1_1) : P1434.Nonconstant :=
  P1434.nonconstant_of_contacts (AreaContacts_of hP hL h1 h2 h3 h4 h5) (P1434.Separation_of h6 h7 h8)

end CriticalFK.P1434
