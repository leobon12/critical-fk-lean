import CriticalFK.P221LocalSupport
import CriticalFK.P220LocalWalls

/-! Common support follows from the earlier local-wall statement, also for
the arbitrary couplings in `ForComparisons`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem occurs_comparisonWalls_iff (J : S10.AuxiliaryField) (W : S10.Wall) :
    S10.Occurs (comparisonWalls J) W ↔ ∃ p, S10.Occurs (S10.walls p J) W := by
  constructor
  · rintro ⟨n, hn⟩
    unfold comparisonWalls at hn
    split_ifs at hn with he
    · exact ⟨true, n / 2, hn⟩
    · exact ⟨false, n / 2, hn⟩
  · rintro ⟨p, n, hn⟩
    cases p
    · refine ⟨2 * n + 1, ?_⟩
      have hm : (2 * n + 1) % 2 = 1 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simpa [comparisonWalls, hm, hd] using hn
    · refine ⟨2 * n, ?_⟩
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simpa [comparisonWalls, hm, hd] using hn

theorem localPortion_comparisonWalls_iff (U : Set Sph) (J : S10.AuxiliaryField)
    (a : DirectedPortion) (c : ℤ) (left : Set Sph) :
    S10.LocalPortion U (comparisonWalls J) a c left ↔
      ∃ p, S10.LocalPortion U (S10.walls p J) a c left := by
  constructor
  · rintro ⟨ha, hU, W, hW, hr⟩
    obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp hW
    exact ⟨p, ha, hU, W, hp, hr⟩
  · rintro ⟨p, ha, hU, W, hW, hr⟩
    exact ⟨ha, hU, W, (occurs_comparisonWalls_iff J W).mpr ⟨p, hW⟩, hr⟩

theorem sameLocalWalls_comparison {U : Set Sph} {J K : S10.AuxiliaryField}
    (h : ∀ p, S10.SameLocalWalls U (S10.walls p J) (S10.walls p K)) :
    S10.SameLocalWalls U (comparisonWalls J) (comparisonWalls K) := by
  intro a c left
  simp only [localPortion_comparisonWalls_iff]
  exact exists_congr fun p => h p a c left

theorem localPortion_mono {U V : Set Sph} (hUV : U ⊆ V)
    {S : S10.WallSystem} {a : DirectedPortion} {c : ℤ} {left : Set Sph}
    (h : S10.LocalPortion U S a c left) : S10.LocalPortion V S a c left := by
  obtain ⟨ha, hi, W, hW, ht, hc, hl⟩ := h
  refine ⟨ha, hi.trans hUV, W, hW, ht, hc, ?_⟩
  intro z hz
  obtain ⟨B, hB, hzB, hBU, he⟩ := hl z hz
  exact ⟨B, hB, hzB, hBU.trans hUV, he⟩

theorem localPortion_shrink {U V : Set Sph} (hU : IsOpen U)
    {S : S10.WallSystem} {a : DirectedPortion} {c : ℤ} {left : Set Sph}
    (hi : a.openTrace ⊆ U) (h : S10.LocalPortion V S a c left) :
    S10.LocalPortion U S a c left := by
  obtain ⟨ha, _, W, hW, ht, hc, hl⟩ := h
  refine ⟨ha, hi, W, hW, ht, hc, ?_⟩
  intro z hz
  obtain ⟨B, hB, hzB, _, he⟩ := hl z hz
  refine ⟨B ∩ U, hB.inter hU, ⟨hzB, hi hz⟩, inter_subset_right, ?_⟩
  rw [← inter_assoc, he, inter_assoc]

theorem sameLocalWalls_mono {U V : Set Sph} (hU : IsOpen U) (hUV : U ⊆ V)
    {S T : S10.WallSystem} (h : S10.SameLocalWalls V S T) :
    S10.SameLocalWalls U S T := by
  intro a c left
  constructor
  · intro ha
    exact localPortion_shrink hU ha.2.1 ((h a c left).mp (localPortion_mono hUV ha))
  · intro ha
    exact localPortion_shrink hU ha.2.1 ((h a c left).mpr (localPortion_mono hUV ha))

/-- L6.10 with the common support derived from `P6_1_local`. -/
def L6_10_supported : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, CommonInternalAt d J roots U z ∨
    ∃ V B shields, ShieldAt d J roots U z V B shields ∧
      ∀ H ∈ shields, RelativeArraysWithSupport d J roots H ∧
        ∀ s, DepthFormula (comparisonWalls (J s))
          (d (comparisonWalls (J s)) (roots s)) (H.at s)

/-- Uses the local-wall clause of P6.1 and all the original shield data of
L6.10. Both named inputs are permitted by the current P6.11 comments. -/
theorem L6_10_supported_of (h : S11.L6_10) (hl : S10.P6_1_local) :
    L6_10_supported := by
  intro d hd K U p q hb κ hκ
  filter_upwards [h d hd K U p q hb κ hκ,
    P220.conditional_sameLocalWalls hl U κ hκ] with x hx hy
  filter_upwards [hx, hy] with J hJ hlocal
  intro roots hr z hz
  rcases hJ roots hr z hz with hi | ⟨V, B, shields, hs, hA⟩
  · exact Or.inl hi
  · refine Or.inr ⟨V, B, shields, hs, ?_⟩
    intro H hH
    refine ⟨relativeArraysWithSupport_of_localWalls hs hH (hA H hH).1 ?_,
      (hA H hH).2⟩
    intro s
    apply sameLocalWalls_mono
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ B.isOpen)
      (image_mono (subset_closure.trans hs.2.2.2.1))
    exact sameLocalWalls_comparison (hlocal s 0)

end CriticalFK.P221
