import CriticalFK.P705Gaps
import CriticalFK.P1466Core
import CriticalFK.P1467Select
import CriticalFK.P1875Metric

/-! P1875: one local kernel of the profiles for all mark-free places (as in `P705Conversion`), and "enclosed by a wall" as a Borel
property of the local field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P705

/-- The window of the prototype place. -/
def big : Window := ⟨Metric.ball 10 8, Metric.isOpen_ball⟩

/-- One kernel Q0 of the local fields gives the profiles in K of the prototype at offset l and those of every place. -/
theorem one_kernel (hL : CompactLocality) (hcomp : I01.OrdinarySurfaceCompanion) (hconv : I01.U8_2_conversion_actual)
    (h87 : I01.P8_7_actual) (h6 : S10.P6_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (hX : I01.WholeWallExhaustion) {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ) (l : ℤ)
    [IsFiniteMeasure (ordinaryFieldLaw x.val)] {K : Set ℂ} (hK : IsCompact K) :
    ∃ Q0 : Kernel (S15.LocalPair big) PassageProfiles, IsMarkovKernel Q0 ∧
      (∀ᵐ ω ∂ordinaryFieldLaw x.val, Enclosed K big (ordinaryFields x.val ω) →
        condDistrib (fun ω : OrdinaryFieldSample Ω => readTests K (ordinaryProfiles x.val ξ l ω.1)) (ordinaryFields x.val)
          (ordinaryFieldLaw x.val) (ordinaryFields x.val ω) = Q0 (S16.localFields big (ordinaryFields x.val ω))) ∧
      ∀ (z a : ℂ), a ≠ 0 → FreeDisk z a 10 8 → ∀ᵐ ω ∂ordinaryFieldLaw x.val,
        Enclosed K big (zoomFields z a (((l:ℝ) - (0:ℤ)) * Real.log 2) (ordinaryFields x.val ω)) →
        condDistrib (fun ω : OrdinaryFieldSample Ω => readMoved z a K (ENNReal.ofReal (S18.weight ξ (l - 0)))
          (ordinaryProfiles x.val ξ 0 ω.1)) (ordinaryFields x.val) (ordinaryFieldLaw x.val) (ordinaryFields x.val ω) =
          Q0 (S16.localFields big (zoomFields z a (((l:ℝ) - (0:ℤ)) * Real.log 2) (ordinaryFields x.val ω))) := by
  obtain ⟨Q0, hQ, hloc⟩ := hL Ω x ξ l K big hK
  refine ⟨Q0, hQ, hloc, fun z a ha hD => ?_⟩
  by_cases hKR : K ⊆ Metric.ball 10 8
  swap
  · exact ae_of_all _ fun ω hw => absurd (enclosed_subset hw) hKR
  let e : ℕ → ℤ := fun e => Nat.casesOn e 0 fun _ => l
  obtain ⟨Ω', _, y, r, w, hr, hy, hw, hid⟩ := hcomp (fun _ => Ω) (fun _ => x.val) ξ e fun _ => x.2.1
  exact moved_kernel_local (BothColours_of hC h9 h6 hX) (WallsLocal_of h6) MovedCompact_holds (marks_conversion hconv) h87 h6.1 hC x.2.1
    (ξ := ξ) (m := 0) (i := l) ha hK hD hKR hr hw
    (hy 0).1 (hy 1).1 (hid 0).2.1 (hid 1).2.1 (hy 1).2.1 (hy 0).2.2.1 (hy 1).2.2.1 (hid 0).1 (hid 1).1 (hid 0).2.2 (hid 1).2.2 hloc

/-- A Borel property of the field which is almost surely a function of the field on U is a Borel property of the latter. -/
theorem local_borel (hW : WallsLocal) {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∃ A : Set (S10.LocalAuxiliaryField U), MeasurableSet A ∧
      ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, Enclosed K U (h, J) ↔ S10.localField U J ∈ A := by
  have := P206.auxiliary_standardBorel
  have := P208.localAuxiliary_standardBorel U
  let _ := upgradeStandardBorel (S10.LocalAuxiliaryField U)
  obtain ⟨E, hE, hE'⟩ := hW.2.2 K U hK
  obtain ⟨G, hG, hGw⟩ := hW.2.1 U
  have hl := P203.measurable_localField U
  -- a Borel conull set on which both facts hold
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hE'.and hG))
  have good {J} (hJ : J ∉ N) : (∀ h : PlaneField, Enclosed K U (h, J) ↔ J ∈ E) ∧ J ∈ G := by
    by_contra h; exact hJ (hsub h)
  have hdis : Disjoint (S10.localField U '' (Nᶜ ∩ E)) (S10.localField U '' (Nᶜ ∩ Eᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨J, ⟨h1, h2⟩, rfl⟩ ⟨J', ⟨h3, h4⟩, he⟩
    refine h4 (((good h3).1 0).1 ?_)
    exact enclosed_of_walls (hGw J (good h1).2 J' (good h3).2 he.symm) (((good h1).1 0).2 h2)
  obtain ⟨A, h1, h2, hA⟩ := ((hN.compl.inter hE).analyticSet_image hl).measurablySeparable
    ((hN.compl.inter hE.compl).analyticSet_image hl) hdis
  refine ⟨A, hA, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with J hJ h
  refine ((good hJ).1 h).trans ⟨fun hJE => h1 ⟨J, ⟨hJ, hJE⟩, rfl⟩, fun hJA => ?_⟩
  by_contra hc
  exact Set.disjoint_left.1 h2 ⟨J, ⟨hJ, hc⟩, rfl⟩ hJA

end CriticalFK.P1875
