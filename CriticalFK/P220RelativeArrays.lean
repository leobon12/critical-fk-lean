import CriticalFK.P220Differences
import CriticalFK.P220RelativeAlgebra
import CriticalFK.P220ShieldInterface

/-! Reduction of complete relative arrays to common local costs.
No equality of local costs across conditional samples is assumed implicitly. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

def arcEntryDistance (S : S10.WallSystem) (H : Shield)
    (a : DirectedPortion) (i : Fin (H.size + 1)) : ℕ∞ :=
  ⨅ j : {j : ℕ // a.Nontrivial ∧ a.trace ⊆ wallTrace S j},
    shieldDistance S H i (j.val, a.start)

theorem localArcDepth_eq_minimum {d : DepthReader} (hd : IsGraphDepth d)
    (J : S10.AuxiliaryField) (root : ℕ) (H : Shield)
    (hH : H.Valid (comparisonWalls J))
    (hsep : SameWallInterception (comparisonWalls J) (d (comparisonWalls J) root) H)
    (a : DirectedPortion) (ha : a.trace ⊆ H.inside) :
    localArcDepth d J root a = ⨅ i, d (comparisonWalls J) root (H.arcs i).vertex +
      arcEntryDistance (comparisonWalls J) H a i := by
  unfold localArcDepth
  conv_lhs =>
    arg 1
    ext j
    rw [depth_eq_shieldMinimum hd (comparisonWalls J) root H hH hsep
      (j.val, a.start) ⟨ha (curve_start_mem a), j.property.2 (curve_start_mem a)⟩]
  simp only [shieldMinimum, arcEntryDistance, ENat.add_iInf]
  exact iInf_comm

theorem RelativeArrays_of_common_costs {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hgeom : ShieldGeometry J H)
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s))
    (hfinite : ∀ s i, d (comparisonWalls (J s)) (roots s) (H.vertex s i) < ⊤)
    (hcommon : ∀ s (a : DirectedPortion), a.Nontrivial → a.trace ⊆ H.inside →
      localArcDepth d (J 0) (roots 0) a < ⊤ → ∀ i,
      arcEntryDistance (comparisonWalls (J s)) (H.at s) a i =
        arcEntryDistance (comparisonWalls (J 0)) (H.at 0) a i) :
    RelativeArrays d J roots H := by
  have hdiff := finite_shieldDifferences hd J roots H hgeom
  refine ⟨hdiff, ?_⟩
  let entries : ℕ → Fin (H.size + 1) → ℕ :=
    fun s i => (d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat
  let costs := fun i a => arcEntryDistance (comparisonWalls (J 0)) (H.at 0) a i
  let P := fun a : DirectedPortion => a.Nontrivial ∧ a.trace ⊆ H.inside ∧
    localArcDepth d (J 0) (roots 0) a < ⊤
  have hrep (s : ℕ) (a : DirectedPortion) (ha : P a) :
      localArcDepth d (J s) (roots s) a = minPlus (entries s) costs a := by
    rw [localArcDepth_eq_minimum hd _ _ _ (hgeom.1 s) (hsep s) a ha.2.1]
    apply iInf_congr
    intro i
    change d (comparisonWalls (J s)) (roots s) (H.vertex s i) + _ =
      ((d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat : ℕ∞) + _
    rw [ENat.natCast_toNat (hfinite s i).ne, hcommon s a ha.1 ha.2.1 ha.2.2 i]
  obtain ⟨origins, heven, hrange⟩ := finite_minPlus_arrays 0 (0 : Fin (H.size + 1))
    entries costs P hdiff (fun a ha => (hrep 0 a ha) ▸ ha.2.2)
  refine ⟨origins, heven, ?_⟩
  convert hrange using 1
  congr 1
  funext s a
  by_cases ha : P a
  · have ha' := ha
    dsimp only [P] at ha'
    simp only [P, ite_eq_left ha']
    rw [hrep s a ha]
  · have ha' := ha
    dsimp only [P] at ha'
    simp only [P, ite_eq_right ha']

/-- The difference-vector half of the original universal statement needs
no earlier probabilistic statement. -/
theorem L6_10_differences_of : ForComparisons fun d J roots K U =>
    ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
      ∀ H ∈ shields, (range (shieldDifferences d J roots H)).Finite := by
  intro d hd K U p q hb κ hκ
  filter_upwards [] with x
  filter_upwards [] with J
  intro roots hr z hz V B shields h H hH
  exact finite_shieldDifferences hd J roots H (h.2.2.2.2.2.1 H hH).2.1

end CriticalFK.P220
