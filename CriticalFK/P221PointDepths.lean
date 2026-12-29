import CriticalFK.P220Relative
import CriticalFK.P221WallSublevels

/-! Pointwise depth profiles keep the two parities separate. They apply on
arbitrary protected sets, including boundary points where no open arc lies
inside the set. This avoids imposing openness on `SharedShield.inside`. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11 P220

abbrev ParityPoint := Fin 2 × Sph

def pointDepth (d : DepthReader) (J : S10.AuxiliaryField) (root : ℕ)
    (w : ParityPoint) : ℕ∞ :=
  ⨅ j : {j : ℕ // j % 2 = w.1.val ∧ w.2 ∈ wallTrace (comparisonWalls J) j},
    d (comparisonWalls J) root j.val

def pointEntryDistance (S : S10.WallSystem) (H : Shield)
    (i : Fin (H.size + 1)) (w : ParityPoint) : ℕ∞ :=
  ⨅ j : {j : ℕ // j % 2 = w.1.val ∧ w.2 ∈ wallTrace S j},
    shieldDistance S H i (j.val, w.2)

theorem pointDepth_eq_minimum {d : DepthReader} (hd : IsGraphDepth d)
    (J : S10.AuxiliaryField) (root : ℕ) (H : Shield)
    (hH : H.Valid (comparisonWalls J))
    (hsep : SameWallInterception (comparisonWalls J) (d (comparisonWalls J) root) H)
    (w : ParityPoint) (hw : w.2 ∈ H.inside) :
    pointDepth d J root w = ⨅ i, d (comparisonWalls J) root (H.arcs i).vertex +
      pointEntryDistance (comparisonWalls J) H i w := by
  unfold pointDepth
  conv_lhs =>
    arg 1
    ext j
    rw [depth_eq_shieldMinimum hd (comparisonWalls J) root H hH hsep
      (j.val, w.2) ⟨hw, j.property.2⟩]
  simp only [shieldMinimum, pointEntryDistance, ENat.add_iInf]
  exact iInf_comm

theorem pointEntryDistance_le {U : Set Sph} {S T : S10.WallSystem}
    (h : Follows U S T) {H H' : Shield} (hK : H.comparison ⊆ U)
    (hcmp : H.comparison = H'.comparison)
    {i : Fin (H.size + 1)} {i' : Fin (H'.size + 1)}
    (harc : (H.arcs i).arc = (H'.arcs i').arc)
    (hpar : (H'.arcs i').vertex % 2 = (H.arcs i).vertex % 2)
    (hT : (H'.arcs i').arc.trace ⊆ wallTrace T (H'.arcs i').vertex)
    {w : ParityPoint} (hw : w.2 ∈ H.comparison) :
    pointEntryDistance T H' i' w ≤ pointEntryDistance S H i w := by
  apply le_iInf
  rintro ⟨j, hj, hwj⟩
  obtain ⟨j', hj', hwj'⟩ := h.point hwj (hK hw)
  apply (iInf_le _ (⟨j', hj'.trans hj, hwj'⟩ :
    {j : ℕ // j % 2 = w.1.val ∧ w.2 ∈ wallTrace T j})).trans
  apply le_iInf
  rintro ⟨z, hz⟩
  have hz' : z ∈ (H'.arcs i').arc.trace := by rw [← harc]; exact hz
  apply (iInf_le _ (⟨z, hz'⟩ : {z : Sph // z ∈ (H'.arcs i').arc.trace})).trans
  rw [← hcmp]
  exact h.distance hK ⟨rfl, hpar, hT hz'⟩ ⟨rfl, hj', hwj'⟩

theorem pointDepth_finite_iff (d : DepthReader) (J : S10.AuxiliaryField)
    (root : ℕ) (w : ParityPoint)
    (hf : ∀ i, (comparisonWalls J i).isSome → d (comparisonWalls J) root i < ⊤) :
    pointDepth d J root w < ⊤ ↔
      ∃ j, j % 2 = w.1.val ∧ w.2 ∈ wallTrace (comparisonWalls J) j := by
  constructor
  · intro h
    obtain ⟨j, _⟩ := iInf_lt_iff.mp h
    exact ⟨j.val, j.property⟩
  · rintro ⟨j, hj, hw⟩
    obtain ⟨W, hW, _⟩ := wallTrace_some hw
    exact (iInf_le _ (⟨j, hj, hw⟩ : {j : ℕ // j % 2 = w.1.val ∧
      w.2 ∈ wallTrace (comparisonWalls J) j})).trans_lt (hf j (by simp [hW]))

def pointDepthProfile (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (w : ParityPoint) : Option ℤ :=
  if w.2 ∈ H.inside ∧ pointDepth d (J s) (roots s) w < ⊤ then
    some (((pointDepth d (J s) (roots s) w).toNat : ℤ) - origins s) else none

/-- One finite set of complete point-depth profiles, with presence retained.
The input correspondence is for actual local routes, not remote connectivity. -/
theorem finite_pointDepthProfiles {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hgeom : ShieldGeometry J H) {U : Set Sph} (hU : H.comparison ⊆ U)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (pointDepthProfile d J roots H origins)).Finite := by
  have hdiff := finite_shieldDifferences hd J roots H hgeom
  have harc (s : ℕ) (i : Fin (H.size + 1)) :
      (H.arcs i).trace ⊆ wallTrace (comparisonWalls (J s)) (H.vertex s i) :=
    ((hgeom.1 s).2 i).1.1
  have hfinite (s : ℕ) (i : Fin (H.size + 1)) :
      d (comparisonWalls (J s)) (roots s) (H.vertex s i) < ⊤ := by
    obtain ⟨W, hW, _⟩ := wallTrace_some (harc s i (curve_start_mem _))
    exact hfin s _ (by simp [hW])
  let entries : ℕ → Fin (H.size + 1) → ℕ :=
    fun s i => (d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat
  let costs := fun s i w => pointEntryDistance (comparisonWalls (J s)) (H.at s) i w
  have hio : H.inside ⊆ H.comparison := (hgeom.1 0).1
  have hrep (s : ℕ) (w : ParityPoint) (hw : w.2 ∈ H.inside) :
      pointDepth d (J s) (roots s) w = minPlus (entries s) (costs s) w := by
    rw [pointDepth_eq_minimum hd _ _ _ (hgeom.1 s) (hsep s) w hw]
    apply iInf_congr
    intro i
    change d (comparisonWalls (J s)) (roots s) (H.vertex s i) + _ =
      ((d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat : ℕ∞) + _
    rw [ENat.natCast_toNat (hfinite s i).ne]
  have hsupport (s t : ℕ) (w : ParityPoint) (hw : w.2 ∈ H.inside)
      (hf : pointDepth d (J s) (roots s) w < ⊤) :
      pointDepth d (J t) (roots t) w < ⊤ := by
    obtain ⟨j, hj, hwj⟩ := (pointDepth_finite_iff d _ _ w (hfin s)).mp hf
    obtain ⟨j', hj', hwj'⟩ := (hfol s t).point hwj (hU (hio hw))
    exact (pointDepth_finite_iff d _ _ w (hfin t)).mpr ⟨j', hj'.trans hj, hwj'⟩
  have hcost (s t : ℕ) (hst : ∀ i, H.vertex s i % 2 = H.vertex t i % 2)
      (i) (w : ParityPoint) (hw : w.2 ∈ H.inside) : costs s i w = costs t i w := by
    apply le_antisymm
    · exact pointEntryDistance_le (H := H.at t) (H' := H.at s) (hfol t s) hU
        rfl rfl (hst i) (harc s i) (hio hw)
    · exact pointEntryDistance_le (H := H.at s) (H' := H.at t) (hfol s t) hU
        rfl rfl (hst i).symm (harc t i) (hio hw)
  refine ⟨fun s => evenOrigin (entries s 0), fun s => evenOrigin_even _, ?_⟩
  have hcode : (range fun s => ((fun i => (entries s i : ℤ) - evenOrigin (entries s 0)),
      (fun i => (⟨H.vertex s i % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)))).Finite :=
    ((finite_normalized_entries entries 0 hdiff).prod
      (finite_univ (α := Fin (H.size + 1) → Fin 2))).subset
      (by rintro _ ⟨s, rfl⟩; exact ⟨mem_range_self s, mem_univ _⟩)
  apply finite_range_of_same_fibers _ _ hcode
  intro s t hst
  have h1 := congrArg Prod.fst hst
  have h2 : ∀ i, H.vertex s i % 2 = H.vertex t i % 2 := fun i =>
    congrArg Fin.val (congrFun (congrArg Prod.snd hst) i)
  funext w
  by_cases hp : w.2 ∈ H.inside ∧ pointDepth d (J s) (roots s) w < ⊤
  · have hp' := And.intro hp.1 (hsupport s t w hp.1 hp.2)
    simp only [pointDepthProfile, ite_eq_left hp, ite_eq_left hp']
    congr 1
    rw [hrep s w hp.1, hrep t w hp.1]
    have he : minPlus (entries t) (costs t) w = minPlus (entries t) (costs s) w :=
      iInf_congr fun i => by rw [hcost s t h2 i w hp.1]
    have ht := (hrep t w hp.1) ▸ hp'.2
    rw [he] at ht ⊢
    exact minPlus_normalized _ _ _ _ (costs s) (fun i => congrFun h1 i) w
      ((hrep s w hp.1) ▸ hp.2) ht
  · have hp' : ¬ (w.2 ∈ H.inside ∧ pointDepth d (J t) (roots t) w < ⊤) :=
      fun ht => hp ⟨ht.1, hsupport t s w ht.1 ht.2⟩
    simp only [pointDepthProfile, ite_eq_right hp, ite_eq_right hp']

end CriticalFK.P221
