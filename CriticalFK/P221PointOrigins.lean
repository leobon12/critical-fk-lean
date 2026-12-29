import CriticalFK.P221PointDepths

/-! Finite point profiles with a prescribed common origin. This is the
same min-plus argument, with the entry normalization supplied explicitly. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11 P220

theorem finite_pointDepthProfiles_at_origin {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hgeom : ShieldGeometry J H) {U : Set Sph} (hU : H.comparison ⊆ U)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ∀ origins : ℕ → ℕ,
      (range (fun s i =>
        ((d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat : ℤ) - origins s)).Finite →
      (range (pointDepthProfile d J roots H (fun s => origins s))).Finite := by
  intro origins hnormalized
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
  have hcode : (range fun s => ((fun i => (entries s i : ℤ) - origins s),
      (fun i => (⟨H.vertex s i % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)))).Finite :=
    (hnormalized.prod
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
