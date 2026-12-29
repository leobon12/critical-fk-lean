import CriticalFK.P220Corr
import CriticalFK.P220LocalWalls
import CriticalFK.P220RelativeArrays

/-! L6.10-relative, p. 100. The local costs of a shield depend on the sample only through
the parities of the walls named by the shield arcs, because all samples see the same
wall portions inside the comparison set. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10

theorem arcEntryDistance_le {U : Set Sph} {S T : WallSystem} (h : Follows U S T)
    {H H' : Shield} (hK : H.comparison ⊆ U)
    (hcmp : H.comparison = H'.comparison)
    {i : Fin (H.size + 1)} {i' : Fin (H'.size + 1)}
    (harc : (H.arcs i).arc = (H'.arcs i').arc)
    (hpar : (H'.arcs i').vertex % 2 = (H.arcs i).vertex % 2)
    (hT : (H'.arcs i').arc.trace ⊆ wallTrace T (H'.arcs i').vertex)
    {a : DirectedPortion} (ha : a.trace ⊆ H.comparison) :
    arcEntryDistance T H' a i' ≤ arcEntryDistance S H a i := by
  apply le_iInf
  rintro ⟨j, hj, hja⟩
  obtain ⟨j', hj', hja'⟩ := h.move a j hja (ha.trans hK)
  apply (iInf_le _ (⟨j', hj, hja'⟩ : {j : ℕ // a.Nontrivial ∧ a.trace ⊆ wallTrace T j})).trans
  apply le_iInf
  rintro ⟨z, hz⟩
  have hz' : z ∈ (H'.arcs i').arc.trace := by rw [← harc]; exact hz
  apply (iInf_le _ (⟨z, hz'⟩ : {z : Sph // z ∈ (H'.arcs i').arc.trace})).trans
  rw [← hcmp]
  exact h.distance hK ⟨rfl, hpar, hT hz'⟩ ⟨rfl, hj', hja' (curve_start_mem a)⟩

theorem relativeArrays_of_follows {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hgeom : ShieldGeometry J H) {U : Set Sph} (hU : H.comparison ⊆ U)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    RelativeArrays d J roots H := by
  have hdiff := finite_shieldDifferences hd J roots H hgeom
  refine ⟨hdiff, ?_⟩
  have harc (s : ℕ) (i : Fin (H.size + 1)) :
      (H.arcs i).trace ⊆ wallTrace (comparisonWalls (J s)) (H.vertex s i) :=
    ((hgeom.1 s).2 i).1.1
  have hocc (s i) (z : Sph) (hz : z ∈ wallTrace (comparisonWalls (J s)) i) :
      d (comparisonWalls (J s)) (roots s) i < ⊤ := by
    obtain ⟨W, hW, _⟩ := wallTrace_some hz
    exact hfin s i (by simp [hW])
  have hfinite (s : ℕ) (i : Fin (H.size + 1)) :
      d (comparisonWalls (J s)) (roots s) (H.vertex s i) < ⊤ :=
    hocc s _ _ (harc s i (curve_start_mem _))
  let entries : ℕ → Fin (H.size + 1) → ℕ :=
    fun s i => (d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat
  let costs := fun s i a => arcEntryDistance (comparisonWalls (J s)) (H.at s) a i
  let P := fun a : DirectedPortion => a.Nontrivial ∧ a.trace ⊆ H.inside ∧
    localArcDepth d (J 0) (roots 0) a < ⊤
  have hio : H.inside ⊆ H.comparison := (hgeom.1 0).1
  have hrep (s : ℕ) (a : DirectedPortion) (ha : a.trace ⊆ H.inside) :
      localArcDepth d (J s) (roots s) a = minPlus (entries s) (costs s) a := by
    rw [localArcDepth_eq_minimum hd _ _ _ (hgeom.1 s) (hsep s) a ha]
    apply iInf_congr
    intro i
    change d (comparisonWalls (J s)) (roots s) (H.vertex s i) + _ =
      ((d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat : ℕ∞) + _
    rw [ENat.natCast_toNat (hfinite s i).ne]
  have hprot (s : ℕ) (a : DirectedPortion) (ha : P a) :
      minPlus (entries s) (costs s) a < ⊤ := by
    rw [← hrep s a ha.2.1]
    obtain ⟨⟨j, hj, hja⟩, _⟩ := iInf_lt_iff.1 ha.2.2
    obtain ⟨j', _, hja'⟩ := (hfol 0 s).move a j hja (ha.2.1.trans (hio.trans hU))
    exact (iInf_le _ (⟨j', hj, hja'⟩ : {j : ℕ // a.Nontrivial ∧
      a.trace ⊆ wallTrace (comparisonWalls (J s)) j})).trans_lt
      (hocc s j' _ (hja' (curve_start_mem a)))
  have hcost (s t : ℕ) (hst : ∀ i, H.vertex s i % 2 = H.vertex t i % 2) (i)
      (a : DirectedPortion) (ha : a.trace ⊆ H.inside) : costs s i a = costs t i a := by
    apply le_antisymm
    · exact arcEntryDistance_le (H := H.at t) (H' := H.at s) (hfol t s) hU rfl rfl (hst i)
        (harc s i) (ha.trans hio)
    · exact arcEntryDistance_le (H := H.at s) (H' := H.at t) (hfol s t) hU rfl rfl
        (hst i).symm (harc t i) (ha.trans hio)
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
  funext a
  by_cases ha : P a
  · have ha' := ha
    dsimp only [P] at ha'
    simp only [ite_eq_left ha']
    rw [hrep s a ha.2.1, hrep t a ha.2.1]
    have he : minPlus (entries t) (costs t) a = minPlus (entries t) (costs s) a :=
      iInf_congr fun i => by rw [hcost s t h2 i a ha.2.1]
    have ht := hprot t a ha
    rw [he] at ht ⊢
    exact minPlus_normalized _ _ _ _ (costs s) (fun i => congrFun h1 i) a (hprot s a ha) ht
  · have ha' := ha
    dsimp only [P] at ha'
    simp only [ite_eq_right ha']

/-- All pathwise consequences of P6.1 which the shields use, for every coupling. -/
structure Sample (U : Window) (J : ExtensionArray) : Prop where
  valid : ∀ s p, ValidSystem p (walls p (J s))
  even_odd : ∀ s, CompatibleSystem (J s) (walls true (J s)) (walls false (J s))
  odd_even : ∀ s, CompatibleSystem (J s) (walls false (J s)) (walls true (J s))
  same : ∀ s t p, SameLocalWalls (onSphere U) (walls p (J s)) (walls p (J t))
  field : ∀ s t, localField U (J s) = localField U (J t)

theorem ae_sample (h : S10.P6_1) (U : Window)
    (κ : Kernel (LocalAuxiliaryField U) ExtensionArray) (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, Sample U J := by
  filter_upwards [conditional_sameLocalWalls h.2.2.1 U κ hκ, conditional_localField U κ hκ,
    ae_conditional_copies U κ hκ _ h.2.2.2.1] with x h1 h2 h3
  filter_upwards [h1, h2, h3] with J h1 h2 h3
  exact ⟨fun s p => (h3 s).2.2 p, fun s => (h3 s).2.1, fun s => (h3 s).1, h1,
    fun s t => (h2 s).trans (h2 t).symm⟩

theorem Sample.follows {U : Window} {J : ExtensionArray} (h : Sample U J) (s t : ℕ) :
    Follows (onSphere U) (comparisonWalls (J s)) (comparisonWalls (J t)) :=
  follows_comparison (P209.isOpen_onSphere U) (h.valid s) (h.valid t) (h.same s t)

/-- Uses `P6_1` only (its local and its geometric clause). -/
theorem L6_10_relative_of (h : S10.P6_1) : S11.L6_10_relative := by
  intro d hd K U p q hb κ hκ
  filter_upwards [ae_sample h U κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr z hz V B A hA H hH
  obtain ⟨h1, h2, _⟩ := hA.2.2.2.2.2.1 H hH
  refine relativeArrays_of_follows hd J roots H h2 (U := onSphere U) ?_ hJ.follows
    (hA.2.2.2.2.2.2.2.1 H hH) hA.2.2.2.2.2.2.2.2
  exact h1.trans (image_mono (subset_closure.trans hA.2.2.2.1))

end CriticalFK.P220
