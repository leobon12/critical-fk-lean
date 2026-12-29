import CriticalFK.P221PointDepths

/-! Exact wall sublevels on arbitrary shield interiors, recovered from
parity-separated point profiles. No openness of the protected set is used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11 P220

def pointSublevelFromProfile (f : ParityPoint → Option ℤ) (n : ℤ) : Set Sph :=
  {z | ∃ b k, f (b, z) = some k ∧ k ≤ n}

theorem pointDepth_attained {d : DepthReader} {J : S10.AuxiliaryField}
    {root : ℕ} {w : ParityPoint} (hw : pointDepth d J root w < ⊤) :
    ∃ i, i % 2 = w.1.val ∧ w.2 ∈ wallTrace (comparisonWalls J) i ∧
      d (comparisonWalls J) root i = pointDepth d J root w := by
  have hn : Nonempty {i : ℕ // i % 2 = w.1.val ∧
      w.2 ∈ wallTrace (comparisonWalls J) i} := by
    obtain ⟨i, _⟩ := iInf_lt_iff.mp hw
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf (fun i : {i : ℕ // i % 2 = w.1.val ∧
    w.2 ∈ wallTrace (comparisonWalls J) i} => d (comparisonWalls J) root i.val)
  exact ⟨i.val, i.property.1, i.property.2, hi⟩

theorem pointSublevel_eq_wallSublevel (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (n : ℤ) :
    pointSublevelFromProfile (pointDepthProfile d J roots H origins s) n =
      wallSublevel d (J s) (roots s) (origins s) n ∩ H.inside := by
  ext z
  constructor
  · rintro ⟨b, k, hk, hkn⟩
    unfold pointDepthProfile at hk
    split_ifs at hk with hw
    obtain ⟨i, _, hzi, hi⟩ := pointDepth_attained hw.2
    refine ⟨mem_iUnion₂.mpr ⟨i, ⟨hi ▸ hw.2, ?_⟩, hzi⟩, hw.1⟩
    rw [hi, Option.some.inj hk]
    exact hkn
  · rintro ⟨hz, hzH⟩
    obtain ⟨i, ⟨hfin, hbound⟩, hzi⟩ := mem_iUnion₂.mp hz
    let b : Fin 2 := ⟨i % 2, Nat.mod_lt _ two_pos⟩
    have hle : pointDepth d (J s) (roots s) (b, z) ≤
        d (comparisonWalls (J s)) (roots s) i :=
      iInf_le _ (⟨i, rfl, hzi⟩ : {j : ℕ // j % 2 = b.val ∧
        z ∈ wallTrace (comparisonWalls (J s)) j})
    have hf := hle.trans_lt hfin
    have hnat := ENat.toNat_le_toNat hle (ne_of_lt hfin)
    refine ⟨b, _, ite_eq_left ⟨hzH, hf⟩, ?_⟩
    exact (sub_le_sub_right (Int.ofNat_le.mpr hnat) _).trans hbound

theorem finite_protected_wallSublevels {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hgeom : ShieldGeometry J H) {U : Set Sph} (hU : H.comparison ⊆ U)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s n => wallSublevel d (J s) (roots s) (origins s) n ∩ H.inside)).Finite := by
  obtain ⟨origins, heven, hf⟩ := finite_pointDepthProfiles hd J roots H hgeom hU hfol hsep hfin
  refine ⟨origins, heven, ?_⟩
  apply (hf.image pointSublevelFromProfile).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨_, ⟨s, rfl⟩, funext (fun n => ?_)⟩
  exact pointSublevel_eq_wallSublevel d J roots H origins s n

/-- One lower cutoff works simultaneously for every copy, including at
points of the protected set which lie on no nontrivial protected arc. -/
theorem point_sublevels_empty_below
    (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (origins : ℕ → ℤ)
    (hf : (range (pointDepthProfile d J roots H origins)).Finite) :
    ∃ lower : ℤ, ∀ s n, n < lower →
      wallSublevel d (J s) (roots s) (origins s) n ∩ H.inside = ∅ := by
  obtain ⟨reps, hreps⟩ := finite_range_representatives _ hf
  obtain ⟨upper, hupper⟩ := (reps.finite_toSet.image origins).bddAbove
  refine ⟨-upper, ?_⟩
  intro s n hn
  rw [← pointSublevel_eq_wallSublevel]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨b, k, hk, hkn⟩
  obtain ⟨t, ht, he⟩ := hreps s
  rw [he] at hk
  unfold pointDepthProfile at hk
  split_ifs at hk with hw
  have heq := Option.some.inj hk
  have hle : origins t ≤ upper := hupper ⟨t, ht, rfl⟩
  have hnonneg : (0 : ℤ) ≤ (pointDepth d (J t) (roots t) (b, z)).toNat :=
    Int.natCast_nonneg _
  omega

/-- Finite charts are handled jointly before choosing any representative.
The representative matches all points, parities and relative levels. -/
theorem joint_point_representatives {I : Type*} [Finite I]
    (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : I → SharedShield) (origins : I → ℕ → ℤ)
    (hf : ∀ i, (range (pointDepthProfile d J roots (H i) (origins i))).Finite) :
    ∃ reps : Finset ℕ, ∀ s, ∃ t ∈ reps, ∀ i,
      pointDepthProfile d J roots (H i) (origins i) s =
        pointDepthProfile d J roots (H i) (origins i) t := by
  have hfinite : (range (fun s i => pointDepthProfile d J roots (H i) (origins i) s)).Finite := by
    apply (Set.Finite.pi' hf).subset
    rintro _ ⟨s, rfl⟩ i
    exact mem_range_self s
  obtain ⟨reps, hreps⟩ := finite_range_representatives _ hfinite
  refine ⟨reps, ?_⟩
  intro s
  obtain ⟨t, ht, he⟩ := hreps s
  exact ⟨t, ht, fun i => congrFun he i⟩

/-- Only the local-wall and validity clauses are used; compatibility of
opposite parities and local equality of real fields are unnecessary here. -/
theorem conditional_follows_of (hl : S10.P6_1_local) (hg : S10.P6_1_geometry)
    (U : Window) (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U), ∀ᵐ J ∂κ x,
      ∀ s t, Follows (onSphere U) (comparisonWalls (J s)) (comparisonWalls (J t)) := by
  filter_upwards [conditional_sameLocalWalls hl U κ hκ,
    ae_conditional_copies U κ hκ _ hg] with x hlocal hgeom
  filter_upwards [hlocal, hgeom] with J hlocal hgeom
  intro s t
  exact follows_comparison (P209.isOpen_onSphere U)
    (hgeom s).2.2 (hgeom t).2.2 (hlocal s t)

/-- The extra named geometric input is explicit. It supplies valid wall
systems and is not one of the current direct P6.11 inputs. -/
theorem protected_wallSublevels_of (hl : S10.P6_1_local) (hg : S10.P6_1_geometry) :
    ForComparisons fun d J roots K U =>
      ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
        ∀ H ∈ shields, ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
          (range (fun s n => wallSublevel d (J s) (roots s) (origins s) n ∩ H.inside)).Finite := by
  intro d hd K U p q hb κ hκ
  filter_upwards [conditional_follows_of hl hg U κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr z hz V B A hA H hH
  obtain ⟨h1, h2, _⟩ := hA.2.2.2.2.2.1 H hH
  refine finite_protected_wallSublevels hd J roots H h2 (U := onSphere U) ?_ hJ
    (hA.2.2.2.2.2.2.2.1 H hH) hA.2.2.2.2.2.2.2.2
  exact h1.trans (image_mono (subset_closure.trans hA.2.2.2.1))

end CriticalFK.P221
