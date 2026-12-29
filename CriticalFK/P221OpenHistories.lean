import CriticalFK.P221ShieldAlignment
import CriticalFK.P221PointOrigins
import CriticalFK.P221PointSublevels

/-! A finite shield cover gives finite whole depth histories on an open
neighborhood, with one common even origin. Shield interiors themselves may
be arbitrary sets. Closed hulls supply the neighborhood. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11 P220

theorem finite_entries_with_common_origin {σ ι : Type*}
    (a : σ → ι → ℕ) (b : σ → ℕ) (i₀ : ι)
    (hwithin : (range (fun s i => (a s i : ℤ) - a s i₀)).Finite)
    (hbetween : (range (fun s => (a s i₀ : ℤ) - b s)).Finite) :
    (range (fun s i => (a s i : ℤ) - evenOrigin (b s))).Finite := by
  have hmod : (range (fun s => b s % 2)).Finite :=
    (finite_Iio 2).subset (by rintro _ ⟨s, rfl⟩; exact Nat.mod_lt _ two_pos)
  apply ((hwithin.prod (hbetween.prod hmod)).image
    (fun v : (ι → ℤ) × ℤ × ℕ => fun i => v.1 i + v.2.1 + v.2.2)).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨((fun i => (a s i : ℤ) - a s i₀), (a s i₀ : ℤ) - b s, b s % 2),
    ⟨mem_range_self s, mem_range_self s, mem_range_self s⟩, ?_⟩
  funext i
  have := Nat.mod_add_div (b s) 2
  dsimp [evenOrigin]
  omega

theorem finite_shield_profiles_common_origin {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (A B : SharedShield)
    (hA : ShieldGeometry J A) (hB : ShieldGeometry J B)
    {U : Set Sph} (hAU : A.comparison ⊆ U) (hBU : B.comparison ⊆ U)
    (hproper : U ≠ univ)
    (hinter : (protectedHull (shieldTrace A) A.comparison ∩
      protectedHull (shieldTrace B) B.comparison).Nonempty)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (B.at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    (range (pointDepthProfile d J roots B (fun s =>
      evenOrigin (d (comparisonWalls (J s)) (roots s) (A.vertex s 0)).toNat))).Finite := by
  apply finite_pointDepthProfiles_at_origin hd J roots B hB hBU hfol hsep hfin
  exact finite_entries_with_common_origin
    (fun s i => (d (comparisonWalls (J s)) (roots s) (B.vertex s i)).toNat)
    (fun s => (d (comparisonWalls (J s)) (roots s) (A.vertex s 0)).toNat) 0
    (finite_shieldDifferences hd J roots B hB)
    (finite_intersecting_shield_differences hd J roots A B hA hB hAU hBU hproper
      hinter (fun s => hfol 0 s) hfin)

theorem open_histories_of_finite_shields {I : Type*} [Finite I]
    {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : I → SharedShield)
    (hgeom : ∀ i, ShieldGeometry J (H i))
    {U V : Set Sph} (hV : IsOpen V) (hU : ∀ i, (H i).comparison ⊆ U)
    (hproper : U ≠ univ)
    (hfol : ∀ s t, Follows U (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hsep : ∀ i s, SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) ((H i).at s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤)
    (hcover : ∀ s j, wallTrace (comparisonWalls (J s)) j ∩ V ⊆ ⋃ i, (H i).inside)
    {z : Sph} (hz : z ∈ V) :
    ∃ O : Set Sph, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧
      ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
        (range (fun s n => wallSublevel d (J s) (roots s) (origins s) n ∩ O)).Finite := by
  let hull (i : I) := protectedHull (shieldTrace (H i)) (H i).comparison
  let O := V ∩ ⋂ i, if z ∈ hull i then univ else (hull i)ᶜ
  have hO : IsOpen O := hV.inter (isOpen_iInter_of_finite fun i => by
    by_cases hi : z ∈ hull i
    · simp [hi]
    · simpa [hi] using (protectedHull_closed (shieldTrace_closed (H i))).isOpen_compl)
  have hzO : z ∈ O := ⟨hz, mem_iInter.mpr fun i => by
    by_cases hi : z ∈ hull i <;> simp [hi]⟩
  have hOV : O ⊆ V := inter_subset_left
  have hactive {i : I} {x : Sph} (hx : x ∈ O) (hxi : x ∈ (H i).inside) :
      z ∈ hull i := by
    by_contra hi
    have hno : x ∉ hull i := by simpa [hi] using mem_iInter.mp hx.2 i
    exact hno (shield_inside_hull (hgeom i) hxi)
  refine ⟨O, hO, hzO, hOV, ?_⟩
  by_cases hex : ∃ i, z ∈ hull i
  · obtain ⟨i₀, hi₀⟩ := hex
    let origin : ℕ → ℤ := fun s => evenOrigin
      (d (comparisonWalls (J s)) (roots s) ((H i₀).vertex s 0)).toNat
    refine ⟨origin, fun _ => evenOrigin_even _, ?_⟩
    let A := {i : I // z ∈ hull i}
    have hprofiles (i : A) : (range (pointDepthProfile d J roots (H i.val) origin)).Finite :=
      finite_shield_profiles_common_origin hd J roots (H i₀) (H i.val)
        (hgeom i₀) (hgeom i.val) (hU i₀) (hU i.val) hproper
        ⟨z, hi₀, i.property⟩ hfol (hsep i.val) hfin
    have hall : (range (fun (s : ℕ) (i : A) =>
        pointDepthProfile d J roots (H i.val) origin s)).Finite := by
      apply (Set.Finite.pi' hprofiles).subset
      rintro _ ⟨s, rfl⟩ i
      exact mem_range_self s
    apply (hall.image (fun f : A → ParityPoint → Option ℤ =>
      fun n => (⋃ i, pointSublevelFromProfile (f i) n) ∩ O)).subset
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ⟨s, rfl⟩, ?_⟩
    funext n
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, hxO⟩
      rw [pointSublevel_eq_wallSublevel] at hi
      exact ⟨hi.1, hxO⟩
    · rintro ⟨hx, hxO⟩
      obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover s j ⟨hxj, hOV hxO⟩)
      refine ⟨⟨⟨i, hactive hxO hxi⟩, ?_⟩, hxO⟩
      rw [pointSublevel_eq_wallSublevel]
      exact ⟨hx, hxi⟩
  · refine ⟨fun _ => 0, by simp, ?_⟩
    apply (finite_singleton (fun _ : ℤ => (∅ : Set Sph))).subset
    rintro _ ⟨s, rfl⟩
    apply mem_singleton_iff.mpr
    funext n
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxO⟩
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover s j ⟨hxj, hOV hxO⟩)
    exact hex ⟨i, hactive hxO hxi⟩

end CriticalFK.P221
