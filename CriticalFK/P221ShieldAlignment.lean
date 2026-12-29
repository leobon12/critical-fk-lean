import CriticalFK.P221ShieldBridges
import CriticalFK.P220Corr
import Mathlib.Data.Int.Interval

/-! A bridge in one completion bounds relative shield entry depths in all
completions, even if the chosen shield occurrences change parity. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem followed_bridge_bound {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots a b : ℕ → ℕ) (U : Set Sph) (x y : Sph)
    (hxU : x ∈ U) (hyU : y ∈ U)
    (hfol : ∀ s, P220.Follows U (comparisonWalls (J 0)) (comparisonWalls (J s)))
    (hx : ∀ s, x ∈ wallTrace (comparisonWalls (J s)) (a s))
    (hy : ∀ s, y ∈ wallTrace (comparisonWalls (J s)) (b s))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤)
    (hbridge : localWallDistance (comparisonWalls (J 0)) U (a 0, x) (b 0, y) < ⊤) :
    ∃ N : ℕ, ∀ s, (d (comparisonWalls (J s)) (roots s) (b s)).toNat ≤
      (d (comparisonWalls (J s)) (roots s) (a s)).toNat + N := by
  let M := (localWallDistance (comparisonWalls (J 0)) U (a 0, x) (b 0, y)).toNat
  have hM : localWallDistance (comparisonWalls (J 0)) U (a 0, x) (b 0, y) = M :=
    (ENat.natCast_toNat hbridge.ne).symm
  refine ⟨M + 2, ?_⟩
  intro s
  obtain ⟨i, hi, hxi⟩ := (hfol s).point (hx 0) hxU
  obtain ⟨j, hj, hyj⟩ := (hfol s).point (hy 0) hyU
  have hlocal : localWallDistance (comparisonWalls (J s)) U (i, x) (j, y) ≤ M := by
    rw [← hM]
    exact (hfol s).distance (Subset.refl U) ⟨rfl, hi, hxi⟩ ⟨rfl, hj, hyj⟩
  have hfull : localWallDistance (comparisonWalls (J s)) univ (i, x) (j, y) ≤ M :=
    (P220.localWallDistance_mono (subset_univ U)).trans hlocal
  have hdepth := (P220.graphDepth_le_distance hd (comparisonWalls (J s)) (roots s)
    (i, x) (j, y) hxi hyj).trans (add_le_add le_rfl hfull)
  have hleft := P220.graphDepth_contact_le hd (comparisonWalls (J s)) (roots s)
    (a s) i ⟨x, hx s, hxi⟩
  have hright := P220.graphDepth_contact_le hd (comparisonWalls (J s)) (roots s)
    j (b s) ⟨y, hyj, hy s⟩
  have htotal : d (comparisonWalls (J s)) (roots s) (b s) ≤
      d (comparisonWalls (J s)) (roots s) (a s) + (M + 2 : ℕ) := by
    calc
      _ ≤ d (comparisonWalls (J s)) (roots s) j + 1 := hright
      _ ≤ (d (comparisonWalls (J s)) (roots s) i + M) + 1 := add_le_add hdepth le_rfl
      _ ≤ ((d (comparisonWalls (J s)) (roots s) (a s) + 1) + M) + 1 :=
        add_le_add (add_le_add hleft le_rfl) le_rfl
      _ = _ := by
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [show (2 : ℕ∞) = 1 + 1 by norm_num]
        ac_rfl
  obtain ⟨W, hW, _⟩ := P220.wallTrace_some (hx s)
  have hfa := hfin s (a s) (by simp [hW])
  have hbound : d (comparisonWalls (J s)) (roots s) (a s) + (M + 2 : ℕ) ≠ ⊤ := by
    simp [hfa.ne]
  have hn := ENat.toNat_le_toNat htotal hbound
  rw [ENat.toNat_add hfa.ne (show ((M + 2 : ℕ) : ℕ∞) ≠ ⊤ by simp)] at hn
  simpa only [ENat.toNat_natCast] using hn

theorem intersecting_shield_entry_bound {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (A B : SharedShield)
    (hA : ShieldGeometry J A) (hB : ShieldGeometry J B)
    {U : Set Sph} (hAU : A.comparison ⊆ U) (hBU : B.comparison ⊆ U)
    (hproper : U ≠ univ)
    (hinter : (protectedHull (shieldTrace A) A.comparison ∩
      protectedHull (shieldTrace B) B.comparison).Nonempty)
    (hfol : ∀ s, P220.Follows U (comparisonWalls (J 0)) (comparisonWalls (J s)))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ∃ N : ℕ, ∀ s,
      (d (comparisonWalls (J s)) (roots s) (B.vertex s 0)).toNat ≤
        (d (comparisonWalls (J s)) (roots s) (A.vertex s 0)).toNat + N := by
  obtain ⟨i, j, x, y, hx, hy, hbridge⟩ := intersecting_shield_bridge
    (roots := roots) hd hA hB hAU hBU hproper hinter 0 (hfin 0)
  obtain ⟨N, hN⟩ := followed_bridge_bound hd J roots (fun s => A.vertex s i)
    (fun s => B.vertex s j) U x y
    (hAU (((hA.1 0).2 i).1.2 hx)) (hBU (((hB.1 0).2 j).1.2 hy)) hfol
    (fun s => ((hA.1 s).2 i).1.1 hx) (fun s => ((hB.1 s).2 j).1.1 hy) hfin hbridge
  refine ⟨A.size + N + B.size, ?_⟩
  intro s
  have h1 := P220.shieldDifferences_bounded hd J roots A hA s 0 i
  have h2 := P220.shieldDifferences_bounded hd J roots B hB s j 0
  have h3 := hN s
  omega

theorem finite_intersecting_shield_differences {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (A B : SharedShield)
    (hA : ShieldGeometry J A) (hB : ShieldGeometry J B)
    {U : Set Sph} (hAU : A.comparison ⊆ U) (hBU : B.comparison ⊆ U)
    (hproper : U ≠ univ)
    (hinter : (protectedHull (shieldTrace A) A.comparison ∩
      protectedHull (shieldTrace B) B.comparison).Nonempty)
    (hfol : ∀ s, P220.Follows U (comparisonWalls (J 0)) (comparisonWalls (J s)))
    (hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    (range (fun s => ((d (comparisonWalls (J s)) (roots s) (B.vertex s 0)).toNat : ℤ) -
      (d (comparisonWalls (J s)) (roots s) (A.vertex s 0)).toNat)).Finite := by
  obtain ⟨M, hM⟩ := intersecting_shield_entry_bound hd J roots A B hA hB hAU hBU hproper
    hinter hfol hfin
  obtain ⟨N, hN⟩ := intersecting_shield_entry_bound hd J roots B A hB hA hBU hAU hproper
    (inter_comm _ _ ▸ hinter) hfol hfin
  apply (finite_Icc (-(N : ℤ)) (M : ℤ)).subset
  rintro _ ⟨s, rfl⟩
  have := hM s
  have := hN s
  constructor <;> dsimp only <;> omega

end CriticalFK.P221
