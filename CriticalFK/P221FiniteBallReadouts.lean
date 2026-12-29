import CriticalFK.P221CallerSublevels
import CriticalFK.P221PointSublevels

/-! Finite relative wall histories and bounded caller levels give a finite
joint list of the three actual complementary levels. Shield interiors need
not be open, and different shields may have different origins. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wallSublevel_eq_fullWallBall {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (root n : ℕ) (origin : ℤ) :
    wallSublevel d J root origin ((n : ℤ) - origin) =
      fullWallBall (comparisonWalls J) root n := by
  rw [fullWallBall_eq_depth hd]
  apply congrArg (fun f : ℕ → Set Sph => ⋃ i, f i)
  funext i
  have he : (d (comparisonWalls J) root i < ⊤ ∧
      ((d (comparisonWalls J) root i).toNat : ℤ) - origin ≤ (n : ℤ) - origin) ↔
      d (comparisonWalls J) root i ≤ (n : ℕ∞) := by
    constructor
    · rintro ⟨hfin, hn⟩
      have hnat : (d (comparisonWalls J) root i).toNat ≤ n := by omega
      rw [← ENat.natCast_toNat (ne_of_lt hfin)]
      exact_mod_cast hnat
    · intro hn
      refine ⟨hn.trans_lt (ENat.natCast_lt_top _), ?_⟩
      have hnat := ENat.toNat_le_of_le_natCast hn
      omega
  simp only [he]

theorem fullWallBall_cover {d : DepthReader} (hd : IsGraphDepth d)
    {I : Type*} (J : AuxiliaryField) (root n : ℕ) (O : Set Sph)
    (inside : I → Set Sph)
    (hcover : ∀ i, wallTrace (comparisonWalls J) i ∩ O ⊆ ⋃ j, inside j) :
    fullWallBall (comparisonWalls J) root n ∩ O =
      (⋃ j, fullWallBall (comparisonWalls J) root n ∩ inside j) ∩ O := by
  ext x
  constructor
  · rintro ⟨hx, hxO⟩
    have hx' := hx
    rw [fullWallBall_eq_depth hd] at hx'
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx'
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover i ⟨hxi, hxO⟩)
    exact ⟨mem_iUnion.mpr ⟨j, hx, hxj⟩, hxO⟩
  · rintro ⟨hx, hxO⟩
    obtain ⟨j, hx, _⟩ := mem_iUnion.mp hx
    exact ⟨hx, hxO⟩

/-- Finiteness is joint over the copy/caller index `T`, all shields, and
all three levels. No choice of representatives is made after the cutoff. -/
theorem finite_callerGraphLevels {d : DepthReader} (hd : IsGraphDepth d)
    {I T : Type*} [Finite I] (J : ExtensionArray) (roots : ℕ → ℕ)
    (C : T → UnroutedCaller) (copy : T → ℕ) (O : Window)
    (inside : I → Set Sph) (origins : I → ℕ → ℤ)
    (hcover : ∀ s i, wallTrace (comparisonWalls (J s)) i ∩ onSphere O ⊆
      ⋃ j, inside j)
    (hhistory : ∀ j, (range (fun s n =>
      wallSublevel d (J s) (roots s) (origins j s) n ∩ inside j)).Finite)
    (hdepth : ∀ j, (range (fun t => ((C t).depth : ℤ) - origins j (copy t))).Finite) :
    (range (fun t k => callerGraphLevel (comparisonWalls (J (copy t)))
      (roots (copy t)) (C t) k ∩ points O)).Finite := by
  let read (t : T) (j : I) (k : Fin 3) : Set Sph :=
    fullWallBall (comparisonWalls (J (copy t))) (roots (copy t))
      ((C t).depth + k.val) ∩ inside j
  have hf (j : I) : (range (fun t => read t j)).Finite := by
    let eval (p : (ℤ → Set Sph) × ℤ) (k : Fin 3) := p.1 (p.2 + (k.val : ℤ))
    apply (((hhistory j).prod (hdepth j)).image eval).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨(_, _), ⟨⟨copy t, rfl⟩, ⟨t, rfl⟩⟩, funext fun k => ?_⟩
    dsimp only [eval, read]
    have he : ((C t).depth : ℤ) - origins j (copy t) + (k.val : ℤ) =
        (((C t).depth + k.val : ℕ) : ℤ) - origins j (copy t) := by push_cast; ring
    rw [he, wallSublevel_eq_fullWallBall hd]
  have hfinite : (range read).Finite := by
    apply (Set.Finite.pi' hf).subset
    rintro _ ⟨t, rfl⟩ j
    exact mem_range_self t
  let assemble (f : I → Fin 3 → Set Sph) (k : Fin 3) : Set ℂ :=
    (pt ⁻¹' (⋃ j, f j k))ᶜ ∩ points O
  apply (hfinite.image assemble).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨read t, mem_range_self t, funext fun k => ?_⟩
  have he := fullWallBall_cover hd (J (copy t)) (roots (copy t))
    ((C t).depth + k.val) (onSphere O) inside (hcover (copy t))
  ext x
  have hxO (hx : x ∈ points O) : pt x ∈ onSphere O := mem_image_of_mem pt hx
  constructor
  · rintro ⟨hx, ho⟩
    refine ⟨?_, ho⟩
    intro hb
    exact hx ((Set.ext_iff.mp he (pt x)).mp ⟨hb, hxO ho⟩).1
  · rintro ⟨hx, ho⟩
    refine ⟨?_, ho⟩
    intro hb
    exact hx ((Set.ext_iff.mp he (pt x)).mpr ⟨hb, hxO ho⟩).1

end CriticalFK.P221
