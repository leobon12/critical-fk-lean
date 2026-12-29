import CriticalFK.I01DefsDiskQueries

noncomputable section
open scoped Classical
namespace CriticalFK.P563
open I01

/-- After the installed repair, nonphysical loop keys receive private seeds. -/
theorem localizedDiskSeeds_unused {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1))
    (J : JoinedDisk D.filling.1 D.filling.2) (l : ℕ) (a : List ℕ) (ha : a ≠ []) :
    localizedDiskSeeds x D J (0, a, l) =
      augmentationSeed x.2 [Encodable.encode D.key, 0, Encodable.encode a] l := by
  simp [localizedDiskSeeds, ha]

/-- Physical non-cap loop keys still use their ambient loop coin. -/
theorem localizedDiskSeeds_physical {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1))
    (J : JoinedDisk D.filling.1 D.filling.2) (l q : ℕ)
    (hcap : l ≠ physicalLoopKey (ST1.representative J.sample.1) J.anchor)
    (hloop : translatedLoop D J l = some q) :
    localizedDiskSeeds x D J (0, [], l) = x.2 (0, [], q) := by
  simp [localizedDiskSeeds, hcap, hloop]

/-- Noncanonical anchors no longer alias the canonical source key. -/
theorem translatedBirth_nonzero_anchor {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (color a : ℕ) (boundary : List ℕ) (ha : a ≠ 0) :
    translatedBirth D J (color :: a :: boundary) = none := by
  simp [translatedBirth, ha]

end CriticalFK.P563
