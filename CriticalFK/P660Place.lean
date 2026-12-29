import CriticalFK.P660Circle
import CriticalFK.P660Darts
import CriticalFK.P495CollarFlags
import CriticalFK.P486Main

/-! P660: one placement of the cut sphere onto the glued sphere, near the frames of the two fillings. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P660
open S48 S09 ST3 S03
open ST1 hiding Sphere

theorem uniform {f : Sphere ≃ₜ Sphere} {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u v : Sphere, dist u v < δ → dist (f u) (f v) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  exact ⟨δ, hδ, fun u v => @h u v⟩

/-- What the placement `H` of the cut sphere does with the two sides. -/
def Beside (η : ℝ) {x : FiniteMarked} {c : P191.CutCode} (e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2)
    (E : Bool → Sphere ≃ₜ Sphere) (F : ∀ side, Frame (codeDisk c side)) (H : Source x.1 ≃ₜ Sphere) : Prop :=
  (∀ u p q, dist (H (flagInclusion _ u p)) (H (flagInclusion _ u q)) < η) ∧
  ∀ (side : Bool) s s' (d : DiskDart (codeDisk c side).2), e s = sideDart c side d → (F side).cap.darts s' = .inl (.inl d) →
    ∃ v, Attached (representative x.1.2.1) s v ∧ ∃ p' ∈ I01.tutteSideTrace (representative (F side).cap.sample.1) s',
      ∃ q, dist (H (flagInclusion _ v q)) (E side ((F side).place p')) < η

theorem exists_beside {y : Bool → LoopDisk} (hy : ∀ s, RegularDisk (y s)) (m : Bool → ℝ) (E : Bool → Sphere ≃ₜ Sphere)
    (hE0 : ∀ z, E false z = z) (hE1 : E true '' closedDisc = (OnePoint.some '' ball (0 : ℂ) 1)ᶜ)
    (hE2 : E true '' (OnePoint.some '' sphere (0 : ℂ) 1) = OnePoint.some '' sphere (0 : ℂ) 1)
    (hlab : ∀ t, E true (OnePoint.some ((P495.rerootDisk (y true) (m true)).label (-t))) =
      OnePoint.some ((P495.rerootDisk (y false) (m false)).label t)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ K : ℕ, ∀ (x : FiniteMarked) (t : ST1.Flag x.1.1) (c : P191.CutCode) (e), CutDarts x t c e →
      (∀ side, K ≤ (codeDisk c side).1) →
      (∀ (i : Fin (c.1.1 + c.1.2)) (side : Bool),
        |(wordRank c.2.1 i (!side) : ℝ) / (codeDisk c side).1 - (i : ℝ) / (c.1.1 + c.1.2 : ℕ)| < δ) →
      ∀ F : ∀ side, Frame (codeDisk c side), (∀ side, BoundaryNear δ (F side) (P495.rerootDisk (y side) (m side))) →
        (∀ side, FlagsNear δ ∅ (F side)) → ∃ H : Source x.1 ≃ₜ Sphere, Beside η e E F H := by
  obtain ⟨O, hO1, hO2, hO3, hO4⟩ := exists_circle
  obtain ⟨δ₀, hδ₀, hglue⟩ := P191.exists_glue hO1 hO2 (show 0 < η / 8 by positivity)
  have hu : ∀ side, ∃ a > 0, ∀ u v : Sphere, dist u v < a → dist (E side u) (E side v) < min (δ₀ / 2) (η / 8) :=
    fun side => uniform (lt_min (by positivity) (by positivity))
  choose a ha hmod using hu
  choose δ₁ hδ₁ K₁ hclock using fun side => P495.ring_point_clock_near (hy side) (ha side)
  choose β hβ hmark using fun side => P495.ring_clock_modulus (hy side) (half_pos (ha side))
  let a₀ := min (min (a false / 2) (β false)) (min (a true / 2) (β true))
  have ha₁ : ∀ side, a₀ ≤ min (a side / 2) (β side) := by intro side; cases side; exacts [min_le_left _ _, min_le_right _ _]
  have ha₀ : ∀ side, a₀ ≤ a side := fun side => ((ha₁ side).trans (min_le_left _ _)).trans (half_le_self (ha side).le)
  have ha₀' : 0 < a₀ := lt_min (lt_min (half_pos (ha _)) (hβ _)) (lt_min (half_pos (ha _)) (hβ _))
  let δ := min (min (δ₁ false) (δ₁ true)) a₀
  have hδs : ∀ side, δ ≤ δ₁ side := by
    intro side; cases side
    exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  have hδa : ∀ side, δ ≤ a side := fun side => (min_le_right _ _).trans (ha₀ side)
  refine ⟨δ, lt_min (lt_min (hδ₁ _) (hδ₁ _)) ha₀', max (max (K₁ false) (K₁ true)) 1, ?_⟩
  intro x t c e hcut hK hw F hB hFl
  have hK' : ∀ side, K₁ side ≤ (codeDisk c side).1 := by
    intro side
    refine le_trans ?_ (hK side)
    cases side
    exacts [(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)]
  have hp : ∀ side, 0 < (codeDisk c side).1 := fun side => lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (hK side))
  have hG := fun side => P486.CollarTransfer_of x t c e hcut (hp false) (hp true) side (F side)
  choose G ζ hc using hG
  -- points of a flag of the ring, on each side
  have ring : ∀ side v i b, e (.inl v) = .inr (i, b) → ∀ p, G side (flagInclusion _ v p) ∈ closedDisc →
      dist (E side (G side (flagInclusion _ v p)))
        (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ)))) < min (δ₀ / 2) (η / 8) := by
    intro side v i b hv p hpd
    have h1 := hmod side _ _ (hclock side (m side) x c e side (hK' side) (F side) (G side) (ζ side) (hc side)
      (fun i s t ht p hp => (hB side i s t ht p hp).trans_le (hδs side)) i ((hw i side).trans_le (hδs side)) v b p hv hpd)
    have h2 : E side (OnePoint.some ((P495.rerootDisk (y side) (m side)).label (P495.ringClock c side i))) =
        OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))) := by
      cases side
      · rw [hE0]; rfl
      · rw [← hlab]
        simp only [P495.ringClock, ite_true, neg_div]
    rwa [h2] at h1
  -- the glueing
  let H₀ : Source x.1 ≃ₜ Sphere := (G true).trans (E true)
  have hE3 : ∀ z, E true z ∈ OnePoint.some '' ball (0 : ℂ) 1 ↔ z ∉ closedDisc := fun z => by
    rw [← not_iff_not, not_not, ← mem_compl_iff, ← hE1, (E true).injective.mem_set_image]
  have hE4 : ∀ z, E true z ∈ OnePoint.some '' sphere (0 : ℂ) 1 ↔ z ∈ OnePoint.some '' sphere (0 : ℂ) 1 := fun z => by
    conv_lhs => rw [← hE2]
    exact (E true).injective.mem_set_image
  have hG0 : ∀ z, G false z ∈ OnePoint.some '' ball (0 : ℂ) 1 ↔ z ∈ blueSide (representative x.1.2.1) x.2.1 := fun z => by
    have := (hc false).2.2.2.1
    simp only [Bool.false_eq_true, ite_false] at this
    rw [← this]; exact (G false).injective.mem_set_image
  have hG1 : ∀ z, G true z ∉ closedDisc ↔ z ∈ blueSide (representative x.1.2.1) x.2.1 := fun z => by
    have := (hc true).2.2.2.1
    simp only [ite_true] at this
    rw [← mem_compl_iff, ← this]; exact (G true).injective.mem_set_image
  have hGs : ∀ side z, G side z ∈ OnePoint.some '' sphere (0 : ℂ) 1 ↔ z ∈ P191.sourceTrace x.1 x.2.1 := fun side z => by
    rw [← (hc side).2.2.1]; exact (G side).injective.mem_set_image
  obtain ⟨H, h1, h2, -, -⟩ := hglue (Source x.1) H₀ (G false)
    (fun z => by rw [hO3]; exact (hE4 _).trans ((hGs true z).trans (hGs false z).symm))
    (fun z => by rw [hO4]; exact (hE3 _).trans ((hG1 z).trans (hG0 z).symm))
    (fun z hz => by
      rw [hO3] at hz
      have hz' : z ∈ P191.sourceTrace x.1 x.2.1 := (hGs true z).1 ((hE4 _).1 hz)
      have hin : ∀ side, G side z ∈ closedDisc := fun side => image_mono sphere_subset_closedBall ((hGs side z).2 hz')
      obtain ⟨v, hv, r, rfl⟩ := hz'
      obtain ⟨⟨i, b⟩, he⟩ := ((P495.cut_dart_regions hcut).1 v).1 hv
      have g1 := (ring true v i b he _ (hin true)).trans_le (min_le_left _ _)
      have g0 := (ring false v i b he _ (hin false)).trans_le (min_le_left _ _)
      rw [hE0] at g0
      have := dist_triangle_right (E true (G true (flagInclusion _ v (segmentPoint (representative x.1.2.1).2 v r))))
        (G false (flagInclusion _ v (segmentPoint (representative x.1.2.1).2 v r)))
        (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))))
      change dist (E true (G true _)) _ < _
      linarith)
  have near : ∀ side z, G side z ∈ closedDisc → dist (H z) (E side (G side z)) < η / 8 := by
    intro side z hz
    cases side
    · rw [hE0]
      refine h2 z ?_
      rw [hO3, hO4, ← ball_or_sphere]
      rw [ball_or_sphere] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl ((hE3 _).2 ((hG1 z).2 ((hG0 z).1 hz)))
      · exact Or.inr ((hE4 _).2 ((hGs true z).2 ((hGs false z).1 hz)))
    · have : H z = H₀ z := h1 z (by rw [hO4]; exact fun h => (hE3 _).1 h hz)
      rw [this]
      change dist (E true (G true z)) (E true (G true z)) < _
      rw [dist_self]; positivity
  have some_side : ∀ z, ∃ side, G side z ∈ closedDisc := by
    intro z
    by_cases hz : z ∈ blueSide (representative x.1.2.1) x.2.1
    · exact ⟨false, image_mono ball_subset_closedBall ((hG0 z).2 hz)⟩
    · exact ⟨true, not_not.1 fun h => hz ((hG1 z).1 h)⟩
  have ringH : ∀ v i b, e (.inl v) = .inr (i, b) → ∀ p, dist (H (flagInclusion _ v p))
      (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ)))) < η / 4 := by
    intro v i b hv p
    obtain ⟨side, hs⟩ := some_side (flagInclusion _ v p)
    have g1 := near side _ hs
    have g2 := (ring side v i b hv p hs).trans_le (min_le_right _ _)
    linarith [dist_triangle (H (flagInclusion _ v p)) (E side (G side (flagInclusion _ v p)))
      (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))))]
  refine ⟨H, fun u p q => ?_, fun side s s' d hs hs' => ?_⟩
  · obtain ⟨-, bl, hsd⟩ := P495.cut_dart_regions hcut
    have hin : ∀ side, P495.InCodeSide (x := x) (c := c) e side u → dist (H (flagInclusion _ u p)) (H (flagInclusion _ u q)) < η := by
      intro side hu
      have hb : ∀ p, G side (flagInclusion _ u p) ∈ closedDisc := fun p =>
        image_mono ball_subset_closedBall (P495.collar_flag_inside hcut (hc side) hu p)
      obtain ⟨b, hb'⟩ := hu
      obtain ⟨t₀, -, h4, -⟩ := (hc side).2.2.2.2.1 u b hb'
      obtain ⟨p', hp'⟩ : G side (flagInclusion _ u p) ∈ range fun p => (F side).place (spot (F side).cap t₀ p) := h4 ▸ ⟨p, rfl⟩
      obtain ⟨q', hq'⟩ : G side (flagInclusion _ u q) ∈ range fun p => (F side).place (spot (F side).cap t₀ p) := h4 ▸ ⟨q, rfl⟩
      dsimp only at hp' hq'
      have h5 := (hFl side t₀).resolve_right InsideOne.empty p' q' (hp' ▸ hb p) (hq' ▸ hb q)
      rw [hp', hq'] at h5
      have h6 := (hmod side _ _ (h5.trans_le (hδa side))).trans_le (min_le_right _ _)
      have h7 := near side _ (hb p)
      have h8 := near side _ (hb q)
      rw [dist_comm] at h8
      linarith [dist_triangle4 (H (flagInclusion _ u p)) (E side (G side (flagInclusion _ u p)))
        (E side (G side (flagInclusion _ u q))) (H (flagInclusion _ u q))]
    rcases hsd.cover u with h | h | h
    · exact hin false h
    · exact hin true h
    · obtain ⟨⟨i, b⟩, he⟩ := ((P495.cut_dart_regions hcut).1 u).1 h
      have g1 := ringH u i b he p
      have g2 := ringH u i b he q
      linarith [dist_triangle_right (H (flagInclusion _ u p)) (H (flagInclusion _ u q))
        (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))))]
  · obtain ⟨v, hv, p', hp', h⟩ := dart_pair hcut (hc side) hs hs'
    refine ⟨v, hv, p', hp', ?_⟩
    rcases h with ⟨q, h3, h4⟩ | ⟨i, b, he, h3, b', t', q, h4, rfl⟩
    · refine ⟨q, ?_⟩
      rw [← h3]
      linarith [near side _ h4]
    · refine ⟨triangleCorner 0, ?_⟩
      have g1 := ringH v i b he (triangleCorner 0)
      have g2 := hB side _ b' t' h4 q h3
      have e1' : (P495.rerootDisk (y side) (m side)).label (((ringSlot c side i % (codeDisk c side).1 : ℕ) : ℝ) / (codeDisk c side).1) =
          (P495.rerootDisk (y side) (m side)).label ((ringSlot c side i : ℝ) / (codeDisk c side).1) :=
        P495.label_fraction_mod _ _ (hp side) _
      rw [e1'] at g2
      have g3 := hmark side (m side) c side i (hp side) ((hw i side).trans_le ((min_le_right _ _).trans ((ha₁ side).trans (min_le_right _ _))))
      have g4 : δ ≤ a side / 2 := (min_le_right _ _).trans ((ha₁ side).trans (min_le_left _ _))
      have g5 := (hmod side _ (OnePoint.some ((P495.rerootDisk (y side) (m side)).label (P495.ringClock c side i)))
        (((dist_triangle _ _ _).trans_lt (add_lt_add (g2.trans_le g4) g3)).trans_eq (add_halves _))).trans_le (min_le_right _ _)
      have h2 : E side (OnePoint.some ((P495.rerootDisk (y side) (m side)).label (P495.ringClock c side i))) =
          OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))) := by
        cases side
        · rw [hE0]; rfl
        · rw [← hlab]
          simp only [P495.ringClock, ite_true, neg_div]
      rw [h2] at g5
      linarith [dist_triangle_right (H (flagInclusion _ v (triangleCorner 0))) (E side ((F side).place (spot (F side).cap t' q)))
        (OnePoint.some ((P495.rerootDisk (y false) (m false)).label ((i : ℝ) / (c.1.1 + c.1.2 : ℕ))))]

end CriticalFK.P660
#print axioms CriticalFK.P660.exists_beside
