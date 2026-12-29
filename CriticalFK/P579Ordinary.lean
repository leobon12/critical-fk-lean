import CriticalFK.P579Plan

/-! P579, assembly of the ordinary half: on one sample, open ports in all regions of a finite
stock, small mesh and a distance between near and far set give a protected separator. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P579
open I01

theorem exact_of {red : Bool} {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.joinedAt red D = some J) :
    Coloured.ExactAt red J := by
  unfold Coloured.joinedAt at h
  split_ifs at h with h1
  cases h
  exact h1.choose_spec

section OneSample
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {h : JSphere J → ST1.Sphere} {z : PalmSample}

theorem flag_subset {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {t : ST1.Flag n}
    (ht : t ∈ D.flags) : range (ST1.flagInclusion M.1.val t) ⊆ D.cell :=
  fun _ hx => .inl (.inl (mem_iUnion₂.2 ⟨t, ht, hx⟩))

theorem side_subset {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M)
    (a : S03.DiskDart D.filling.2) : tutteSideTrace M (D.dart a) ⊆ D.cell :=
  fun _ hx => .inl (.inr (mem_iUnion.2 ⟨a, hx⟩))

/-- Stars are small in the chart. -/
theorem star_near (hh : ChartFor red z y J h) {ε : ℝ} (hm : Mesh z ε) {S : Set (JSphere J)}
    (hS : S ⊆ (Coloured.interiorAt red J).cell) (k : ℕ) : ∀ x ∈ (starHull (Coloured.interiorAt red J))^[k] S,
      x ∈ (Coloured.interiorAt red J).cell ∧ ∃ s ∈ S, dist (h x) (h s) ≤ k * ε := by
  induction k with
  | zero => intro x hx; exact ⟨hS hx, x, hx, by simp⟩
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    have key : ∀ A : Set (JSphere J), Small ε (h '' A) → A ⊆ (Coloured.interiorAt red J).cell → x ∈ A →
        (A ∩ (starHull (Coloured.interiorAt red J))^[k] S).Nonempty →
        x ∈ (Coloured.interiorAt red J).cell ∧ ∃ s ∈ S, dist (h x) (h s) ≤ (k+1 : ℕ) * ε := by
      rintro A hA hc hxA ⟨q, hqA, hq⟩
      obtain ⟨-, s, hs, hd⟩ := ih q hq
      refine ⟨hc hxA, s, hs, ?_⟩
      have h1 := hA _ (mem_image_of_mem h hxA) _ (mem_image_of_mem h hqA)
      have h2 := dist_triangle (h x) (h q) (h s)
      push_cast
      linarith
    rcases hx with (hx | hx) | hx
    · obtain ⟨hc, s, hs, hd⟩ := ih x hx
      have h0 : 0 < ε := by
        have h1 := hm.1 (ST1.root _, false)
        have h2 := h1 _ ⟨_, ⟨ST1.triangleCorner 0, rfl⟩, rfl⟩ _ ⟨_, ⟨ST1.triangleCorner 0, rfl⟩, rfl⟩
        simpa using h2
      refine ⟨hc, s, hs, hd.trans ?_⟩
      push_cast
      linarith
    · obtain ⟨t, ⟨ht, hn⟩, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨t', ht'⟩ := hh.flags t ht
      exact key _ (ht' ▸ hm.1 t') (flag_subset _ ht) hx hn
    · obtain ⟨a, hn, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨a', ha'⟩ := hh.sides a
      exact key _ (ha' ▸ hm.2 a') (side_subset _ a) hx hn

theorem protected_of (hcut : GapCut) (hJ : Coloured.joinedAt red y.main.2 = some J) (hh : ChartFor red z y J h)
    {ε δ ε₀ b : ℝ} {m : ℕ} {U : Finset PortRegion} (hA : Apart red e r P y J h ε)
    (hU : ∀ N F : Set ST1.Sphere, IsConnected N → IsConnected F →
      (∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist x x') → ∃ L ⊆ U,
      (∀ u ∈ L, ∀ x ∈ u.1, ∀ x' ∈ N ∪ F, δ ≤ dist x x') ∧
      ∀ c : PortRegion → C(unitInterval, ST1.Sphere),
        (∀ u ∈ L, c u 0 ∈ u.2.1 ∧ c u 1 ∈ u.2.2 ∧ range (c u) ⊆ u.1) →
        ∀ S : Set ST1.Sphere, IsPreconnected S → (S ∩ N).Nonempty → (S ∩ F).Nonempty →
          (S ∩ ⋃ u ∈ L, range (c u)).Nonempty)
    (hm : Mesh z ε₀) (hε : (m+1 : ℕ) * ε₀ < δ) (hb : 0 ≤ b) (hP : ∀ u ∈ U, Port z u b) :
    ProtectedSeparator red e r P y m (max 1 (U.card * b)) := by
  obtain ⟨hG, N, F, hN, hnN, hNc, hF, hfF, hFc, hun, hNF⟩ := hA
  obtain ⟨L, hLU, hLd, hLs⟩ := hU (h '' N) (h '' F)
    (hN.image _ (hh.cont.mono hNc)) (hF.image _ (hh.cont.mono hFc))
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩; exact hNF x hx x' hx')
  have hp : ∀ u : PortRegion, ∃ (c : C(unitInterval, ST1.Sphere))
      (w : Finset (ST1.Dart (ST4.size z.1))), u ∈ L → c 0 ∈ u.2.1 ∧ c 1 ∈ u.2.2 ∧ range c ⊆ u.1 ∧
        (w.card : ℝ) ≤ b ∧ range c ⊆ zPlace z '' edges (zMap z) w ∧
        zPlace z '' edges (zMap z) w ⊆ u.1 := by
    intro u
    by_cases hu : u ∈ L
    · obtain ⟨c, w, hc⟩ := hP u (hLU hu)
      exact ⟨c, w, fun _ => hc⟩
    · exact ⟨ContinuousMap.const _ ST1.sphereZero, ∅, fun h => absurd h hu⟩
  choose c w hcw using hp
  -- the edges of the paired sphere which are edges of the disk
  let D := (Coloured.interiorAt red J)
  let good : ST1.Dart (ST4.size z.1) → ST1.Dart (ST4.size J.index) → Prop := fun q' q =>
    part (JMap J) red q ⊆ D.cell ∧
      h '' (edgeSet (JMap J) q ∩ D.cell) = zPlace z '' edgeSet (zMap z) q' ∩ h '' D.cell
  let W : Finset (ST1.Dart (ST4.size z.1)) := L.biUnion w
  let f : ST1.Dart (ST4.size z.1) → ST1.Dart (ST4.size J.index) := fun q' =>
    if hq : ∃ q, good q' q then hq.choose else ST1.root _
  have hf : ∀ q', (∃ q, good q' q) → good q' (f q') := fun q' hq => by
    simp only [f, dite_eq_left hq]; exact hq.choose_spec
  let w' := (W.filter fun q' => ∃ q, good q' q).image f
  let V : Set (JSphere J) := {x | x ∈ rimVertices red D ∧ h x ∈ zPlace z '' edges (zMap z) W}
  have hWU : ∀ x ∈ zPlace z '' edges (zMap z) W, ∃ u ∈ L, x ∈ u.1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q', hq', hpq⟩ := mem_iUnion₂.1 hp
    obtain ⟨u, hu, hq⟩ := Finset.mem_biUnion.1 hq'
    exact ⟨u, hu, (hcw u hu).2.2.2.2.2 ⟨p, mem_iUnion₂.2 ⟨q', hq, hpq⟩, rfl⟩⟩
  have hw' : ∀ q ∈ w', part (JMap J) red q ⊆ D.cell := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    exact (hf q' (Finset.mem_filter.1 hq').2).1
  have hV : V ⊆ rimVertices red D := fun x hx => hx.1
  have hE : edgesIn D w' ∪ V ⊆ D.cell := by
    rintro x (hx | hx)
    · exact hx.2
    · exact hx.1.1
  have hEU : ∀ x ∈ edgesIn D w' ∪ V, ∃ u ∈ L, h x ∈ u.1 := by
    rintro x (hx | hx)
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx.1
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      have h1 := (hf q' (Finset.mem_filter.1 hq').2).2
      have h2 : h x ∈ zPlace z '' edgeSet (zMap z) q' ∩ h '' D.cell :=
        h1 ▸ mem_image_of_mem h ⟨hxq, hx.2⟩
      exact hWU _ (image_mono (subset_iUnion₂_of_subset q' (Finset.mem_filter.1 hq').1 subset_rfl) h2.1)
    · exact hWU _ hx.2
  have hstar : Disjoint ((starHull D)^[m+1] (edgesIn D w' ∪ V)) (N ∪ F) := by
    rw [Set.disjoint_left]
    intro x hx hxN
    obtain ⟨-, s, hs, hd⟩ := star_near hh hm hE (m+1) x hx
    obtain ⟨u, hu, hsu⟩ := hEU s hs
    have h1 := hLd u hu _ hsu (h x) (by rw [← image_union]; exact mem_image_of_mem h hxN)
    rw [dist_comm] at h1
    linarith
  have hsep : ∀ S : Set (JSphere J), IsPreconnected S → S ⊆ D.cell → (S ∩ N).Nonempty →
      (S ∩ F).Nonempty → (S ∩ (edgesIn D w' ∪ V)).Nonempty := by
    rintro S hS hSc ⟨x, hxS, hxN⟩ ⟨x', hxS', hxF⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hsc⟩ := hLs c (fun u hu => ⟨(hcw u hu).1, (hcw u hu).2.1, (hcw u hu).2.2.1⟩)
      (h '' S) (hS.image _ (hh.cont.mono hSc)) ⟨h x, ⟨x, hxS, rfl⟩, ⟨x, hxN, rfl⟩⟩
      ⟨h x', ⟨x', hxS', rfl⟩, ⟨x', hxF, rfl⟩⟩
    obtain ⟨u, hu, hsu⟩ := mem_iUnion₂.1 hsc
    obtain ⟨p, hp, hps⟩ := (hcw u hu).2.2.2.2.1 hsu
    obtain ⟨q', hq', hpq⟩ := mem_iUnion₂.1 hp
    have hqW : q' ∈ W := Finset.mem_biUnion.2 ⟨u, hu, hq'⟩
    have hpz : h s ∈ zPlace z '' edgeSet (zMap z) q' := ⟨p, hpq, hps⟩
    refine ⟨s, hs, ?_⟩
    rcases hh.edge q' with ⟨q, hq1, hq2⟩ | hq
    · left
      have hg := hf q' ⟨q, hq1, hq2⟩
      have hps' : h s ∈ zPlace z '' edgeSet (zMap z) q' ∩ h '' D.cell :=
        ⟨hpz, mem_image_of_mem h (hSc hs)⟩
      obtain ⟨s', hs', he⟩ := hg.2.symm ▸ hps'
      have : s' = s := hh.inj hs'.2 (hSc hs) he
      exact ⟨mem_iUnion₂.2 ⟨f q', Finset.mem_image.2 ⟨q', Finset.mem_filter.2 ⟨hqW, q, hq1, hq2⟩, rfl⟩,
        this ▸ hs'.1⟩, hSc hs⟩
    · right
      obtain ⟨s', hs', he⟩ := hq ⟨hpz, mem_image_of_mem h (hSc hs)⟩
      have : s' = s := hh.inj hs'.1 (hSc hs) he
      exact ⟨this ▸ hs', image_mono (subset_iUnion₂_of_subset q' hqW subset_rfl) hpz⟩
  -- the exterior
  let S := S20.farSet (passagePieces red e r P y J)
  obtain ⟨G, hG1, hG2⟩ : ∃ G, (G = ∅ ∨ G = closure D.cellᶜ ∧ G ∩ D.cell ⊆ F) ∧ S ⊆ F ∪ G := by
    rcases hG with hG | hG
    · exact ⟨∅, .inl rfl, fun x hx => .inl (hfF ⟨hx, hG hx⟩)⟩
    · refine ⟨_, .inr ⟨rfl, fun x hx => hfF ⟨hG hx.1, hx.2⟩⟩, fun x hx => ?_⟩
      by_cases hc : x ∈ D.cell
      · exact .inl (hfF ⟨hx, hc⟩)
      · exact .inr (subset_closure hc)
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := hcut red y.main J (exact_of hJ) N F G V w' hN hNc hF hFc hun hG1 hw' hV
    (hstar.mono_left (starHull_iterate_mono D _ (Nat.le_add_left 1 m))) hsep
  refine ⟨J, hJ, j, hj1, hj2.trans ?_, (image_mono hnN).trans hj3,
    hj4.mono_left (image_mono hG2), ?_⟩
  · refine max_le_max le_rfl ?_
    have h1 : w'.card ≤ W.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 : (W.card : ℝ) ≤ ∑ u ∈ L, ((w u).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ u ∈ L, ((w u).card : ℝ) ≤ L.card * b := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun u hu => (hcw u hu).2.2.2.1
    have h4 : (L.card : ℝ) * b ≤ U.card * b := by
      gcongr
    calc (w'.card : ℝ) ≤ W.card := by exact_mod_cast h1
      _ ≤ _ := h2.trans (h3.trans h4)
  · rw [Set.disjoint_left]
    intro x hx hxs
    have h1 : (starHull D)^[m] (J.place ⁻¹' ((Coloured.geometryOf J red 1 fun _ => false).candidates j).realTrace)
        ⊆ (starHull D)^[m+1] (edgesIn D w' ∪ V) := by
      rw [Function.iterate_succ_apply]
      exact Monotone.iterate (fun _ _ => starHull_mono D) m hj5
    have h2 := h1 hx
    have hxc := (star_near hh hm hE (m+1) x h2).1
    refine Set.disjoint_left.1 hstar h2 ?_
    rcases hxs with hxs | hxs
    · exact .inl (hnN hxs)
    · exact .inr (hfF ⟨hxs, hxc⟩)

end OneSample
end CriticalFK.P579
