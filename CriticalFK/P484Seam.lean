import CriticalFK.S48StatementsFinite
import CriticalFK.P191Disjoint

/-! P484: every interface of the capped disk other than the seam lies on the closed side of the seam, so a frame
with the right boundary labels and nearly the right area is near to depth 0. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

variable {D : S08.Filling}

/-- All links of the ring belong to the seam. -/
theorem ring_seam {J : I01.JoinedDisk D.1 D.2} (hJ : J.Exact) : ∀ (n : ℕ) (hn : n < D.1 + 0) (b : Bool)
    (t : ST1.Flag (ST4.size J.index)), J.darts (.inl t) = .inr (⟨n, hn⟩, b) →
    (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2).connectedComponentMk t = capLoop J := by
  obtain ⟨-, hf, hx, hc, i0, hi0, ha⟩ := hJ
  -- across the flag to the other link of the same triangle
  have h1 : ∀ (i : Fin (D.1 + 0)) (t : ST1.Flag (ST4.size J.index)), J.darts (.inl t) = .inr (i, true) →
      ∃ u, J.darts (.inl u) = .inr (i, false) ∧ (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
        (ST1.representative J.sample.1).2).connectedComponentMk u = (ST1.interfaceGraph
          (ST1.representative J.sample.1).1.val (ST1.representative J.sample.1).2).connectedComponentMk t := by
    intro i t ht
    have h2 := hx (.inl t)
    have h3 : S03.ringNext (I01.capWord D.1) D.2 S03.pointDisk (.inr (i, true)) = .inr (i, false) := by
      simp [S03.ringNext, I01.capWord]
    rw [ht, h3] at h2
    obtain ⟨u, hu⟩ := (hc (S03.tutteNext (ST1.representative J.sample.1) (.inl t))).2 (by rw [h2]; trivial)
    refine ⟨u, by rw [← hu, h2], ?_⟩
    have h4 : u = S03.seam (ST1.representative J.sample.1) t := by
      change (if t.2 = decide (t.1.1 ∉ (ST1.representative J.sample.1).2) then
        (Sum.inl (S03.seam (ST1.representative J.sample.1) t) : S03.TutteSide (ST1.representative J.sample.1))
        else .inr (S03.triangleOf (ST1.representative J.sample.1) t)) = .inl u at hu
      split_ifs at hu
      exact (Sum.inl.inj hu).symm
    rw [h4]
    exact P70.seam_component _ t
  have h0 : ∀ (i : Fin (D.1 + 0)) (t u : ST1.Flag (ST4.size J.index)), J.darts (.inl t) = .inr (i, true) →
      J.darts (.inl u) = .inr (i, false) → (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
        (ST1.representative J.sample.1).2).connectedComponentMk u = (ST1.interfaceGraph
          (ST1.representative J.sample.1).1.val (ST1.representative J.sample.1).2).connectedComponentMk t := by
    intro i t u ht hu
    obtain ⟨u', h3, h4⟩ := h1 i t ht
    have : u = u' := Sum.inl.inj (J.darts.injective (hu.trans h3.symm))
    rw [this, h4]
  -- across an edge to the next triangle
  have h5 : ∀ (i : Fin (D.1 + 0)) (t : ST1.Flag (ST4.size J.index)), J.darts (.inl t) = .inr (i, false) →
      ∃ u, J.darts (.inl u) = .inr (S03.cyclicPrev i, true) ∧ (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
        (ST1.representative J.sample.1).2).connectedComponentMk u = (ST1.interfaceGraph
          (ST1.representative J.sample.1).1.val (ST1.representative J.sample.1).2).connectedComponentMk t := by
    intro i t ht
    have h2 := hf (.inl t)
    rw [ht] at h2
    exact ⟨_, h2, P84.comp_one (ST1.representative J.sample.1) t⟩
  have h6 : ∀ (n : ℕ) (hn : n < D.1 + 0) (t : ST1.Flag (ST4.size J.index)), J.darts (.inl t) = .inr (⟨n, hn⟩, true) →
      (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
        (ST1.representative J.sample.1).2).connectedComponentMk t = capLoop J := by
    intro n
    induction n with
    | zero =>
        intro hn t ht
        have : (⟨0, hn⟩ : Fin (D.1 + 0)) = i0 := Fin.ext hi0.symm
        rw [this] at ht
        have h7 : t = J.anchor := Sum.inl.inj (J.darts.injective (ht.trans ha.symm))
        rw [h7]; rfl
    | succ n ih =>
        intro hn t ht
        obtain ⟨u, h7, h8⟩ := h1 _ t ht
        obtain ⟨u', h9, h10⟩ := h5 _ u h7
        have e : S03.cyclicPrev (⟨n + 1, hn⟩ : Fin (D.1 + 0)) = ⟨n, by omega⟩ := by
          apply Fin.ext
          change (n + 1 + (D.1 + 0) - 1) % (D.1 + 0) = n
          rw [show n + 1 + (D.1 + 0) - 1 = n + (D.1 + 0) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e] at h9
        rw [← h8, ← h10]
        exact ih _ _ h9
  intro n hn b t ht
  cases b with
  | true => exact h6 n hn t ht
  | false =>
      obtain ⟨u, hu⟩ := (hc (J.darts.symm (.inr (⟨n, hn⟩, true)))).2 (by rw [Equiv.apply_symm_apply]; trivial)
      have hu' : J.darts (.inl u) = .inr (⟨n, hn⟩, true) := by rw [← hu, Equiv.apply_symm_apply]
      rw [h0 _ u t hu' ht, h6 n hn u hu']

/-- An interface other than the seam contains a flag of the disk. -/
theorem exists_flag {J : I01.JoinedDisk D.1 D.2} (hJ : J.Exact) (i : S09.SourceLoop (capSample J)) (hi : i ≠ capLoop J) :
    ∃ (t : ST1.Flag (ST4.size J.index)) (a : S03.DiskDart D.2), (ST1.interfaceGraph (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2).connectedComponentMk t = i ∧ dartCell J a = range (spot J t) := by
  obtain ⟨t, rfl⟩ := i.exists_rep
  rcases h : J.darts (.inl t) with (a | a) | ⟨⟨n, hn⟩, b⟩
  · refine ⟨t, a, rfl, ?_⟩
    have : J.darts.symm (.inl (.inl a)) = .inl t := by rw [← h, Equiv.symm_apply_apply]
    rw [dartCell, this]
  · exact Fin.elim0 a
  · exact absurd (ring_seam hJ n hn b t h) hi

theorem trace_side (h : CapSphere) {F : Frame D} (hD : 0 < D.1) (i : S09.SourceLoop (capSample F.cap))
    (hi : i ≠ capLoop F.cap) : ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 i ⊆ capSide F.cap := by
  obtain ⟨t, a, ht, ha⟩ := exists_flag F.exact i hi
  have hs := ((h D hD).2 F.cap F.exact).2.1 a
  rw [ha] at hs
  have hp : IsPreconnected (ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 i) := by
    have h1 : IsPreconnected (range (F.tour i)) := isPreconnected_range (F.tour i).continuous
    rw [(F.tour_spec i).2] at h1
    have h2 := h1.image F.place.symm F.place.symm.continuous.continuousOn
    rwa [image_image, show (fun z => F.place.symm (F.place z)) = id from funext fun z => F.place.symm_apply_apply z,
      image_id] at h2
  have hd : ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val (ST1.representative F.cap.sample.1).2 i ⊆
      (ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
        (ST1.representative F.cap.sample.1).2 (capLoop F.cap))ᶜ := fun z hz hz' => hi (P191.interface_eq _ hz hz')
  intro z hz hz'
  have h3 := hp.subset_connectedComponentIn hz hd
  rw [← connectedComponentIn_eq hz'] at h3
  have hm : spot F.cap t (ST1.segmentPoint (ST1.representative F.cap.sample.1).2 t 0) ∈
      ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val (ST1.representative F.cap.sample.1).2 i := ⟨t, ht, 0, rfl⟩
  exact hs ⟨_, rfl⟩ (h3 hm)

/-- A good frame and nearly equal areas give nearness to depth 0. -/
theorem near_zero (h : CapSphere) {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} (hy : RegularDisk (T.disk ω))
    {ε : ℝ} (hε : 0 < ε) {x : FDisk} (hx : 0 < x.1.1) (F : Frame x.1) (hs : ∀ z ∈ capSide F.cap, F.place z ∈ closedDisc)
    (hF : BoundaryNear ε F (T.disk ω)) (ha : |finiteArea x - (T.disk ω).totalArea| < ε) : Near T 0 ε x ω := by
  have hin : ∀ S ⊆ closedDisc, ∀ z ∈ S, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some u) < ε := by
    intro S hS z hz
    obtain ⟨u, hu, rfl⟩ := hS hz
    exact ⟨u, hu, by rwa [dist_self]⟩
  have hin' : ∀ S ⊆ closedDisc, InsideOne ε (cells T 0 ω) S := fun S hS => ⟨_, rfl, hin S hS⟩
  refine ⟨F, ⟨hF, fun t => .inr (hin' _ inter_subset_right), ?_⟩, ha, fun a => hin _ ?_⟩
  · refine ⟨∅, ∅, Equiv.equivOfIsEmpty _ _, fun h => h.elim, fun i => i.2.elim, fun i _ hi => .inr (hin' _ ?_),
      fun j _ => .inr (hin' _ ?_)⟩
    · rw [(F.tour_spec i).2]
      rintro _ ⟨z, hz, rfl⟩
      exact hs z (trace_side h hx i hi hz)
    · exact (hy.2.2.2.2.2 j).trans (image_mono Metric.ball_subset_closedBall)
  · rintro _ ⟨z, hz, rfl⟩
    exact hs z (((h x.1 hx).2 F.cap F.exact).2.1 a hz)

end CriticalFK.P484
