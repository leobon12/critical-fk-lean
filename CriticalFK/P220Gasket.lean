import CriticalFK.P220Reach

/-! A small closed path around a point of a gasket, which runs in one gasket, or in the gaskets on
the two sides of the wall through the point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202
variable {J : AuxiliaryField}

theorem side_eq {Y : Wall} (hY : Y.Valid) {u t : Side} (hp : pole ∉ Y.loop.trace)
    (hu : pole ∉ Y.side u) (ht : pole ∉ Y.side t) : u = t := by
  have : pole ∈ Y.side .left ∪ Y.side (opp .left) := by
    rw [(opp_sides hY .left).union]; exact hp
  cases u <;> cases t <;> first | rfl | exact absurd this (by rintro (h | h) <;> contradiction)

/-- A family of disjoint disks in a compact set is a null family of holes. -/
theorem holes_of (N : Nice J) {K : Set ℂ} (hK : IsCompact K) {P : Wall → Side → Prop}
    (h1 : ∀ Y u, P Y u → IsDisk (walls false J) Y u ∧ disk Y u ⊆ K)
    (h2 : ∀ Y u Z t, P Y u → P Z t → Y.loop ≠ Z.loop → Disjoint (Y.side u) (Z.side t)) :
    ∃ (ι : Type) (_ : Countable ι) (G : ι → ℂ ≃ₜ ℂ) (y : ι → Wall) (v : ι → Side), Holes G ∧
      (∀ k, P (y k) (v k) ∧ (∀ z, ‖(G k).symm z‖ < 1 ↔ pt z ∈ (y k).side (v k)) ∧
        ∀ z, ‖(G k).symm z‖ = 1 ↔ pt z ∈ (y k).loop.trace) ∧
      ∀ Y u, P Y u → ∃ k, y k = Y ∧ v k = u := by
  have hS := N.valid false
  have hp := N.noPole false
  let ι := {n : ℕ // ∃ Y u, walls false J n = some Y ∧ P Y u}
  choose y v hy hP using fun k : ι => k.2
  choose G hG1 hG2 using fun k : ι => exists_chart (valid_of hS (h1 _ _ (hP k)).1.1)
    (hp _ (h1 _ _ (hP k)).1.1) (h1 _ _ (hP k)).1.2
  refine ⟨ι, inferInstance, G, y, v, ⟨fun i j w hi hj => ?_, fun ε hε => ?_⟩,
    fun k => ⟨hP k, hG1 k, hG2 k⟩, fun Y u hY => ?_⟩
  · rw [hG1] at hi hj
    by_contra hne
    refine (h2 _ _ _ _ (hP i) (hP j) fun h => hne ?_).le_bot ⟨hi, hj⟩
    exact Subtype.ext (hS.2.1 _ _ _ _ (hy i) (hy j) h)
  · refine Set.Finite.subset ((large_finite hS hp hK hε).preimage
      Subtype.val_injective.injOn) fun k hk => ?_
    have he := disk_image (hG1 k) (hG2 k)
    exact ⟨y k, v k, hy k, (h1 _ _ (hP k)).1.2, (h1 _ _ (hP k)).2, by rw [he]; exact hk⟩
  · obtain ⟨n, hn⟩ := (h1 Y u hY).1.1
    let k : ι := ⟨n, Y, u, hn, hY⟩
    have h3 : y k = Y := Option.some.inj ((hy k).symm.trans hn)
    refine ⟨k, h3, side_eq (valid_of hS ⟨n, hn⟩) (hp Y ⟨n, hn⟩) ?_ (h1 Y u hY).1.2⟩
    rw [← h3]; exact (h1 _ _ (hP k)).1.2

/-- A piece of a plane path in one gasket, with its two ends on walls at finite distance. -/
def GasketArc (J : AuxiliaryField) (g : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ W s, IsDisk (walls false J) W s ∧
    (∀ t ∈ Icc a b, pt (g t) ∈ sideCarpet (walls false J) W s) ∧
    ∃ j, pt (g a) ∈ graphBall (graphAt J W s) j ∧ pt (g b) ∈ graphBall (graphAt J W s) j

theorem ball_of_vertex (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s)
    {L : ST3.Loop} (hL : (graphAt J W s).vertex L) :
    ∃ j, L.trace ⊆ graphBall (graphAt J W s) j := by
  have hr := N.reach W hW.1 s (disk_jordan (valid_of (N.valid false) hW.1)
    (N.noPole false _ hW.1) hW.2) L hL
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hr.ne
  refine ⟨j, fun x hx => ?_⟩
  simp only [graphBall, mem_iUnion]
  exact ⟨L, ⟨hL, hj.ge⟩, hx⟩

/-- **The path in the gaskets.** -/
theorem exists_gasket_path (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s)
    {z : ℂ} (hz : pt z ∈ W.side s) (hzc : pt z ∈ sideCarpet (walls false J) W s) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ (g : ℝ → ℂ) (n : ℤ), Continuous g ∧ g 0 = g 1 ∧ n ≠ 0 ∧ Turns g z n ∧
      (∀ t, dist (g t) z < ρ) ∧
      (GasketArc J g 0 1 ∨ ∃ τ, 0 < τ ∧ τ < 1 ∧ GasketArc J g 0 τ ∧ GasketArc J g τ 1) := by
  have hS := N.valid false
  have hp := N.noPole false
  have hWv := valid_of hS hW.1
  have hK := disk_compact hWv (hp _ hW.1) hW.2
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 ((side_open hWv s).preimage pt_cont) z hz
  have hin : ∀ w, dist w z < min ρ r → pt w ∈ W.side s := fun w hw =>
    hrW (hw.trans_le (min_le_right _ _))
  have hchild := fun Y u (hY : Child (walls false J) W s Y u) =>
    (⟨child_disk hW.2 hY, disk_mono hWv (valid_of hS hY.1.1) hY.2⟩ :
      IsDisk (walls false J) Y u ∧ disk Y u ⊆ disk W s)
  by_cases hc : ∃ Y u, Child (walls false J) W s Y u ∧ pt z ∈ Y.loop.trace
  · -- the point is on a wall: one arc on each side
    obtain ⟨Y, u, hY, hzY⟩ := hc
    have hYv := valid_of hS hY.1.1
    have hYd := child_disk hW.2 hY
    obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_chart hYv (hp _ hY.1.1) hYd.2
    let P : Wall → Side → Prop := fun Z t =>
      (Child (walls false J) W s Z t ∧ Z.loop ≠ Y.loop) ∨ Child (walls false J) Y u Z t
    have hAB : ∀ Z t X w, Child (walls false J) W s Z t → Z.loop ≠ Y.loop →
        Child (walls false J) Y u X w → Disjoint (Z.side t) (X.side w) := fun Z t X w hZ hne hX =>
      (child_disjoint hS hZ hY hne).2.mono_right hX.2
    obtain ⟨ι, hι, G, y, v, hG, hP, hall⟩ := holes_of N hK (P := P)
      (fun Z t hZ => hZ.elim (fun h => hchild Z t h.1) fun h => ⟨child_disk hYd.2 h,
        (disk_mono hYv (valid_of hS h.1.1) h.2).trans (hchild Y u hY).2⟩)
      (fun Z t X w hZ hX hne => by
        rcases hZ with ⟨hZ, h1⟩ | hZ <;> rcases hX with ⟨hX, h2⟩ | hX
        · exact (child_disjoint hS hZ hX hne).2
        · exact hAB Z t X w hZ h1 hX
        · exact (hAB X w Z t hX h2 hZ).symm
        · exact (child_disjoint hS hZ hX hne).2)
    have hrim : Φ '' sphere 0 1 = pt ⁻¹' Y.loop.trace := by
      ext w
      rw [mem_preimage, ← hΦ2]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro h; exact ⟨Φ.symm w, by simpa using h, Φ.apply_symm_apply w⟩
    obtain ⟨g, n, τ, hg, h01, hn, hT, hd, hoff, hτ0, hτ1, h1, h2⟩ := hG.across Φ (z := z)
      (ρ := min ρ r) (fun k => by
        rw [← disk_image (hP k).2.1 (hP k).2.2, hrim]
        refine Disjoint.preimage pt ?_
        rw [disjoint_union_left]
        rcases (hP k).1 with ⟨h, hne⟩ | h
        · have hv := valid_of hS h.1.1
          exact ⟨(opp_sides hv (v k)).disj.mono_right (child_disjoint hS hY h hne.symm).1,
            disj_of hS h.1.1 hY.1.1 hne⟩
        · refine ⟨(side_disj hYv u).mono_left h.2, ((side_disj hYv u).mono_left h.1.2.1)⟩)
      (by rw [hrim]; exact hzY) (lt_min hρ hr)
    have hbase : ∀ w, ‖Φ.symm (g w)‖ = 1 → pt (g w) ∈ Y.loop.trace := fun w h => (hΦ2 _).1 h
    have e0 : ‖Φ.symm (g 0)‖ = 1 := le_antisymm (h1 0 ⟨le_rfl, hτ0.le⟩)
      (h01 ▸ h2 1 ⟨hτ1.le, le_rfl⟩)
    have eτ : ‖Φ.symm (g τ)‖ = 1 := le_antisymm (h1 τ ⟨hτ0.le, le_rfl⟩) (h2 τ ⟨le_rfl, hτ1.le⟩)
    have hnot : ∀ t Z w, P Z w → pt (g t) ∉ Z.side w := fun t Z w hZ => by
      obtain ⟨k, rfl, rfl⟩ := hall Z w hZ
      rw [← (hP k).2.1, not_lt]; exact hoff t k
    refine ⟨g, n, hg, h01, hn, hT, fun t => (hd t).trans_le (min_le_left _ _),
      Or.inr ⟨τ, hτ0, hτ1, ⟨Y, u, hYd, fun t ht => ?_, ?_⟩, ⟨W, s, hW, fun t ht => ?_, ?_⟩⟩⟩
    · refine mem_gasket.2 ⟨?_, fun Z w hZ => hnot t Z w (Or.inr hZ)⟩
      rw [closure_side hYv]
      rcases (h1 t ht).lt_or_eq with h | h
      · exact Or.inl ((hΦ1 _).1 h)
      · exact Or.inr ((hΦ2 _).1 h)
    · obtain ⟨j, hj⟩ := ball_of_vertex N hYd (L := Y.loop) (Or.inl rfl)
      exact ⟨j, hj (hbase _ e0), hj (hbase _ eτ)⟩
    · refine mem_gasket.2 ⟨subset_closure (hin _ (hd t)), fun Z w hZ => ?_⟩
      by_cases hZY : Z.loop = Y.loop
      · obtain ⟨a, ha⟩ := hZ.1.1
        obtain ⟨b, hb⟩ := hY.1.1
        have hab := hS.2.1 a b Z Y ha hb hZY
        rw [← hab, ha] at hb
        obtain rfl := Option.some.inj hb
        obtain rfl := side_eq hYv (hp _ hY.1.1) (hchild _ _ hZ).1.2 hYd.2
        rw [← hΦ1, not_lt]; exact h2 t ht
      · exact hnot t Z w (Or.inl ⟨hZ, hZY⟩)
    · obtain ⟨j, hj⟩ := ball_of_vertex N hW (L := Y.loop) (Or.inr (Or.inl ⟨Y, hY.1, rfl⟩))
      exact ⟨j, hj (hbase _ eτ), hj (h01 ▸ hbase _ e0)⟩
  · push Not at hc
    obtain ⟨ι, hι, G, y, v, hG, hP, hall⟩ := holes_of N hK (P := Child (walls false J) W s)
      hchild fun Z t X w hZ hX hne => (child_disjoint hS hZ hX hne).2
    have hzc' := (mem_gasket.1 hzc).2
    obtain ⟨g, n, hg, h01, hn, hT, hd, hoff, k, hk⟩ := hG.around (z := z) (ρ := min ρ r)
      (fun k => by
        rw [← disk_image (hP k).2.1 (hP k).2.2]
        rintro (h | h)
        · exact hzc' _ _ (hP k).1 h
        · exact hc _ _ (hP k).1 h)
      (fun ε hε => by
        obtain ⟨w, hw, hws, hwc⟩ := (N.thin W hW.1 s).2 _ isOpen_ball ⟨z, mem_ball_self hε, hz⟩
        have h1 : ∃ Y u, Child (walls false J) W s Y u ∧ pt w ∈ Y.side u := by
          by_contra hno
          push Not at hno
          exact hwc (mem_gasket.2 ⟨subset_closure hws, hno⟩)
        obtain ⟨Y, u, hY, hwY⟩ := h1
        obtain ⟨k, rfl, rfl⟩ := hall Y u hY
        exact ⟨k, w, hw, ((hP k).2.1 w).2 hwY⟩) (lt_min hρ hr)
    obtain ⟨j, hj⟩ := ball_of_vertex N hW (L := (y k).loop) (Or.inr (Or.inl ⟨y k, (hP k).1.1, rfl⟩))
    have h0 := hj (((hP k).2.2 _).1 hk)
    refine ⟨g, n, hg, h01, hn, hT, fun t => (hd t).trans_le (min_le_left _ _),
      Or.inl ⟨W, s, hW, fun t _ => ?_, j, h0, h01 ▸ h0⟩⟩
    refine mem_gasket.2 ⟨subset_closure (hin _ (hd t)), fun Z w hZ => ?_⟩
    obtain ⟨k, rfl, rfl⟩ := hall Z w hZ
    rw [← (hP k).2.1, not_lt]; exact hoff t k

end CriticalFK.P220
