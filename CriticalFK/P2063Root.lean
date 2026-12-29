import CriticalFK.P2063Main
import CriticalFK.P1172Points
import CriticalFK.P489Field
import CriticalFK.P911Turn
import CriticalFK.P1350

/-! P2063: the rim of the root caller of one side follows the labels of the limit disk (`Coupled.Rim`), from `S48.BoundaryNear` in the frame of
its fan, the numbers of the source and `P660.Beside`. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48 S03

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- The initial vertex of a boundary slot, in a frame. -/
theorem slot_place {D : S08.Filling} (F : Frame D) {ε : ℝ} {y : LoopDisk} (h : BoundaryNear ε F y) (hD : 0 < D.1) {m : ℕ} {a : DiskDart D.2}
    (ha : boundaryDart D.2 m = some a) : ∀ q ∈ P1172.sideCell _ (F.cap.interior.dart a),
      dist (F.place q) (OnePoint.some (y.label (((m % D.1 : ℕ) : ℝ) / D.1))) < ε := by
  intro q hq
  obtain ⟨t, h1, h2⟩ := P489.slot_corner F.exact hD ha
  have hqo : q = origin F.cap a := by
    cases hd : F.cap.interior.dart a with
    | inl u =>
      have h3 : F.cap.darts (.inl u) = .inl (.inl a) := by rw [← hd]; exact F.cap.darts.apply_symm_apply _
      exact absurd (P911.dart_crossed F.exact h3) (P490.Slot.uncrossed ⟨m, ha⟩)
    | inr q₀ =>
      rw [hd] at hq
      have h3 : q = sideOrigin _ (.inr q₀) := hq
      rw [h3, ← hd]; rfl
  have h3 : F.place (origin F.cap a) ∈ closedDisc :=
    P492.frame_dart_closed P481.CapSphere_of F a ⟨_, P491.origin_cell F.cap a, rfl⟩
  rw [hqo, h2]
  exact h _ _ _ h1 _ (h2 ▸ h3)

/-- One sample: the slots of the root caller of one side. -/
theorem root_slot {X : P660.Extra Z} (h0 : Φ.start = none) {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)}
    {η : ℝ} (hη : 0 < η) {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : P660.Term Φ X zz E (x, w) η H) (red : Bool)
    (hy : RegularDisk (T.disk (Φ.node (zz red) [])))
    (hp : 0 < (codeDisk w.1 red).1) {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : finiteCaller x (sideAddress red []) = some c)
    (hm : η < Φ.marks (zz red) [] 0 ∧ Φ.marks (zz red) [] 0 < 1 - η) :
    (codeDisk w.1 red).1 = c.disk.filling.1 ∧ |(c.sourceIndex : ℝ) / c.disk.filling.1 - Φ.marks (zz red) [] 0| < 1 / c.disk.filling.1 + η ∧
      ∀ i, ∀ p ∈ c.disk.slotTrace i, ∃ p', dist (H p) (E red p') < 3 * η ∧
        dist p' (OnePoint.some ((T.disk (Φ.node (zz red) [])).label ((i : ℝ) / c.disk.filling.1 - Φ.marks (zz red) [] 0))) < 3 * η := by
  obtain ⟨b, lo, e, F, hcut, hL, hF, hB⟩ := h
  obtain ⟨hJ, d, hd, ε, hε0, hε, hS, hC, hX⟩ := hF red
  obtain ⟨J, hJ', hL'⟩ := hL red hp
  obtain rfl : J = (F red).cap := Option.some.inj (hJ'.symm.trans hJ)
  have h1 : capFan (F red).cap (w.2 red) [] = some (freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true) := rfl
  obtain ⟨c₁, h2, -, ⟨⟨hf, hd'⟩, hs, -, -, -, -, -, -⟩, -⟩ := hL' [] _ h1 hp
  obtain rfl : c₁ = c := Option.some.inj (h2.symm.trans hc)
  set D := codeDisk w.1 red with hDdef
  have hf' : c₁.disk.filling = D := hf
  have hK : c₁.disk.filling.1 = D.1 := congrArg _ hf'
  have hp' : (0:ℝ) < D.1 := by exact_mod_cast hp
  -- the source
  obtain ⟨c'', f1, f2⟩ := hC [] (by simp) (by simp)
  obtain rfl : freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true = c'' := Option.some.inj (h1.symm.trans f1)
  have f3 : |sourceSeed (w.2 red) (F red).cap.interior.key - Φ.marks (zz red) [] 0| < ε := f2.2.2.2.2.2.2.1
  have f4 := abs_lt.1 f3
  refine ⟨hK.symm, ?_, fun i p hpi => ?_⟩
  · rw [hs, hK]
    have h3 := P911.slot_near hp (u := sourceSeed (w.2 red) (F red).cap.interior.key) (by linarith [f4.1]) (by linarith [f4.2])
    have h4 := (P911.sourced_fresh (seeded (F red).cap (w.2 red)) (F red).cap.interior true).1 rfl
    rw [h4]
    exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt h3 (f3.trans_le hε))
  · obtain ⟨a, ha⟩ := P490.bd_exists c₁.disk.filling.2 (by omega) i
    rw [P1487.slotTrace_some ha] at hpi
    obtain ⟨δ, h3, h4⟩ := hd' a
    obtain ⟨v, hv, p', hp₁, q, hq⟩ := hB.2 red _ _ δ h3 h4
    obtain ⟨q', hq', h5⟩ := P1172.near_trace P481.CapSphere_of hε0 hS.2.1 (d := (F red).cap.interior.dart (hf ▸ a)) ⟨_, rfl⟩ hp₁
    obtain ⟨u, q₁, rfl, ρ, ρ', hρ⟩ := P660.trace_touch _ hv hpi
    have key : ∀ {A B : S08.Filling} (h : A = B) (a : DiskDart A.2), boundaryDart A.2 i = some a → boundaryDart B.2 i = some (h ▸ a) := by
      rintro A _ rfl a h; exact h
    have ha' := key hf a ha
    have h8 := slot_place (F red) hS.1 hp ha' q' hq'
    refine ⟨(F red).place p', ?_, ?_⟩
    · have h6 := hB.1 u q₁ ρ
      have h7 := hB.1 v ρ' q
      rw [← hρ] at h7
      have := dist_triangle4 (H (ST1.flagInclusion _ u q₁)) (H (ST1.flagInclusion _ u ρ)) (H (ST1.flagInclusion _ v q)) (E red ((F red).place p'))
      linarith
    · have e1 : (Φ.rooted (zz red) []).label (((i % D.1 : ℕ) : ℝ) / D.1) =
          (T.disk (Φ.node (zz red) [])).label ((i : ℝ) / c₁.disk.filling.1 - Φ.marks (zz red) [] 0) := by
        rw [P660.rooted_eq h0, P495.rerootDisk_label hy, hK]
        have h9 : ((i % D.1 : ℕ) : ℝ) + D.1 * (i / D.1 : ℕ) = i := by exact_mod_cast Nat.mod_add_div i D.1
        have h10 : (i : ℝ) / D.1 - Φ.marks (zz red) [] 0 = (-Φ.marks (zz red) [] 0 + ((i % D.1 : ℕ) : ℝ) / D.1) + (((i / D.1 : ℕ) : ℤ) : ℝ) := by
          rw [← h9, Int.cast_natCast]; field_simp; ring
        rw [h10, P482.label_perZ]
      rw [e1] at h8
      linarith [dist_triangle ((F red).place p') ((F red).place q') (OnePoint.some ((T.disk (Φ.node (zz red) [])).label ((i : ℝ) / c₁.disk.filling.1 - Φ.marks (zz red) [] 0)))]

/-- **The rim of the root caller.** -/
theorem rim_of (h0 : Φ.start = none) (S : Coupled Φ q) (red : Bool) (hN : Nice Φ q) (hm : 0 < Φ.marks (q.2 red) [] 0 ∧ Φ.marks (q.2 red) [] 0 < 1) :
    S.Rim red := by
  intro ε hε
  have hy : RegularDisk (T.disk (Φ.node (q.2 red) [])) := (hN.step red []).1
  obtain ⟨-, -, v, hv, hT⟩ := S.run.frames
  set m₀ := Φ.marks (q.2 red) [] 0 with hm₀
  obtain ⟨δ₁, hδ₁, h1⟩ := P660.uniform (f := S.E red) (show 0 < ε/3 by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := P660.label_uniform hy (S.E red) (show 0 < ε/3 by positivity)
  obtain ⟨η, hη, hlt⟩ := exists_between (show 0 < min (min (ε/9) (δ₁/3)) (min (δ₂/2) (min m₀ (1 - m₀))) by
    have := hm.1; have := hm.2; refine lt_min (by positivity) (lt_min (by positivity) (lt_min hm.1 (by linarith))))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hlt
  have hlim : Tendsto (fun j => ((codeDisk (v j).1 red).1 : ℝ)) atTop atTop :=
    ((hv red).pos_mul_atTop S.run.pos S.scale).congr fun j => div_mul_cancel₀ _ (S.pos j).ne'
  filter_upwards [hT η hη, hlim.eventually_gt_atTop (max 1 (2/δ₂))] with j h3 h4 c hc i hi p hp
  have h4a : (0:ℝ) < (codeDisk (v j).1 red).1 := one_pos.trans ((le_max_left _ _).trans_lt h4)
  obtain ⟨k1, k2, k3⟩ := root_slot h0 hη h3 red hy (by exact_mod_cast h4a) hc ⟨a4, by linarith⟩
  obtain ⟨p', k4, k5⟩ := k3 _ p hp
  have h5 : (1:ℝ) / c.disk.filling.1 < δ₂/2 := by
    rw [← k1, div_lt_iff₀ h4a]
    have := (le_max_right _ _).trans_lt h4
    rw [div_lt_iff₀ hδ₂] at this
    linarith
  have k6 := h1 _ _ (k5.trans (by linarith))
  have k7 := h2 (((i + c.sourceIndex : ℕ) : ℝ) / c.disk.filling.1 - m₀) (i / c.disk.filling.1) (by
    rw [show ((i + c.sourceIndex : ℕ) : ℝ) / c.disk.filling.1 - m₀ - i / c.disk.filling.1 = c.sourceIndex / c.disk.filling.1 - m₀ by push_cast; ring]
    linarith)
  exact ((dist_triangle4 _ _ _ _).trans_lt (add_lt_add (add_lt_add k4 k6) k7)).trans (by linarith)

theorem marks_ae [StandardBorelSpace Z] (h : IsFan Φ) : ∀ᵐ q ∂pairFanLaw Φ, ∀ side, 0 < Φ.marks (q.2 side) [] 0 ∧ Φ.marks (q.2 side) [] 0 < 1 := by
  filter_upwards [fan_ae h (P910.marks_ae h)] with q a1 side
  exact a1 side [] 0
end CriticalFK.P2063
#print axioms CriticalFK.P2063.rim_of
