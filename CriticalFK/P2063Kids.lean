import CriticalFK.P2063Limit

/-! P2063: the detached disks of fixed jumps, and all clauses of `P2011.Early`. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

namespace Drawn
variable {S : Coupled Φ q} {red : Bool} {m : ST1.Sphere ≃ₜ ST1.Sphere} (D : Drawn S red m)

/-- The child number `i`, or the root caller if there is none. -/
def kid (i j : ℕ) : FanCaller (ST1.representative (S.x j).2.1.1.1) := (finiteCaller (S.x j) (sideAddress red [i])).getD (D.c j)

/-- The step of a fixed jump. -/
structure Fixed (S : Coupled Φ q) (red : Bool) (n : ℕ) (c' : S05.PinchDisk S05.D) (i : ℕ) (σ : ℕ → ℕ) : Prop where
  piece : (stepOf Φ q red).piece n = some c'
  rank : bySize (stepOf Φ q red).path i = n
  step : S.StepAt red i c' σ
  balanced : S.Balanced red σ
  rim : S.KidRim red i c'
  far : S.KidFar red i n

variable {n : ℕ} {c' : S05.PinchDisk S05.D} {i : ℕ} {σ : ℕ → ℕ}

theorem Fixed.maps (H : Fixed S red n c' i σ) (hN : Nice Φ q) :
    MapsTo ((stepOf Φ q red).map n) (ball 0 1) (ball 0 1) ∧ MapsTo ((stepOf Φ q red).map n) (closedBall 0 1) (closedBall 0 1) ∧
      InjOn ((stepOf Φ q red).map n) (closedBall 0 1) ∧ ContinuousOn ((stepOf Φ q red).map n) (closedBall 0 1) ∧
      (stepOf Φ q red).map n '' sphere 0 1 = c'.image '' Icc 0 c'.perimeter ∧ S07.JordanJump c' := by
  have hs := hN.step red []
  have hg := hs
  obtain ⟨-, -, -, -, -, hJ, -, -, -, hp, -⟩ := hg
  have h1 := (hp n c' H.piece).2.1
  exact ⟨h1, ext_maps h1, P1711.chart_inj hs (hN.disk red) (Option.isSome_iff_exists.2 ⟨c', H.piece⟩), ext_cont _,
    (P1701.piece_rim hs H.piece (hN.disk red n)).symm, piece_jordan hJ H.piece⟩

include D

theorem kid_eq (H : S.StepAt red i c' σ) : ∀ᶠ j in atTop, IsKid (S.x j) red i (D.kid i j) ∧ ∃ ev, (callerTrace (S.x j).2.1 (D.c j))[σ j]? = some ev ∧
    (D.kid i j).disk = ev.child := by
  filter_upwards [H 1 one_pos] with j h
  obtain ⟨⟨ev, d, h1, h2, h3⟩, -⟩ := h _ (D.root j)
  have h4 : D.kid i j = d := by unfold kid; rw [h2]; rfl
  rw [h4]; exact ⟨h2, ev, h1, h3⟩

theorem kid_near (H : Fixed S red n c' i σ) (hN : Nice Φ q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    |((D.kid i j).disk.filling.1 : ℝ) / S.P j - q.1 * c'.perimeter| < ε ∧
    ∀ p ∈ (D.kid i j).disk.cell, ∃ w ∈ closedBall (0:ℂ) 1, dist (S.H j p) (S.at' red ((stepOf Φ q red).map n w)) < ε := by
  filter_upwards [(S.run.placed ε hε).2 red [i], D.kid_eq H.step] with j ⟨d, h1, h2⟩ ⟨h3, _⟩
  obtain rfl : d = D.kid i j := Option.some.inj (h1.symm.trans h3)
  have e1 : Φ.size (q.2 red) [i] = c'.perimeter := by
    change S07.jumpSize _ (bySize _ i) * 1 = _
    rw [mul_one]
    have := P492.jumpSize_eq (hN.step red []) H.piece
    rw [← this, ← H.rank]; rfl
  have h4 := h2.1
  rw [e1] at h4
  refine ⟨h4, fun p hp => ?_⟩
  obtain ⟨w, hw, h5⟩ := h2.2.2.1 p hp
  have e2 : Φ.view (q.2 red) [i] w = (stepOf Φ q red).map n w := by
    change T.map _ (bySize _ i) w = _
    rw [← H.rank]; rfl
  rw [e2, P660.shutOf_ext _ ((H.maps hN).2.1 hw)] at h5
  exact ⟨w, hw, h5⟩

theorem kid_ratio (H : Fixed S red n c' i σ) (hN : Nice Φ q) :
    Tendsto (fun j => ((D.kid i j).disk.filling.1 : ℝ) / (D.c j).disk.filling.1) atTop (𝓝 c'.perimeter) := by
  have h1 : Tendsto (fun j => ((D.kid i j).disk.filling.1 : ℝ) / S.P j) atTop (𝓝 (q.1 * c'.perimeter)) :=
    Metric.tendsto_nhds.2 fun ε hε => (D.kid_near H hN hε).mono fun j h => h.1
  have h2 := h1.div D.size_lim S.run.pos.ne'
  rw [mul_div_cancel_left₀ _ S.run.pos.ne'] at h2
  exact h2.congr fun j => div_div_div_cancel_right₀ (S.pos j).ne' _ _

theorem kid_top (H : Fixed S red n c' i σ) (hN : Nice Φ q) : Tendsto (fun j => ((D.kid i j).disk.filling.1 : ℝ)) atTop atTop := by
  refine ((D.kid_ratio H hN).pos_mul_atTop (H.maps hN).2.2.2.2.2.1 D.per_top).congr fun j => div_mul_cancel₀ _ ?_
  have := D.two j; positivity

/-- The child of the drawing is the child of the caller. -/
theorem kid_twin (H : Fixed S red n c' i σ) (hN : Nice Φ q) : ∀ᶠ j in atTop, σ j < (D.G j).trace.steps.length ∧
    ∃ W : ST1.FlagSphere (ST1.representative (S.x j).2.1.1.1).1.val ≃ₜ ST1.Sphere, (∀ p, dist (W p) (zPlace (S.x j) p) < D.κ j) ∧
      Twin (D.h j) W (D.c j).sourceIndex ((D.G j).state 0) (D.c j).disk ∧ Twin (D.h j) W 0 ((D.G j).child (σ j)) (D.kid i j).disk ∧
      ((D.G j).child (σ j)).cell ⊆ ((D.G j).state 0).cell ∧ 0 < (D.kid i j).disk.filling.1 := by
  filter_upwards [D.kid_eq H.step, (D.kid_top H hN).eventually_gt_atTop 0] with j ⟨_, ev, h1, h2⟩ h3
  obtain ⟨W, hW, hT, -, -, hk⟩ := (D.same j).drawn
  obtain ⟨h4, h5⟩ := hk _ _ h1
  have hp : 0 < (D.kid i j).disk.filling.1 := by exact_mod_cast h3
  refine ⟨?_, W, hW, hT, by rw [h2]; exact h4, h5 (by rwa [← h2]), hp⟩
  have h6 : (D.G j).trace.steps.length = (callerTrace (S.x j).2.1 (D.c j)).length := by
    have := congrArg List.length (D.same j).word
    simpa [wordOf, callerSteps] using this
  rw [h6]; exact (List.getElem?_eq_some_iff.1 h1).1

/-- **The clause `jump`.** -/
theorem jump (H : Fixed S red n c' i σ) (hN : Nice Φ q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, σ j < (D.G j).trace.steps.length ∧
    (∃ a, S07.toBool a = c'.side ∧ JumpNear ε (D.G j).trace.perimeter (splitAt (D.G j).trace (D.t j)) (wordOf (D.G j).trace) (σ j)
      (stepOf Φ q red).path c'.time a) ∧
    |(((D.G j).child (σ j)).filling.1 : ℝ) / (D.G j).trace.perimeter - c'.perimeter| < ε ∧
    ∀ l < ((D.G j).child (σ j)).filling.1, ∀ p ∈ ((D.G j).child (σ j)).slotTrace l, dist (D.h j p) (viewOf S.E m red (c'.image
      ((if forward c' then (l : ℝ) / ((D.G j).child (σ j)).filling.1 else 1 - (l : ℝ) / ((D.G j).child (σ j)).filling.1) * c'.perimeter))) < ε := by
  obtain ⟨δ, hδ, hu⟩ := push (m := m) (half_pos hε)
  filter_upwards [D.kid_twin H hN, H.step ε hε, H.balanced ε hε, H.rim δ hδ, D.place (half_pos hε), D.kid_eq H.step,
    (Metric.tendsto_nhds.1 (D.kid_ratio H hN)) ε hε] with j ⟨h1, W, hW, _, hT, _, hp⟩ h2 h3 h4 h5 ⟨h6, _⟩ h7
  obtain ⟨-, a, ha, h8⟩ := h2 _ (D.root j)
  refine ⟨h1, ⟨a, ha, ?_⟩, ?_, fun l hl p hpl => ?_⟩
  · rw [D.per, (D.same j).split, (D.same j).word]
    exact h8.near (h3 _ (D.root j))
  · rw [D.per, hT.size]; exact h7
  · rw [hT.size] at hl ⊢
    obtain ⟨p', hp', e⟩ : D.h j p ∈ W '' (D.kid i j).disk.slotTrace (l + 0) := by
      rw [← hT.slot (by rw [hT.size]; exact hp) l]; exact mem_image_of_mem _ hpl
    rw [← e]
    have e3 := hu _ _ (h4 _ h6 l hl p' hp')
    have e4 := h5 W hW p'
    exact (dist_triangle _ (D.g j p') _).trans_lt ((add_lt_add e4 e3).trans_eq (add_halves ε))

/-- **The clause `kid`.** -/
theorem kid_disc (H : Fixed S red n c' i σ) (hN : Nice Φ q) (hF : S.Far red) :
    Disc (fun j => ((D.G j).child (σ j)).cell) D.h (viewOf S.E m red ∘ (stepOf Φ q red).map n) ∧
    ∀ r < 1, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p ∈ ((D.G j).state 0).cell, p ∉ ((D.G j).child (σ j)).cell →
      ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (D.h j p) (viewOf S.E m red ((stepOf Φ q red).map n u)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := H.maps hN
  have hgeo : ∀ j, ∃ b, P506.DiskGeometry (P1374.paint (D.kid i j).disk b) := fun j => by
    unfold kid
    cases h : finiteCaller (S.x j) (sideAddress red [i]) with
    | none => exact P2003.caller_geometry _ _ (D.root j)
    | some d => exact P2003.caller_geometry _ _ h
  choose b hb using hgeo
  have hpos : ∀ᶠ j in atTop, 0 < (D.kid i j).disk.filling.1 := ((D.kid_top H hN).eventually_gt_atTop 0).mono fun j h => by exact_mod_cast h
  obtain ⟨c1, c2, c3⟩ := kid_curve (ψ := viewOf S.E m red) m6 m5 m2 (view_cont (S := S) (red := red) (m := m)) (view_inj (S := S) (red := red) (m := m))
  have hf : Follows (fun j => P1374.paint (D.kid i j).disk (b j)) (fun j => D.g j) (turnCurve (viewOf S.E m red) c') := by
    refine ⟨c1, c2, D.kid_top H hN, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hu⟩ := push (m := m) hε
    filter_upwards [H.rim δ hδ, D.kid_eq H.step, hpos] with j h1 ⟨h2, _⟩ h3 l hl p hp
    rw [paint_slot h3] at hp
    exact hu _ _ (h1 _ h2 l hl p hp)
  have hfar : ∀ r < 1, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p, p ∉ (D.kid i j).disk.cell → ∀ u ∈ closedBall (0:ℂ) r,
      δ ≤ dist (D.g j p) (viewOf S.E m red ((stepOf Φ q red).map n u)) := by
    intro r hr
    obtain ⟨r', hr', hm'⟩ : ∃ r' < 1, ∀ u ∈ closedBall (0:ℂ) r, (stepOf Φ q red).map n u ∈ closedBall (0:ℂ) r' := by
      rcases lt_or_ge r 0 with h0 | h0
      · exact ⟨0, one_pos, fun u hu => by rw [closedBall_eq_empty.2 h0] at hu; exact hu.elim⟩
      · have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
        obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨0, by simpa using h0⟩
          (continuous_norm.comp_continuousOn (m4.mono (hsub.trans ball_subset_closedBall)))
        exact ⟨_, by simpa using m1 (hsub hv), fun u hu => mem_closedBall_zero_iff.2 (hmax hu)⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := hF r' hr'
    obtain ⟨δ₂, hδ₂, h2⟩ := H.far r hr
    obtain ⟨δ, hδ, h3⟩ := pull (m := m) (lt_min hδ₁ hδ₂)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h1, h2, D.kid_eq H.step] with j h1 h2 ⟨h4, _⟩ p hp u hu
    refine h3 _ _ ?_
    by_cases hc : p ∈ (D.c j).disk.cell
    · exact (min_le_right _ _).trans (h2 _ _ (D.root j) h4 p hc hp u hu)
    · exact (min_le_left _ _).trans (h1 _ (D.root j) p hc _ (hm' u hu))
  have hd := cell_disc (K := fun j => P1374.paint (D.kid i j).disk (b j)) (g := D.g) (ψ := viewOf S.E m red ∘ (stepOf Φ q red).map n)
    ((view_cont (S := S) (red := red) (m := m)).comp m4 m2) ((view_inj (S := S) (red := red) (m := m)).comp m3 m2) (.of_forall hb) hf c3 (fun ε hε => D.flags_small hε) (fun ε hε => by
      obtain ⟨δ, hδ, hu⟩ := push (m := m) hε
      filter_upwards [D.kid_near H hN hδ, hpos] with j h1 h3 p hp
      rw [paint_cell h3] at hp
      obtain ⟨w, hw, h2⟩ := h1.2 p hp
      exact ⟨w, hw, hu _ _ h2⟩) (fun r hr => by
      obtain ⟨δ, hδ, h1⟩ := hfar r hr
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [h1, hpos] with j h1 h3 p hp u hu
      rw [paint_cell h3] at hp
      exact h1 p hp u hu)
  choose W₀ hW₀ using fun j => (D.same j).drawn
  have hW : ∀ᶠ j in atTop, Twin (D.h j) (W₀ j) 0 ((D.G j).child (σ j)) (D.kid i j).disk ∧
      ((D.G j).child (σ j)).cell ⊆ ((D.G j).state 0).cell ∧ 0 < (D.kid i j).disk.filling.1 := by
    filter_upwards [D.kid_eq H.step, hpos] with j ⟨_, ev, h1, h2⟩ hp
    obtain ⟨-, -, -, -, hk⟩ := hW₀ j
    obtain ⟨h4, h5⟩ := hk _ _ h1
    exact ⟨by rw [h2]; exact h4, h5 (by rwa [← h2]), hp⟩
  refine ⟨Disc.transport (W := W₀) hd (fun ε hε => (D.place hε).mono fun j h => h _ (hW₀ j).1) (.of_forall fun j => (P1491.cell_closed _).isCompact)
    (hW.mono fun j h => (D.same j).cont.mono h.2.1) (hW.mono fun j h => (D.same j).inj.mono h.2.1) (hW.mono fun j h => ?_), fun r hr => ?_⟩
  · rw [h.1.cell (by rw [h.1.size]; exact h.2.2), paint_cell h.2.2]
  · obtain ⟨δ, hδ, h1⟩ := hfar r hr
    refine ⟨δ/2, half_pos hδ, ?_⟩
    filter_upwards [h1, hW, D.place (half_pos hδ)] with j h1 ⟨h2, h3, h4⟩ h5 p hp hpc u hu
    have hT := (hW₀ j).2.1
    obtain ⟨p', hp', e⟩ : D.h j p ∈ W₀ j '' (D.c j).disk.cell := by
      rw [← hT.cell (by rw [hT.size]; have := D.two j; omega)]; exact mem_image_of_mem _ hp
    have h6 : p' ∉ (D.kid i j).disk.cell := fun h7 => by
      obtain ⟨p'', h8, h9⟩ : W₀ j p' ∈ D.h j '' ((D.G j).child (σ j)).cell := by
        rw [h2.cell (by rw [h2.size]; exact h4)]; exact mem_image_of_mem _ h7
      have := (D.same j).inj (h3 h8) hp (h9.trans e)
      exact hpc (this ▸ h8)
    have h7 := h1 p' h6 u hu
    have h8 := h5 _ (hW₀ j).1 p'
    rw [← e]
    linarith [dist_triangle_left (D.g j p') (viewOf S.E m red ((stepOf Φ q red).map n u)) (W₀ j p')]

/-- **All clauses of the first group.** -/
theorem early {ρ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hρ : Tendsto ρ atTop atTop) (hr : Tendsto (fun j => unitPerimeter (ρ j) / S.P j) atTop (𝓝 a))
    (hN : Nice Φ q) (hR : S.Rim red) (hF : S.Far red) {σ : ℕ → ℕ → ℕ}
    (hσ : ∀ n c', (stepOf Φ q red).piece n = some c' → ∃ i, Fixed S red n c' i (σ n)) :
    Early ρ D.G D.t D.h (q.1 / a) (stepOf Φ q red) (viewOf S.E m red) σ where
  size := D.size ha hr
  time := D.time ha hρ hr
  steps := D.steps
  target := .of_forall fun j => (D.same j).target
  path := fun ε hε => D.path hε
  disc := D.disc hN hR hF
  rim := fun ε hε => D.rim hR hε
  mesh := fun ε hε => D.mesh hε
  jump := fun n c' hc ε hε => by obtain ⟨i, H⟩ := hσ n c' hc; exact D.jump H hN hε
  kid := fun n c' hc => by
    obtain ⟨i, H⟩ := hσ n c' hc
    exact ⟨(D.kid_disc H hN hF).1, (H.maps hN).2.2.2.2.1, (D.kid_disc H hN hF).2⟩
end Drawn
end CriticalFK.P2063
#print axioms CriticalFK.P2063.Drawn.early
