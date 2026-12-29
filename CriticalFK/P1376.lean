import CriticalFK.P1376Pin
import CriticalFK.P1311Times
import CriticalFK.P1179Plan

/-! P1376: `P1179.Gap3`. The active edge of a designated bridge converges to a point of the sphere,
for almost every pair of fans and for all marks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1376
open S48 S07 I01 P1153

section good
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

theorem child_side (A : S12.Address) (i : ℕ) :
    P873.child A i = sideAddress (P661.sideOf A).1 ((P661.sideOf A).2 ++ [i]) := by
  match A with
  | [] => rfl
  | 0 :: a => rfl
  | (k + 1) :: a => rfl

/-- **The premises of the gap give a good sample.** -/
theorem good_of (h0 : Φ.start = none) (hq : Typical Φ q) (hS : P660.Seen Φ P x q e H L)
    (hM : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) :
    Good (P660.oneData P x H L) () := by
  obtain ⟨m1, -, -, m4, -⟩ := P1179.one_mesh_iff.1 hM
  have hS' := hS
  obtain ⟨-, hP, hr, -, hp, hn, hc⟩ := hS'
  have node : ∀ A v, L.tree A = .inr v → ∃ n d,
      v = P661.nodeLim Φ n q.1 d (q.2 (P661.sideOf A).1) (P661.sideOf A).2 := by
    intro A v hv
    obtain ⟨n, d, h⟩ := P1379.node_eq h0 hS hq.pair (P661.sideOf A).1 (P661.sideOf A).2
    rw [P661.sideAddress_sideOf, hv] at h
    exact ⟨n, d, Sum.inr.inj h⟩
  have hl : ∀ s a, 0 < q.1 * Φ.size (q.2 s) a := fun s a =>
    mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  have hroot : L.perimeter [] = q.1 := by
    obtain ⟨n, d, h⟩ := P1379.node_eq h0 hS hq.pair false []
    change L.tree [] = _ at h
    simp only [PrimaryLimit.perimeter, PrimaryLimit.node, h]
    change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
    rw [P661.limPath_start, (hq.pair false).1.one, mul_one]
    change q.1 * 1 = _
    rw [mul_one]
  refine ⟨hP, hn, m4, ?_, ?_, ?_, ?_, ?_, ?_, m1, ?_, ?_, ?_⟩
  · intro A v hv
    obtain ⟨n, d, rfl⟩ := node A v hv
    exact ENNReal.ofReal_ne_top
  · change 0 < L.perimeter []
    rw [hroot]; exact hr
  · change Tendsto _ _ (𝓝 (L.perimeter []))
    rw [hroot]; exact P1178.blue_tendsto hp
  · unfold PrimaryRequests at hR
    change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _ at hR
    rw [ae_dirac_eq, eventually_pure] at hR
    exact fun A i h => requested (p := P660.oneData P x H L) (ω := ()) hn hR A i h
  · intro A v hv κ hκ τ
    obtain ⟨n, d, rfl⟩ := node A v hv
    change _ ∧ _ ≠ (κ : ℝ) * L.perimeter []
    rw [hroot]
    set s := (P661.sideOf A).1
    set a := (P661.sideOf A).2
    have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
    change |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ| ≠ κ ∧
      |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ| ≠ κ * q.1
    rcases P1311.jump_scaled ((hq.pair s).1.regular a) (hl s a) τ with h | ⟨k, h⟩
    · rw [h, abs_zero]
      exact ⟨hκ'.ne, (mul_pos hκ' hr).ne⟩
    · rw [h, mul_assoc]
      refine ⟨hq.long s κ hκ a k, fun h3 => hq.unit s κ hκ a k ?_⟩
      rw [mul_comm (κ : ℝ)] at h3
      exact mul_left_cancel₀ hr.ne' h3
  · intro A v hv u τ hu hτ
    obtain ⟨n, d, rfl⟩ := node A v hv
    exact jumps_before ((hq.pair _).1.regular _) (hq.clock _ _) (hl _ _) hu hτ
  · exact fun ε hε => (hp ε hε).1
  · exact fun A ε hε => (P1179.seen_cell_near hS A ε hε).mono fun j h => h.2
  · intro A ε hε
    refine (children_small (hq.pair (P661.sideOf A).1).2.1 (hq.pair (P661.sideOf A).1).2.2
      (e (P661.sideOf A).1) (P661.sideOf A).2 hε).subset fun i hi => ?_
    change ¬ Small ε (L.cell (P873.child A i)) at hi
    rw [child_side, hc] at hi
    exact hi
end good

/-- What a valid bridge piece reads. -/
theorem bridge_read {x : PalmSample} {P : ℝ} {r : MosaicRequests} {m : MosaicMarks} {i : ℕ}
    {n : S12.Address} {κ : ℚ} (h : (readMosaicPiece x P r m i (.bridge n κ)).Valid P r m) :
    0 < κ ∧ (∃ c, mosaicCaller x n = some c) ∧ ∃ k z,
      (mosaicJumpIndices x n P κ false)[m.2[i]?.getD 0]? = some k ∧ mosaicState x n k = some z ∧
      (activeEdgeTrace z).Nonempty ∧
      (readMosaicPiece x P r m i (.bridge n κ)).cell = activeEdgeTrace z := by
  unfold readMosaicPiece at h ⊢
  dsimp only [MosaicRequest.address] at h ⊢
  cases hj : mosaicJump x n P κ false (m.2[i]?.getD 0) with
  | none =>
    rw [hj] at h
    exact absurd h.2.1 (by simp)
  | some je =>
    obtain ⟨k, e⟩ := je
    rw [hj] at h
    obtain ⟨-, h1, -, h2, -⟩ := h
    dsimp only at h1 h2 ⊢
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨k', h3, h4⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.mp h4
    cases Option.some.inj h6
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨z', h7, h8, -⟩ := P872.step_data hc h5
    cases hz.symm.trans h7
    refine ⟨h2, ⟨c, hc⟩, k, z, h3, hz, active_nonempty h8.1, ?_⟩
    simp only [MosaicPiece.cell, hz, Option.map_some, Option.getD_some]

/-- **Bridges at a good sample.** -/
theorem bridge_cauchy {p : PrimaryData Unit} (g : Good p ()) {h : ℕ} {m : MosaicMarks}
    (hv : P1179.EventuallyValid p h m) {i : ℕ} {n : S12.Address} {κ : ℚ}
    (hr : (mosaicRequests h)[i]? = some (.bridge n κ)) : P1179.CellCauchy p h m i := by
  have hread : ∀ᶠ j in atTop, 0 < κ ∧ (∃ c, mosaicCaller (p.finite j ()) n = some c) ∧ ∃ k z,
      (mosaicJumpIndices (p.finite j ()) n (p.scale j) κ false)[m.2[i]?.getD 0]? = some k ∧
      mosaicState (p.finite j ()) n k = some z ∧ (activeEdgeTrace z).Nonempty ∧
      P1179.observationCell p h m i j = p.placement () j '' activeEdgeTrace z := by
    filter_upwards [hv] with j hj
    have h1 := P1179.pieces_get (x := p.finite j ()) (P := p.scale j) (m := m) hr
    obtain ⟨h2, h3, k, z, h4, h5, h6, h7⟩ := bridge_read (hj _ (List.mem_of_getElem? h1))
    refine ⟨h2, h3, k, z, h4, h5, h6, ?_⟩
    unfold P1179.observationCell
    rw [h1, Option.map_some, Option.getD_some, h7]
  have hκ : 0 < κ := hread.exists.choose_spec.1
  obtain ⟨a, v, ha, hf⟩ := follow g n (hread.mono fun j h => h.2.1)
  obtain ⟨J, ε₀, C⟩ := ctx g ha hκ fun τ _ => (g.free a v ha κ hκ τ).1
  obtain ⟨τ, hτ, ht1, ht2⟩ := jump_time C (f := false) (r := m.2[i]?.getD 0) (by
    refine (hread.and hf).frequently.mono ?_
    rintro j ⟨⟨-, -, k, z, h1, -⟩, h2⟩
    rw [← P1311.jumps_same h2, h1]; rfl)
  have hτ' := ((C.sep ε₀ le_rfl).mem τ).1 hτ
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  have hτ0 : G (path v) τ ≠ 0 := abs_pos.1 (hκ'.trans hτ'.2)
  intro ε hε
  obtain ⟨w, ε₁, h1, h2⟩ := pin g ha hf hτ'.1 hτ0 (show 0 < ε / 2 by positivity)
  have key : ∀ᶠ j in atTop, (P1179.observationCell p h m i j).Nonempty ∧
      ∀ y ∈ P1179.observationCell p h m i j, dist y w < ε / 2 := by
    filter_upwards [hread, hf, h2, C.ev _ (lt_min h1 C.pos), g.scale.eventually_gt_atTop 0]
      with j ⟨_, _, k, z, q1, q2, q3, q4⟩ h3 h4 ⟨R, M⟩ hP
    rw [q4]
    refine ⟨q3.image _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [P1311.jumps_same h3] at q1
    obtain ⟨τ', r1, r2, r3, r4⟩ := of_rank M (C.sep _ (min_le_right _ _)) hP q1
    obtain rfl := rk_inj r1 hτ (r3.trans ht1.symm) (r4.trans ht2.symm)
    exact h4 _ (min_le_left _ _) R M k z r2 q2 y hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine ⟨N, fun j hj k hk => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y', hy'⟩ := (hN k hk).1
    refine ⟨y', hy', ?_⟩
    have := dist_triangle_right y y' w
    linarith [(hN j hj).2 y hy, (hN k hk).2 y' hy']
  · obtain ⟨y', hy'⟩ := (hN j hj).1
    refine ⟨y', hy', ?_⟩
    have := dist_triangle_right y' y w
    linarith [(hN k hk).2 y hy, (hN j hj).2 y' hy']

/-- **The active edge of a designated bridge.** -/
theorem Gap3_of : CriticalFK.P1179.Gap3 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [typical_ae hΦ] with q hq
  intro P x e H L hS hM hR h
  refine Eventually.of_forall fun m hv i r hr hk => ?_
  cases r with
  | bridge n κ => exact bridge_cauchy (good_of h0 hq hS hM hR) hv hr
  | _ => simp [P1179.observationKind] at hk

end CriticalFK.P1376
#print axioms CriticalFK.P1376.Gap3_of
