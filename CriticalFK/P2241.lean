import CriticalFK.P2241Count
import CriticalFK.P2133Plan
import CriticalFK.P2129Slice
import CriticalFK.P1343
import CriticalFK.P1629Unit
import CriticalFK.P1651Point

/-! P2241: `P2133.Gap4`. The central ring is fine: places of one rim of a slice of the central ring at distance at most ρ P are drawn within κ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2241
open I01 S03 P1856 P2051 P2129

/-- A place on a rim of a central slice, read in the central panel. -/
theorem place {S : Scene} {a : Spot} {y p : ℕ} {t u : MosaicTime} (hr : request S a.1 = some (.central t u)) (h : Rim S a y p)
    (hT : P1343.Tidy (centralPanel S.real.sample)) :
    ∃ i, Num S a.1 i (.central t u) ∧ ∃ j v, S.flag a = some v ∧ (y = 0 ∨ y = 1) ∧
      ((List.finRange (centralPanel S.real.sample).length).filter fun j => (pc S i (.central t u)).outerStart ≤ (centralPanel S.real.sample).baseIndex j ∧
        (centralPanel S.real.sample).baseIndex j < (pc S i (.central t u)).outerStop ∧ (centralPanel S.real.sample).outerBase j = decide (y = 0))[p]? = some j ∧
      ∃ w, (centralPanel S.real.sample).flag j = some w ∧ triangleOf S.map v = triangleOf S.map w := by
  obtain ⟨i, H⟩ := num_of_request hr
  obtain ⟨v, hv, hm⟩ := h
  refine ⟨i, H, ?_⟩
  obtain ⟨φ, R⟩ := central_ringed S.real.sample
  have hp : (pc S i (.central t u)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [P865.request_eq]
  have hs := (H.place v).1 ⟨a, rfl, hv⟩
  rw [side_perm (raw_perm (P865.request_eq _ _)), hp, R.side_iff] at hs
  obtain ⟨j, b, rfl, -⟩ := hs
  have hl := R.label j b
  have hout : (pc S i (.central t u)).outputs = [(centralPanel S.real.sample).interface (pc S i (.central t u)).outerStart (pc S i (.central t u)).outerStop true,
      (centralPanel S.real.sample).interface (pc S i (.central t u)).outerStart (pc S i (.central t u)).outerStop false] := by
    unfold MosaicPiece.outputs; rw [P865.request_eq, hp]
  have hm' : (label S (φ j b),p) ∈ (pc S i (.central t u)).outputs[y]?.getD [] := by
    rw [P2133.rim_eq, H.piece] at hm
    simpa only [Option.map_some, Option.getD_some, P2133.rimOf, P865.request_eq] using hm
  rw [hout] at hm'
  have key : ∀ o, (label S (φ j b),p) ∈ (centralPanel S.real.sample).interface (pc S i (.central t u)).outerStart (pc S i (.central t u)).outerStop o →
      ((List.finRange (centralPanel S.real.sample).length).filter fun j => (pc S i (.central t u)).outerStart ≤ (centralPanel S.real.sample).baseIndex j ∧
        (centralPanel S.real.sample).baseIndex j < (pc S i (.central t u)).outerStop ∧ (centralPanel S.real.sample).outerBase j = o)[p]? = some j := by
    intro o h1
    unfold RingPanel.interface at h1
    choose f hf using hT.all
    rw [List.filterMap_eq_map_iff_forall_eq_some.2 fun x _ => hf x, List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map] at h1
    obtain ⟨j', h2, h3⟩ := Option.map_eq_some_iff.1 h1
    rw [h2, hT.uniq j' j _ (hf j') (hl.trans (congrArg some h3.symm))]
  obtain ⟨c, hc⟩ := R.flag j
  have htri : triangleOf S.map (φ j b) = triangleOf S.map (φ j c) := by
    rcases Bool.eq_or_eq_not b c with rfl | rfl
    · rfl
    · rw [R.half]; exact P70.triangleOf_seam _ _
  match y, hm' with
  | 0, hm' => exact ⟨j, _, hv, .inl rfl, by simpa using key true (by simpa using hm'), _, hc, htri⟩
  | 1, hm' => exact ⟨j, _, hv, .inr rfl, by simpa using key false (by simpa using hm'), _, hc, htri⟩
  | (n+2), hm' => simp at hm'

/-- The tile at a place of the panel lies in every slice which contains its base number. -/
theorem spot_slice (C : Case) (j : ℕ) (s : C.Ω × MosaicMarks) {a : Spot} {v} (hv : (C.scene j s).flag a = some v) {i w}
    (hw : (centralPanel (C.x.primary.finite j s.1)).flag i = some w) (ht : triangleOf (C.scene j s).map v = triangleOf (C.scene j s).map w) {lo hi : ℕ}
    (h1 : lo ≤ (centralPanel (C.x.primary.finite j s.1)).baseIndex i) (h2 : (centralPanel (C.x.primary.finite j s.1)).baseIndex i < hi) :
    (C.scene j s).spot a ⊆ P2044.view C s.1 '' (C.x.primary.placement s.1 j '' (centralPanel (C.x.primary.finite j s.1)).slice lo hi) := by
  unfold Scene.spot
  rw [hv, ← P2044.drawing_image]
  exact image_mono fun q hq => mem_iUnion₂.2 ⟨v, ⟨i, h1, h2, w, hw, ht⟩, hq⟩

/-- One sample. -/
theorem sample (C : Case) {k : ℕ} {t u : MosaicTime} (ha : P2133.asked C k = some (.central t u)) {s : C.Ω × MosaicMarks}
    (hP : Tendsto C.x.primary.scale atTop atTop) (hR : RingMesh C.x.primary s.1) (hB : SliceBalance C.x.primary s.1)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (C.x.primary.finite j s.1)) = some pair) ∧ 0 < palmBlue (C.x.primary.finite j s.1)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, P2133.MeshAt κ ρ k (C.scene j s) := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2044.view C s.1).continuous) κ hκ
  obtain ⟨σ, hσ, h1⟩ := (hR δ hδ).1
  refine ⟨σ / 4, by positivity, ?_⟩
  filter_upwards [h1, (hB (σ / 4) (by positivity)).1, hP.eventually_ge_atTop (4 / σ)] with j b1 b2 b3
  have hsc : (4 : ℝ) ≤ C.x.primary.scale j * σ := (div_le_iff₀ hσ).1 b3
  obtain ⟨⟨pair, hpair⟩, hblue⟩ := hcut j
  obtain ⟨hT, ⟨f, g, H⟩, -⟩ := P1343.central_tidy hpair
  -- the ordered case
  have key : ∀ a a' y p p', a.1 = k → a'.1 = k → Rim (C.scene j s) a y p → Rim (C.scene j s) a' y p' → |(p : ℝ) - p'| ≤ σ / 4 * C.x.primary.scale j → p ≤ p' →
      ∀ x ∈ (C.scene j s).spot a, ∀ x' ∈ (C.scene j s).spot a', dist x x' ≤ κ := by
    intro a a' y p p' e e' r r' hp hpp x hx x' hx'
    have q : request (C.scene j s) k = some (.central t u) := (P2133.request_eq C j s k).trans ha
    obtain ⟨i, N, m, v, hv, -, hm, w, hw, ht⟩ := place (e.symm ▸ q) r hT
    obtain ⟨i', N', m', v', hv', -, hm', w', hw', ht'⟩ := place (e'.symm ▸ q) r' hT
    obtain rfl : i = i' := Option.some.inj (((e ▸ N.1 : member (C.scene j s) k = some i)).symm.trans (e' ▸ N'.1))
    have hd : (p' : ℝ) - p ≤ σ / 4 * C.x.primary.scale j := by linarith [(abs_le.1 hp).1]
    obtain ⟨c1, c2⟩ := base_near H hblue hm hm' hpp hd (by nlinarith) (fun lo hi h h' => b2 lo hi h h')
    obtain ⟨z, hz, rfl⟩ := spot_slice C j s hv hw ht le_rfl (Nat.lt_succ_of_le c1) hx
    obtain ⟨z', hz', rfl⟩ := spot_slice C j s hv' hw' ht' c1 (Nat.lt_succ_self _) hx'
    refine (hu (b1 _ _ ?_ z hz z' hz')).le
    push_cast
    nlinarith
  intro a a' y p p' e e' r r' hp x hx x' hx'
  rcases le_total p p' with h | h
  · exact key a a' y p p' e e' r r' hp h x hx x' hx'
  · rw [dist_comm]
    exact key a' a y p' p e' e r' r (by rw [abs_sub_comm]; exact hp) h x' hx' x hx

/-- Almost every sample has a central cut and a blue boundary, for both kinds. -/
theorem cut_ae {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, ∀ j,
    (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω) := by
  cases κ with
  | free => exact P872.finite_ae hp.1 P872.palm_ae
  | unit n => exact P1629.unit_cut hp.1

/-- **`P2133.Gap4`.** No hypotheses. -/
theorem Gap4_of : CriticalFK.P2133.Gap4 := by
  intro _ C k t u ha κ hκ
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have := P599.Cut.markLaw_sfinite
  have h : ∀ᵐ s ∂C.law, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, P2133.MeshAt κ ρ k (C.scene j s) := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ∀ m, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, P2133.MeshAt κ ρ k (C.scene j (ω,m))) ?_ |>.mono fun s hs => hs s.2
    filter_upwards [P1651.mesh_of_surface C.blocks.1, cut_ae hp] with ω a b m
    exact sample C ha (s := (ω,m)) (scale_tendsto C) a.2.2.1 a.2.2.2.2 b hκ
  exact ae_restrict_of_ae h

end CriticalFK.P2241
#check (CriticalFK.P2241.Gap4_of : CriticalFK.P2133.Gap4)
#print axioms CriticalFK.P2241.Gap4_of
