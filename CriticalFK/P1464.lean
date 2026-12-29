import CriticalFK.P1464Metric
import CriticalFK.P566Plan
import CriticalFK.P530

/-! P1464: the finite library of safe caps and corridors (`P566.Gap1`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1464
open I01 S17 P373 P566

abbrev Pt := prototypeChart.1
abbrev buffer : Set prototypeChart.1 := P566.buffer

/-- The planar buffer. -/
def band : Set ℂ := Subtype.val '' buffer

theorem band_subset_chart : band ⊆ (prototypeChart.1 : Set ℂ) := by
  rintro _ ⟨p, -, rfl⟩; exact p.2

theorem mem_buffer {p : Pt} (h : p.1 ∈ band) : p ∈ buffer := by
  obtain ⟨q, hq, he⟩ := h
  exact Subtype.ext he ▸ hq

theorem band_subset_ball : band ⊆ Metric.closedBall 10 4 := by
  rintro _ ⟨p, hp, rfl⟩
  have h : dist p.1 10 < 4 * 1 := hp.2
  rw [Metric.mem_closedBall]; linarith

theorem compact_preimage {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ band) :
    IsCompact (Subtype.val ⁻¹' C : Set Pt) :=
  (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by
    rw [Subtype.range_coe]; exact h.trans band_subset_chart)).2 hC

theorem compact_closure {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ band) {X : Set Pt}
    (hX : X ⊆ Subtype.val ⁻¹' C) : IsCompact (closure X) :=
  (compact_preimage hC h).closure_of_subset hX

/-- Points with room `δ/2` in the buffer. -/
def core (δ : ℝ) : Set Pt := {p | Metric.ball p.1 (δ / 2) ⊆ band}

theorem isCompact_core {δ : ℝ} (hδ : 0 < δ) : IsCompact (core δ) := by
  have h : {z | Metric.ball z (δ / 2) ⊆ band} ⊆ band := fun z hz =>
    hz (Metric.mem_ball_self (half_pos hδ))
  exact compact_preimage ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_room _ _)
    (h.trans band_subset_ball)) h

def fat (R : HalfRectangle) (s : ℝ) : Set Pt := Subtype.val ⁻¹' Metric.thickening s R.carrier
def spot (z : ℂ) (s : ℝ) : Set Pt := Subtype.val ⁻¹' Metric.ball z s

theorem closure_fat (R : HalfRectangle) (s : ℝ) :
    closure (fat R s) ⊆ Subtype.val ⁻¹' Metric.cthickening s R.carrier :=
  closure_minimal (preimage_mono (Metric.thickening_subset_cthickening _ _))
    (Metric.isClosed_cthickening.preimage continuous_subtype_val)

theorem closure_spot (z : ℂ) (s : ℝ) :
    closure (spot z s) ⊆ Subtype.val ⁻¹' Metric.closedBall z s :=
  closure_minimal (preimage_mono Metric.ball_subset_closedBall)
    (Metric.isClosed_closedBall.preimage continuous_subtype_val)

/-- The geometric clauses for one bin. -/
def Bin (V S : Set Pt) (cap safe : Fin 2 → Set Pt) : Prop :=
  IsOpen V ∧ IsOpen S ∧ IsCompact (closure V) ∧ closure V ⊆ S ∧ IsCompact (closure S) ∧
    closure S ⊆ buffer ∧ Disjoint (closure (cap 0)) (closure (cap 1)) ∧
    ∀ j, IsOpen (cap j) ∧ IsOpen (safe j) ∧ IsCompact (closure (safe j)) ∧
      closure (safe j) ⊆ cap j ∧ closure (cap j) ⊆ V

theorem bin_empty : Bin ∅ ∅ (fun _ => ∅) fun _ => ∅ := by simp [Bin]

theorem bin_rectangle {R : HalfRectangle} {d δ r₁ r₂ : ℝ} {p : Fin 2 → ℂ}
    (hR : PermittedRectangle (O := prototypeChart.1) (middle shellGeometry prototypeShell)
      buffer d δ R) (h0 : p 0 ∈ R.face false) (h1 : p 1 ∈ R.face true)
    (hδ₁ : r₁ < δ / 4) (hd₁ : 2 * r₁ < d) (h₂ : r₂ < r₁) :
    Bin (fat R (δ / 4)) (fat R (δ / 2)) (fun j => spot (p j) r₁) fun j => spot (p j) r₂ := by
  obtain ⟨hw, hd, hδ, -, hroom⟩ := hR
  have hp : ∀ j, p j ∈ R.carrier := by
    intro j; fin_cases j
    · exact h0.1
    · exact h1.1
  have hC : IsCompact (Metric.cthickening (δ / 2) R.carrier) := (isCompact_carrier R).cthickening
  have hCB : Metric.cthickening (δ / 2) R.carrier ⊆ band := by
    rw [(isCompact_carrier R).cthickening_eq_biUnion_closedBall (by positivity)]
    exact iUnion₂_subset fun z hz =>
      (Metric.closedBall_subset_closedBall (by linarith)).trans (hroom z hz)
  have h42 : Metric.cthickening (δ / 4) R.carrier ⊆ Metric.thickening (δ / 2) R.carrier :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith) _
  have hball : ∀ j, Metric.closedBall (p j) r₁ ⊆ Metric.thickening (δ / 4) R.carrier :=
    fun j z hz => Metric.mem_thickening_iff.2 ⟨p j, hp j, lt_of_le_of_lt hz hδ₁⟩
  have hsub : Metric.thickening (δ / 4) R.carrier ⊆ Metric.cthickening (δ / 2) R.carrier :=
    (Metric.thickening_subset_cthickening _ _).trans
      (h42.trans (Metric.thickening_subset_cthickening _ _))
  refine ⟨Metric.isOpen_thickening.preimage continuous_subtype_val,
    Metric.isOpen_thickening.preimage continuous_subtype_val,
    compact_closure hC hCB (preimage_mono hsub), (closure_fat _ _).trans (preimage_mono h42),
    compact_closure hC hCB (preimage_mono (Metric.thickening_subset_cthickening _ _)),
    fun q hq => mem_buffer (hCB (closure_fat _ _ hq)), ?_, fun j => ?_⟩
  · refine Disjoint.mono (closure_spot _ _) (closure_spot _ _) (Disjoint.preimage _ ?_)
    refine Metric.closedBall_disjoint_closedBall ?_
    have := face_dist h0 h1
    rw [hw] at this; linarith
  · exact ⟨Metric.isOpen_ball.preimage continuous_subtype_val,
      Metric.isOpen_ball.preimage continuous_subtype_val,
      compact_closure hC hCB (preimage_mono ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall h₂.le)).trans ((hball j).trans hsub))),
      (closure_spot _ _).trans (preimage_mono (Metric.closedBall_subset_ball h₂)),
      (closure_spot _ _).trans (preimage_mono (hball j))⟩

theorem shift_carrier {c c' : ℂ} {d : ℝ} {i : Fin 4} {z : ℂ}
    (hz : z ∈ (HalfRectangle.mk c' d i).carrier) :
    ∃ w ∈ (HalfRectangle.mk c d i).carrier, dist z w = dist c' c := by
  refine ⟨z - c' + c, ?_, ?_⟩
  · rw [mem_carrier] at hz ⊢
    simpa using hz
  · rw [dist_eq_norm, dist_eq_norm]; congr 1; ring

/-- Permitted centers and ends for one direction. -/
def ends (d δ : ℝ) (i : Fin 4) : Set (ℂ × ℂ × ℂ) :=
  {p | PermittedRectangle (O := prototypeChart.1) (middle shellGeometry prototypeShell)
      buffer d δ ⟨p.1, d, i⟩ ∧ p.2.1 ∈ (HalfRectangle.mk p.1 d i).face false ∧
      p.2.2 ∈ (HalfRectangle.mk p.1 d i).face true}

theorem ends_bounded (d δ : ℝ) (i : Fin 4) : TotallyBounded (ends d δ i) := by
  refine ((isCompact_closedBall (10 : ℂ) 4).prod ((isCompact_closedBall (10 : ℂ) 4).prod
    (isCompact_closedBall (10 : ℂ) 4))).totallyBounded.subset ?_
  rintro p ⟨hR, h0, h1⟩
  have hb : (HalfRectangle.mk p.1 d i).carrier ⊆ Metric.closedBall 10 4 := fun z hz =>
    band_subset_ball (hR.2.2.2.2 z hz (Metric.mem_closedBall_self hR.2.2.1.le))
  obtain ⟨c, hc, he⟩ := hR.2.2.2.1
  exact ⟨band_subset_ball ⟨c, P530.mid_subset hc, he⟩, hb h0.1, hb h1.1⟩

theorem Gap1_of (h1 : CriticalFK.S01.P2_9) : CriticalFK.P566.Gap1 := by
  intro ξ D hD Ω _ _ x d δ hd hδ _ η e hη he
  have hx := x.property.1
  have := hx.2.1
  set r₁ : ℝ := min δ d / 16 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁δ : r₁ ≤ δ / 16 := by rw [hr₁]; gcongr; exact min_le_left _ _
  have hr₁d : r₁ ≤ d / 16 := by rw [hr₁]; gcongr; exact min_le_right _ _
  obtain ⟨r, hr, H, hH, hHp, hgood⟩ := exists_event x.val.law (P546.metric_measurable hx hD)
    (P546.length_metric h1 hx hD) (isCompact_core hδ) (half_pos hr₁0)
    (Real.toNNReal_pos.2 he) hη
  set r₂ : ℝ := min r₁ r / 2 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂₁ : r₂ ≤ r₁ / 2 := by rw [hr₂]; gcongr; exact min_le_left _ _
  have hr₂r : r₂ ≤ r / 2 := by rw [hr₂]; gcongr; exact min_le_right _ _
  choose t hts htf hcov using fun i : Fin 4 =>
    Metric.finite_approx_of_totallyBounded (ends_bounded d δ i) r₂ hr₂0
  have (i : Fin 4) : Fintype (t i) := (htf i).fintype
  let ι := Option (Σ i, t i)
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let V : ι → Set Pt := fun o => o.elim ∅ fun q => fat ⟨q.2.1.1, d, q.1⟩ (δ / 4)
  let S : ι → Set Pt := fun o => o.elim ∅ fun q => fat ⟨q.2.1.1, d, q.1⟩ (δ / 2)
  let C : ℝ → ι → Fin 2 → Set Pt := fun s o j =>
    o.elim ∅ fun q => spot (![q.2.1.2.1, q.2.1.2.2] j) s
  have hbin : ∀ o, Bin (V o) (S o) (C r₁ o) (C r₂ o) := by
    rintro (_ | ⟨i, p, hp⟩)
    · exact bin_empty
    · obtain ⟨h1, h2, h3⟩ := hts i hp
      exact bin_rectangle (p := ![p.2.1, p.2.2]) h1 h2 h3 (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * d / r)
  refine ⟨⟨n * e + 1, Fintype.card ι, fun b => C r₁ (f b), fun b => C r₂ (f b),
    fun b => V (f b), fun b => S (f b)⟩, ⟨by positivity, Fintype.card_pos, fun b => hbin (f b)⟩,
    H, hH, hHp, ?_⟩
  rintro ω hω ⟨c, w, i, s, q, u⟩ ⟨hR, hs, hq⟩
  obtain ⟨hlen, hsmall⟩ := hgood ω hω
  obtain rfl : w = d := hR.1
  change PermittedRectangle _ _ _ _ ⟨c, w, i⟩ at hR
  change s.1 ∈ (HalfRectangle.mk c w i).face false at hs
  change q.1 ∈ (HalfRectangle.mk c w i).face true at hq
  obtain ⟨p, hp, hpv⟩ := mem_iUnion₂.1 (hcov i (show (c, s.1, q.1) ∈ ends w δ i from ⟨hR, hs, hq⟩))
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpv
  obtain ⟨hpc, hps, hpq⟩ := hpv
  let o : ι := some ⟨i, p, hp⟩
  refine ⟨f.symm o, ?_⟩
  have hroom : ∀ z ∈ (HalfRectangle.mk c w i).carrier, Metric.closedBall z δ ⊆ band := hR.2.2.2.2
  have hnear : ∀ y ∈ (HalfRectangle.mk c w i).carrier, ∀ z, dist z y < r₁ / 2 →
      z ∈ Metric.thickening (δ / 4) (HalfRectangle.mk p.1 w i).carrier := by
    intro y hy z hz
    obtain ⟨v, hv, hyv⟩ := shift_carrier (c := p.1) hy
    exact Metric.mem_thickening_iff.2 ⟨v, hv, by linarith [dist_triangle z y v]⟩
  have hcore : ∀ y ∈ (HalfRectangle.mk c w i).carrier, ∀ z : Pt, dist z.1 y ≤ δ / 2 →
      z ∈ core δ := by
    intro y hy z hz v hv
    refine hroom y hy ?_
    rw [Metric.mem_ball] at hv
    rw [Metric.mem_closedBall]
    linarith [dist_triangle v z.1 y]
  have hK := corridor (U := fat ⟨p.1, w, i⟩ (δ / 4)) hlen (half_pos hr₁0) hr hd hsmall (R := ⟨c, w, i⟩) rfl
    (fun z hz => band_subset_chart (hroom z hz (Metric.mem_closedBall_self hδ.le)))
    (fun z hz => ⟨hcore _ hz z (by rw [dist_self]; positivity), fun v hv => hnear _ hz _ hv⟩)
    hn hs.1 hq.1
  have hcap : ∀ (y m : ℂ) (v z : Pt), v.1 = y → y ∈ (HalfRectangle.mk c w i).carrier →
      dist y m < r₂ → z ∈ spot m r₂ →
      P02.internalDistance (x.val.metric ξ D ω) (spot m r₁) z v ≤ ENNReal.ofReal e := by
    rintro _ m v z rfl hy hm hz
    have hz' : dist z.1 m < r₂ := hz
    have hzv : dist z.1 v.1 < 2 * r₂ := by linarith [dist_triangle_right z.1 v.1 m]
    refine (internal_mono _ ?_ _ _).trans
      (hsmall z (hcore _ hy z (by linarith)) v (show dist z.1 v.1 ≤ r by linarith))
    intro k hk
    have hk' : dist k.1 z.1 < r₁ / 2 := hk
    change dist k.1 m < r₁
    linarith [dist_triangle k.1 z.1 m]
  have hfo : f (f.symm o) = o := f.apply_symm_apply o
  unfold CapLibrary.Fits
  dsimp only
  rw [hfo]
  refine ⟨fun z hz => hnear _ hz _ (by rw [dist_self]; positivity), hps, hpq, hK.trans ?_, ?_⟩
  · rw [ENNReal.ofReal]
    refine ENNReal.coe_le_coe.2 ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rw [Real.coe_toNNReal _ he.le]
    linarith
  · intro j z hz
    fin_cases j
    · exact hcap _ _ s z rfl hs.1 hps hz
    · exact hcap _ _ q z rfl hq.1 hpq hz

#print axioms Gap1_of
end CriticalFK.P1464
