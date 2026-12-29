import CriticalFK.P966Cross
import CriticalFK.P1159Sweep

/-! P966: on realized charts the increment paths of the sweeps converge. A sweep never starts just before a designated
jump and never ends just after one, since the piece of that jump would overlap it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153 P1374

/-! ### Cuts which do not occur -/

theorem jump_window {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i I : ℕ} {r b ε f e}
    (ha : P1311.asks r = some (b, ε, f)) (hj : mosaicJump x b P ε f (m.2[i]?.getD 0) = some (I, e)) :
    (readMosaicPiece x P q m i r).first = I ∧ (readMosaicPiece x P q m i r).last = I + 1 := by
  cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
    obtain ⟨rfl, rfl, rfl⟩ := ha <;> simp [readMosaicPiece, MosaicRequest.address, hj]

theorem designated_get {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {b : S12.Address} {i : ℕ}
    (h : (designatedStep x P q m b i).isSome) : ∃ r ε f, q[i]? = some r ∧ P1311.asks r = some (b, ε, f) ∧
      designatedStep x P q m b i = (mosaicJumpIndices x b P ε f)[m.2[i]?.getD 0]? := by
  unfold designatedStep at h ⊢
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at h
    all_goals
      split_ifs at h with hb
      · subst hb
        exact ⟨_, _, _, rfl, rfl, by simp⟩
      · simp at h

theorem separate_sweep {x : PalmSample} {p q : MosaicPiece x} {b y z ε f} (hp : p.request = .sweep b y z)
    (hq : P1311.asks q.request = some (b, ε, f)) (h : p.Separate q ∨ q.Separate p) : p.last ≤ q.first ∨ q.last ≤ p.first := by
  unfold MosaicPiece.Separate at h
  rw [hp] at h
  cases hr : q.request <;> rw [hr] at hq h <;>
    simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hq <;>
    obtain ⟨rfl, rfl, rfl⟩ := hq <;>
    simp [MosaicRequest.address, MosaicRequest.isJump] at h <;> tauto

theorem sweep_ends {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} (ha : finiteMosaicAdmissible x P h m) {n : ℕ} {b y z}
    (hr : (mosaicRequests h)[n]? = some (.sweep b y z)) (i : ℕ) : y ≠ .beforeJump i ∧ z ≠ .afterJump i := by
  obtain ⟨-, hv, hs, -⟩ := ha
  have hn := hv _ (P1311.piece_mem hr)
  obtain ⟨-, -, -, hy, hz, hlt, -⟩ := hn
  set p := readMosaicPiece x P (mosaicRequests h) m n (.sweep b y z) with hp
  have key : (designatedStep x P (mosaicRequests h) m b i).isSome → ∃ I, designatedStep x P (mosaicRequests h) m b i = some I ∧
      (p.last ≤ I ∨ I + 1 ≤ p.first) := by
    intro hd
    obtain ⟨r, ε, f, h1, h2, h3⟩ := designated_get hd
    have h4 := P1311.jump_piece h2 (hv _ (P1311.piece_mem h1))
    obtain ⟨⟨I, e⟩, h5⟩ := Option.isSome_iff_exists.mp h4
    have h6 : (mosaicJumpIndices x b P ε f)[m.2[i]?.getD 0]? = some I := by
      obtain ⟨i', q1, q2⟩ := Option.bind_eq_some_iff.mp h5
      obtain ⟨e', q3, q4⟩ := Option.bind_eq_some_iff.mp q2
      cases q4; exact q1
    obtain ⟨w1, w2⟩ := jump_window (q := mosaicRequests h) h2 h5
    refine ⟨I, h3.trans h6, ?_⟩
    have hne : n ≠ i := by
      rintro rfl
      rw [hr] at h1; cases h1; simp [P1311.asks] at h2
    have g1 : (finiteMosaicPieces x P h m)[n]? = some p := P1159.piece_at hr
    have g2 : (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := P1159.piece_at h1
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp g1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp g2
    have hsep : p.Separate (readMosaicPiece x P (mosaicRequests h) m i r) ∨
        (readMosaicPiece x P (mosaicRequests h) m i r).Separate p := by
      rw [List.pairwise_iff_getElem] at hs
      rcases lt_or_gt_of_ne hne with hl | hl
      · left; have := hs n i l1 l2 hl; rwa [e1, e2] at this
      · right; have := hs i n l2 l1 hl; rwa [e1, e2] at this
    have := separate_sweep (p := p) (b := b) (y := y) (z := z) (P562.readMosaicPiece_request ..)
      (by rw [P562.readMosaicPiece_request]; exact h2) hsep
    rwa [w1, w2] at this
  constructor
  · rintro rfl
    obtain ⟨I, h1, h2⟩ := key (hy.2.2 i (.inl rfl))
    have h3 : p.first = I := by simp [hp, readMosaicPiece, requestStep, MosaicRequest.address, h1]
    change p.first < p.last at hlt
    omega
  · rintro rfl
    obtain ⟨I, h1, h2⟩ := key (hz.2.2 i (.inr rfl))
    have h3 : p.last = I + 1 := by simp [hp, readMosaicPiece, requestStep, MosaicRequest.address, h1]
    change p.first < p.last at hlt
    omega

/-! ### Pinned time changes -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The start of a sweep: a flat time, or the end of a matched jump. -/
def StartAt (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (s : ℝ≥0) : Prop :=
  (G (path v) s = 0 ∧ ∀ j, f j = ⌊F05.peelingTime (p.scale j) * s⌋₊) ∨
    (G (path v) s ≠ 0 ∧ At p ω a v (fun j => f j - 1) s ∧ ∀ᶠ j in atTop, 0 < f j)

/-- The end of a sweep: a flat time, or the start of a matched jump. -/
def StopAt (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (t : ℝ≥0) : Prop :=
  (G (path v) t = 0 ∧ ∀ j, f j = ⌊F05.peelingTime (p.scale j) * t⌋₊) ∨ (G (path v) t ≠ 0 ∧ At p ω a v f t)

theorem flat_tendsto (g : Base p ω) (t : ℝ≥0) :
    Tendsto (fun j => (⌊F05.peelingTime (p.scale j) * t⌋₊ : ℝ) / T p j) atTop (𝓝 t) := by
  have h3 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (t:ℝ)) t.coe_nonneg).comp (T_atTop g.scale)
  refine h3.congr fun j => ?_
  simp only [Function.comp]
  rw [mul_comm]

theorem StartAt.tendsto (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f s} (h : StartAt p ω a v f s) :
    Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s) := by
  rcases h with ⟨-, h⟩ | ⟨-, h, h0⟩
  · simpa only [h] using flat_tendsto g s
  · have h3 := (at_tendsto g hv h).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [h0] with j hj
    rw [← add_div]
    congr 1
    have : f j - 1 + 1 = f j := by omega
    exact_mod_cast this

theorem StopAt.tendsto (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f t} (h : StopAt p ω a v f t) :
    Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 t) := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · simpa only [h] using flat_tendsto g t
  · exact at_tendsto g hv h

/-- Close time changes, with the matching they define. -/
theorem link_ev (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) (K : ℝ≥0) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l u : ℝ) - u| ≤ δ₀) ∧
      (∀ u ≤ K, dist (callerPath (p.finite j ω).2.1 c (p.scale j) (l u)) (path v u) ≤ δ₀) ∧
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε (P1311.Link (p.finite j ω) a (p.scale j) (top v) l) := by
  obtain ⟨-, h2, h3⟩ := node_parts g.scale hv (g.node a) (g.life a v hv)
  set δ : ℝ := min δ₀ (min (ε / 10) (1 / 2)) with hδd
  have hδ : 0 < δ := by positivity
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ ε / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale)).eventually_lt_const hδ).mono fun _ h => h.le
  filter_upwards [h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ (max K (top v)), h4, h5, g.ring a δ hδ, g.scale.eventually_gt_atTop 1] with j h2 h3 h4 h5 h6 h7 c hc
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine ⟨l, fun u => (l1 u).trans hδ0, fun u hu => (l2 u (hu.trans (le_max_left _ _))).trans hδ0, ?_⟩
  refine P1311.matched_link hc h7 hδ (by linarith) l1 h5 (fun u hu => l2 u (hu.trans (le_max_right _ _))) ?_ h6
  unfold top
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

theorem mesh_mul {P : ℝ} (hP : 1 < P) (n : ℕ) : (((n : ℝ≥0) * P163.clockMesh P : ℝ≥0) : ℝ) = n / F05.peelingTime P := by
  have hT := P163.clock_pos hP
  have hm : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  rw [NNReal.coe_mul, hm, NNReal.coe_natCast]; ring

/-- **Close time changes which hit the start of a sweep exactly and keep its end before the jump.** -/
theorem pinned (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : StartAt p ω a v f s)
    (hh : StopAt p ω a v h t) (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l u : ℝ) - u| ≤ ε) ∧
      (∀ u ≤ K, dist (callerPath (p.finite j ω).2.1 c (p.scale j) (l u)) (path v u) ≤ ε) ∧
      l s = f j * P163.clockMesh (p.scale j) ∧
      (¬ ContinuousAt (fun r => path v r) t → h j * P163.clockMesh (p.scale j) < l t) := by
  -- the end
  obtain ⟨ε₁, he₁, hend⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε' ≤ ε₁, ∀ᶠ j in atTop, ∀ l : ℝ≥0 ≃o ℝ≥0,
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε' (P1311.Link (p.finite j ω) a (p.scale j) (top v) l) →
      ¬ ContinuousAt (fun r => path v r) t → h j * P163.clockMesh (p.scale j) < l t := by
    rcases hh with ⟨h0, -⟩ | ⟨-, e₁, h1, h2⟩
    · exact ⟨1, one_pos, fun ε' _ => .of_forall fun j l _ hn => absurd (continuous_of_flat g hv h0) hn⟩
    · refine ⟨e₁, h1, fun ε' h' => ?_⟩
      filter_upwards [h2 ε' h', g.scale.eventually_gt_atTop 1] with j h3 hP l M _
      have h4 := (h3 _ M).2.2
      rw [← NNReal.coe_lt_coe, mesh_mul hP, h4]
      exact div_lt_div_of_pos_right (by linarith) (P163.clock_pos hP)
  rcases hf with ⟨h0, hf⟩ | ⟨-, ⟨e₂, h1, h2⟩, h3⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · filter_upwards [link_ev g hv he₁ hε K, hend ε₁ le_rfl] with j h4 h5 c hc
      obtain ⟨l, l1, l2, M⟩ := h4 c hc
      exact ⟨l, l1, l2, by rw [hf j]; simp [show l 0 = 0 from l.map_bot], h5 l M⟩
    · have hs : 0 < s := pos_iff_ne_zero.2 hs
      by_cases ht : ContinuousAt (fun r => path v r) t
      · obtain ⟨δ, hδ, -, H⟩ := repin hs (continuous_of_flat g hv h0) hε (show s < s + 1 from lt_add_of_pos_right _ one_pos)
        filter_upwards [link_ev g hv he₁ hδ (max K (s + 1)), g.scale.eventually_gt_atTop 1,
          (Metric.tendsto_nhds.1 (flat_tendsto g s)) δ hδ] with j h4 hP h6 c hc
        obtain ⟨l, l1, l2, -⟩ := h4 c hc
        obtain ⟨l', m1, m2, m3, -⟩ := H _ l (f j * P163.clockMesh (p.scale j)) _ (le_max_right _ _) l1 l2 (by
          rw [mesh_mul hP, hf j, ← Real.dist_eq]; exact h6.le)
        exact ⟨l', m1, fun u hu => m2 u (hu.trans (le_max_left _ _)), m3, fun hn => absurd ht hn⟩
      · have hlt : s < t := hst.lt_of_ne fun e => ht (e ▸ continuous_of_flat g hv h0)
        obtain ⟨δ, hδ, -, H⟩ := repin hs (continuous_of_flat g hv h0) hε hlt
        filter_upwards [link_ev g hv he₁ hδ (max K (s + 1)), g.scale.eventually_gt_atTop 1,
          (Metric.tendsto_nhds.1 (flat_tendsto g s)) δ hδ, hend ε₁ le_rfl] with j h4 hP h6 h7 c hc
        obtain ⟨l, l1, l2, M⟩ := h4 c hc
        obtain ⟨l', m1, m2, m3, m4⟩ := H _ l (f j * P163.clockMesh (p.scale j)) _ (le_max_right _ _) l1 l2 (by
          rw [mesh_mul hP, hf j, ← Real.dist_eq]; exact h6.le)
        exact ⟨l', m1, fun u hu => m2 u (hu.trans (le_max_left _ _)), m3, fun hn => by rw [m4 t le_rfl]; exact h7 l M hn⟩
  · have he : 0 < min ε₁ e₂ := lt_min he₁ h1
    filter_upwards [link_ev g hv he hε K, hend _ (min_le_left _ _), h2 _ (min_le_right ε₁ e₂), h3,
      g.scale.eventually_gt_atTop 1] with j h4 h5 h6 h7 hP c hc
    obtain ⟨l, l1, l2, M⟩ := h4 c hc
    refine ⟨l, l1, l2, ?_, h5 l M⟩
    have h8 := (h6 _ M).2.2
    apply NNReal.coe_injective
    rw [mesh_mul hP, h8]
    have : f j - 1 + 1 = f j := by omega
    congr 1
    exact_mod_cast this

/-- The increments of a caller between two converging steps converge in J1. -/
theorem window_limit (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f h : ℕ → ℕ} {s t : ℝ≥0}
    (hf : StartAt p ω a v f s) (hh : StopAt p ω a v h t) (hle : ∀ᶠ j in atTop, f j ≤ h j)
    {W : ℕ → S12.SidePath} (hW : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → ∀ u, W j u =
      callerPath (p.finite j ω).2.1 c (p.scale j)
        (min (f j * P163.clockMesh (p.scale j) + u) (h j * P163.clockMesh (p.scale j))) -
      callerPath (p.finite j ω).2.1 c (p.scale j) (f j * P163.clockMesh (p.scale j))) :
    Tendsto W atTop (𝓝 (cutPath (path v) s t)) := by
  have hcall := call_ev g hv
  have hst : s ≤ t := by
    rw [← NNReal.coe_le_coe]
    refine le_of_tendsto_of_tendsto (hf.tendsto g hv) (hh.tendsto g hv) ?_
    filter_upwards [hle, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2
    exact (div_le_div_iff_of_pos_right h2).2 (by exact_mod_cast h1)
  let z : ℕ → S12.SidePath := fun j =>
    ((finiteCaller (p.finite j ω) a).map fun c => callerPath (p.finite j ω).2.1 c (p.scale j)).getD (path v)
  have hz : ∀ j c, finiteCaller (p.finite j ω) a = some c → z j = callerPath (p.finite j ω).2.1 c (p.scale j) :=
    fun j c hc => by simp [z, hc]
  refine cut_tendsto (z := z) (A := fun j => f j * P163.clockMesh (p.scale j))
    (B := fun j => h j * P163.clockMesh (p.scale j)) hst ?_ (fun ε hε K => ?_) ?_
  · rw [← NNReal.tendsto_coe]
    refine (hh.tendsto g hv).congr' ?_
    filter_upwards [g.scale.eventually_gt_atTop 1] with j hP
    rw [mesh_mul hP]
  · filter_upwards [pinned g hv hf hh hst hε K, hcall] with j h1 ⟨c, hc⟩
    rw [hz j c hc]
    exact h1 c hc
  · filter_upwards [hW, hcall] with j h1 ⟨c, hc⟩ u
    rw [hz j c hc]
    exact h1 c hc u

end CriticalFK.P966
