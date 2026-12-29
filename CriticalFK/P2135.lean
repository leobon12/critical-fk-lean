import CriticalFK.P2135Cuts
import CriticalFK.P2067Plan

/-! P2135: `P2067.Gap1`, a chart cuts shapes. At one good sample every request of a legal list whose pieces are pairwise separate cuts out a shape of the tree (`shape_at`). The clauses `HasExploration` and `Below` of the
goal are not used. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2135
open S08 I01 P1153 P1374 P1160
open P2036 (nd)
open P1995 (Picks TreeName jumpOf)
open P2067 (JumpIs CutAt RingCut Alive TreeFine Shape)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The slice of an admissible chunk is not empty: its cuts are ordered. -/
theorem chunk_cuts {X : PalmSample} {P : ℝ} {q : MosaicRequests} {u : MosaicMarks} {i : ℕ} {A : S12.Address} {ε : ℚ} {t t' : MosaicTime}
    (h : (readMosaicPiece X P q u i (.chunk A ε t t')).Valid P q u) :
    t.Interior u ∧ t'.Interior u ∧ t.isJumpCut = false ∧ t'.isJumpCut = false ∧ mosaicTime u t' ≤ 1 ∧ mosaicTime u t < mosaicTime u t' := by
  have h1 := h.2.2.2
  rw [P562.readMosaicPiece_request] at h1
  obtain ⟨-, i1, i2, i3, i4, -, i6, i7, -⟩ := h1
  refine ⟨i1, i2, i3, i4, i6, ?_⟩
  simp only [readMosaicPiece] at i7
  split at i7
  · exact absurd i7 (lt_irrefl _)
  · exact P1867.lt_of_floor (Nat.cast_nonneg _) i7

theorem central_cuts {X : PalmSample} {P : ℝ} {q : MosaicRequests} {u : MosaicMarks} {i : ℕ} {t t' : MosaicTime}
    (h : (readMosaicPiece X P q u i (.central t t')).Valid P q u) :
    t.Interior u ∧ t'.Interior u ∧ t.isJumpCut = false ∧ t'.isJumpCut = false ∧ mosaicTime u t' ≤ 1 ∧ mosaicTime u t < mosaicTime u t' := by
  obtain ⟨-, -, -, i1, i2, i3, i4, -, i6, i7, -⟩ := h
  exact ⟨i1, i2, i3, i4, i6, P1867.lt_of_floor (Nat.cast_nonneg (palmBlue X)) i7⟩

theorem ring_cuts {u : MosaicMarks} (hf : P1867.Fair u) {t t' : MosaicTime}
    (h : t.Interior u ∧ t'.Interior u ∧ t.isJumpCut = false ∧ t'.isJumpCut = false ∧ mosaicTime u t' ≤ 1 ∧ mosaicTime u t < mosaicTime u t') :
    ∃ c c', RingCut u t c ∧ RingCut u t' c' ∧ c < c' := by
  obtain ⟨i1, i2, i3, i4, i6, i7⟩ := h
  exact ⟨_, _, ring_cut hf i1 i3 (i7.le.trans i6), ring_cut hf i2 i4 i6, i7⟩

/-- Limits of steps which agree from some size on. -/
theorem steps_congr {F f : ℕ → ℕ} {W : ℕ → ℝ} {s : ℝ} (hs : Tendsto (fun j => (f j : ℝ) / W j) atTop (𝓝 s)) (h : ∀ᶠ j in atTop, F j = f j) :
    Tendsto (fun j => (F j : ℝ) / W j) atTop (𝓝 s) := hs.congr' (h.mono fun j hj => by simp only [hj])

section sample
variable (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h)
  (hS : ∀ᶠ j in atTop, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h u).Pairwise MosaicPiece.Separate)
  (hq : Quiet (x.primary.limit ω) u) {i : ℕ} {b : S12.Address}
include S hl hS hq

/-- **Sweeps.** -/
theorem sweep_shape {A : S12.Address} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep A t t')) (hb : TreeName (surfaceInput x ω) A b) :
    ∃ s s', CutAt (surfaceInput x ω) (mosaicRequests h) u A b true t s ∧ CutAt (surfaceInput x ω) (mosaicRequests h) u A b false t' s' ∧ s < s' ∧ Alive (surfaceInput x ω) b s' := by
  have g := S.sam.fine.base
  have hG := S.sam.fine.good
  have hf : P873.Follows x.primary ω A b := follows_of S hl hr hb
  obtain ⟨a, v, f, k, s, τ, ha, hfa, hst, hlife, -, -, s1, s2, h3⟩ := P1866.sweep_ends g hG hq hl hS hr
  obtain rfl := follows_unique S hf hfa
  obtain rfl : v = nd (surfaceInput x ω) b := Sum.inr.inj (ha.symm.trans ((P2066.facts_of S).tree.node b))
  have hV := hl.at hr
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  have v2 := hV.mono fun j hj => hj.2.2.2.2.1
  have lt : ∀ᶠ j in atTop, requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t <
      requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t' := h3.mono fun j hj => by rw [hj.2.1, hj.2.2]; exact hj.1
  have l1 := steps_congr s1.1 (h3.mono fun j hj => hj.2.1)
  have l2 := steps_congr s2.1 (h3.mono fun j hj => hj.2.2)
  refine ⟨s, τ, cut_at S hl hq hf v1 l1 (fun _ i' e => ?_) (fun h => by cases h), cut_at S hl hq hf v2 l2 (fun h => by cases h) fun _ => ⟨fun e => ?_, fun i' e => ?_⟩, hst, ?_⟩
  · obtain ⟨j, w1, w2, w3⟩ := (v1.and (lt.and hS)).exists
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (w1.2.2 i' (.inl e))
    have e1 : requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t = n := by rw [e]; simp [requestStep, hn]
    exact P1866.sweep_avoids w3 hr hn e1.le (e1 ▸ w2)
  · obtain ⟨j, w⟩ := lt.exists
    rw [e] at w
    exact absurd w (Nat.not_lt_zero _)
  · obtain ⟨j, w1, w2, w3⟩ := (v2.and (lt.and hS)).exists
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (w1.2.2 i' (.inr e))
    have e1 : requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t' = n + 1 := by rw [e]; simp [requestStep, hn]
    exact P1866.sweep_avoids w3 hr hn (by omega) (by omega)
  · obtain ⟨k', τ', c1, c2, -, c3⟩ := P1866.cut_end g hG ha hf hl.positive hq v2
    have e : τ = τ' := NNReal.coe_injective (tendsto_nhds_unique l2 (steps_congr (c1.tendsto g ha) c3))
    exact alive_at S hlife (e ▸ c2)

/-- **Terminals.** -/
theorem terminal_shape {A : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.terminal A t)) (hb : TreeName (surfaceInput x ω) A b) :
    ∃ s, CutAt (surfaceInput x ω) (mosaicRequests h) u A b true t s ∧ Alive (surfaceInput x ω) b s := by
  have g := S.sam.fine.base
  have hf : P873.Follows x.primary ω A b := follows_of S hl hr hb
  have hv := (P2066.facts_of S).tree.node b
  have hV := hl.at hr
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  obtain ⟨f, s, c1, c2, -, c3⟩ := P1866.cut_end g S.sam.fine.good hv hf hl.positive hq v1
  refine ⟨s, cut_at S hl hq hf v1 (steps_congr (c1.tendsto g hv) c3) (fun _ i' e => ?_) (fun h => by cases h),
    alive_at S (end_life g hv hf c1 ?_) c2⟩
  · obtain ⟨j, w1, w3⟩ := (v1.and hS).exists
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (w1.2.2 i' (.inl e))
    have e1 : requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t = n := by rw [e]; simp [requestStep, hn]
    exact P1866.terminal_avoids w3 hr hn e1.le
  · filter_upwards [hV, c3] with j h1 h2
    rw [← h2]; exact h1.2.1

/-- **Every request of a good chart cuts out a shape**, at one sample. -/
theorem shape_at (hf : P1867.Fair u) {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hb : TreeName (surfaceInput x ω) r.address b) (ρ : S12.Address → ℝ → ST1.Sphere) :
    ∃ K, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b K r := by
  cases r with
  | fresh A => exact ⟨_, rfl⟩
  | sweep A t t' =>
    obtain ⟨s, s', h1, h2, h3, h4⟩ := sweep_shape S hl hS hq hr hb
    exact ⟨_, s, s', h1, h2, h3, h4, rfl⟩
  | terminal A t =>
    obtain ⟨s, h1, h2⟩ := terminal_shape S hl hS hq hr hb
    exact ⟨_, s, h1, h2, rfl⟩
  | bridge A ε =>
    obtain ⟨n, k, τ, h1⟩ := jump_request S hl hr hb rfl
    exact ⟨_, n, k, τ, h1, rfl⟩
  | face A ε =>
    obtain ⟨n, k, τ, h1⟩ := jump_request S hl hr hb rfl
    exact ⟨_, n, k, τ, h1, rfl⟩
  | chunk A ε t t' =>
    obtain ⟨n, k, τ, h1⟩ := jump_request S hl hr hb rfl
    obtain ⟨j, hj⟩ := (hl.at hr).exists
    obtain ⟨c, c', h2, h3, h4⟩ := ring_cuts hf (chunk_cuts hj)
    exact ⟨_, n, k, τ, c, c', h1, h2, h3, h4, rfl⟩
  | central t t' =>
    obtain ⟨j, hj⟩ := (hl.at hr).exists
    obtain ⟨c, c', h2, h3, h4⟩ := ring_cuts hf (central_cuts hj)
    exact ⟨_, c, c', h2, h3, h4, rfl⟩

end sample

/-- **A chart cuts shapes**: `P2067.Gap1`. -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2067.Gap1 := by
  intro κ Ω _ x hx _ c m
  have sf := P599.marks_sfinite
  have hk := P1621.kind_of_surface hx
  obtain ⟨hP, mt, -⟩ := P1468.marked_tree (P599.marked_of_surface κ x hx)
  have quiet := Measure.ae_ae_of_ae_prod (quiet_ae mt ((P1692.base_ae hk h1 h3).mono fun ω h => h.2))
  filter_upwards [P1860.fit_ae h1 h3 hx, quiet] with ω S hω
  filter_upwards [hω, P1867.fair_ae] with u hq hf hs _ i r hr b hb ρ
  obtain ⟨bound, hs⟩ := hs
  have hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) u := Eventually.mono hs fun j hj => hj.2
  exact shape_at S.1 (hc.mono fun j hj => hj.1.2.1) (hc.mono fun j hj => hj.1.2.2.1) hq hf hr hb ρ

end CriticalFK.P2135
#print axioms CriticalFK.P2135.Gap1_of
