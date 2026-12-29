import CriticalFK.P2148Clock
import CriticalFK.P2078Limits
import CriticalFK.P2110Small

/-! P2146, part 3 (one good sample): what is small. `cores_small`: all but finitely many callers have a small core. `rest_small`: near the end of its life little is left of a caller. `sweeps_small`: short passages of a caller are small, if they
avoid the births of finitely many children. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open I01 P1153 P1374 P1847
open P598 (BornAt nodeAt kid core rest)
open P1587 (rawCore)
open P1996 (span)
open P2036 (nd)
open P2067 (Alive)
open P2148 (Fine point)

/-- All distances are at most ε. -/
def Tiny (ε : ℝ) (S : Set ST1.Sphere) : Prop := ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ ε

theorem Tiny.mono {ε : ℝ} {S T : Set ST1.Sphere} (h : Tiny ε T) (hs : S ⊆ T) : Tiny ε S := fun p hp q hq => h p (hs hp) q (hs hq)

/-! ### Finite states -/

/-- Before a step there is a state. -/
theorem state_there {x : PalmSample} {a : S12.Address} {l i : ℕ} {e} (hli : l ≤ i) (he : (requestTrace x a)[i]? = some e) : ∃ y, requestState x a l = some y := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at he
  | some c =>
    have h1 : i < (callerTrace x.2.1 c).length := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa [requestTrace, hc] using this
    rcases l with - | l
    · exact ⟨_, by simp only [requestState, hc]; rfl⟩
    · refine ⟨((callerTrace x.2.1 c)[l]'(by omega)).after, ?_⟩
      simp [requestState, hc, List.getElem?_eq_getElem (show l < (callerTrace x.2.1 c).length by omega)]

theorem state_next {x : PalmSample} {a : S12.Address} {l : ℕ} {e} (he : (requestTrace x a)[l]? = some e) : requestState x a (l+1) = some e.after := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at he
  | some c =>
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at he
    simp [requestState, hc, he]

/-- What is cut off later lies in the state. -/
theorem child_there {x : PalmSample} {a : S12.Address} {l i : ℕ} (hli : l ≤ i) {y} (hy : requestState x a l = some y) : ∀ {e}, (requestTrace x a)[i]? = some e →
    ∃ z, requestState x a i = some z ∧ e.child.cell ⊆ z.disk.cell ∧ z.disk.cell ⊆ y.disk.cell := by
  induction i, hli using Nat.le_induction with
  | base => intro e he; obtain ⟨h1, h2⟩ := P872.request_step hy he; exact ⟨y, hy, (P1374.event_cells h2 h1).1, subset_rfl⟩
  | succ i hi ih =>
    intro e he
    have hl := (List.getElem?_eq_some_iff.1 he).1
    have h0 := List.getElem?_eq_getElem (show i < (requestTrace x a).length by omega)
    obtain ⟨z, z1, -, z3⟩ := ih h0
    obtain ⟨g1, g2⟩ := P872.request_step z1 h0
    have h3 := state_next h0
    obtain ⟨h1, h2⟩ := P872.request_step h3 he
    exact ⟨_, h3, (P1374.event_cells h2 h1).1, (P1374.event_cells g2 g1).2.trans z3⟩

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem unif (x : RawSurfaceData Ω) (ω : Ω) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ z z', dist z z' < η → dist (P2078.Φ x ω z) (P2078.Φ x ω z') < ε :=
  Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2078.Φ x ω).continuous) ε hε

/-- The core of a caller lies in its limit cell. -/
theorem core_cell (S : P1860.Fit x ω) (a : S12.Address) : rawCore (surfaceInput x ω) a ⊆ closure ((x.primary.limit ω).cell a) := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, h1⟩, h2⟩ := ((P2078.core_near S a hz (half_pos hε)).and (S.cells a (ε/2) (half_pos hε))).exists
  obtain ⟨y, hy, h3⟩ := h2 w hw
  exact ⟨y, hy, by linarith [dist_triangle z w y]⟩

/-- **All but finitely many callers have a small core.** -/
theorem cores_small (S : P1860.Fit x ω) {ε : ℝ} (hε : 0 < ε) : ∃ T : Set S12.Address, T.Finite ∧ ∀ a ∉ T, Tiny ε (core .marks (surfaceInput x ω) a) := by
  obtain ⟨η, h0, h1⟩ := unif x ω hε
  obtain ⟨A, hA⟩ := S.mesh (η/2) (half_pos h0)
  refine ⟨A, A.finite_toSet, fun a ha => ?_⟩
  have h2 := hA a ⟨ha, P1160.present_all S.sam.fine.good a⟩
  rw [P2078.core_chart]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  refine (h1 z z' ?_).le
  exact (P2110.dist_closure (fun p hp q hq => (h2 p hp q hq).le) (core_cell S a hz) (core_cell S a hz')).trans_lt (half_lt_self h0)

/-- **Near the end of its life little is left of a caller.** -/
theorem rest_small (S : P1860.Fit x ω) (a : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∃ σ : ℝ≥0, Alive (surfaceInput x ω) a σ ∧ ∀ s, σ ≤ s → Tiny ε (rest .marks (surfaceInput x ω) a s) := by
  obtain ⟨η, h0, h1⟩ := unif x ω hε
  have H := S.sam.fine
  have hv := (P2066.facts_of S).tree.node a
  obtain ⟨hfin, t, ht0, ht, hend⟩ := H.stop a (η/4) (by positivity) _ hv
  obtain ⟨σ, q1, q2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hσ : t < σ := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le ENNReal.coe_ne_top).1 q1
    simpa using this
  have hN : nodeAt (surfaceInput x ω) a = some (nd (surfaceInput x ω) a) := by unfold nodeAt; rw [show (surfaceInput x ω).1 a = _ from hv]
  refine ⟨σ, ⟨_, hN, q2⟩, fun s hs => ?_⟩
  have hT := T_atTop H.base.scale
  -- one child, at late sizes
  have near : ∀ {i k τ}, BornAt (surfaceInput x ω) a i k τ → s < τ → ∀ᶠ j in atTop, ∃ z, requestState (x.primary.finite j ω) a ⌈t * T x.primary j⌉₊ = some z ∧
      finitePrimaryCell x.primary ω j (kid a i) ⊆ x.primary.placement ω j '' z.disk.cell := fun {i k τ} hb hτ => by
    obtain ⟨I, r1, r2⟩ := P2078.kid_of S hb
    have h3 : t < τ := hσ.trans (NNReal.coe_lt_coe.2 (hs.trans_lt hτ))
    filter_upwards [r2, (at_tendsto H.base hv r1).eventually_const_lt h3, hT.eventually_gt_atTop 0] with j ⟨e, c, e1, e2, e3⟩ k1 k2
    have k3 : ⌈t * T x.primary j⌉₊ ≤ I j := Nat.ceil_le.2 ((lt_div_iff₀ k2).1 k1).le
    obtain ⟨z, hz⟩ : ∃ z, requestState (x.primary.finite j ω) a ⌈t * T x.primary j⌉₊ = some z := state_there k3 e1
    obtain ⟨z', -, z2, z3⟩ := child_there k3 hz e1
    refine ⟨z, hz, ?_⟩
    rw [P2066.kid_child, kid_cell e3]
    exact image_mono (z2.trans z3)
  have key : Tiny (η/2) (closure (P2078.kidsRaw x ω a fun τ => s < τ)) := fun p hp q hq => by
    refine P2110.dist_closure (fun p hp q hq => ?_) hp hq
    obtain ⟨i, ⟨k, τ, b1, b2⟩, b3⟩ := mem_iUnion₂.1 hp
    obtain ⟨i', ⟨k', τ', c1, c2⟩, c3⟩ := mem_iUnion₂.1 hq
    obtain ⟨j, ⟨z, g1, g2⟩, ⟨z', g3, g4⟩, ⟨w, g5, g6⟩, ⟨w', g7, g8⟩, g9⟩ := ((near b1 b2).and ((near c1 c2).and ((P2078.core_near S _ b3 (ε := η/8) (by positivity)).and ((P2078.core_near S _ c3 (ε := η/8) (by positivity)).and hend)))).exists
    cases g1.symm.trans g3
    have g := g9 _ z (Nat.le_ceil _) g1 w (g2 g5) w' (g4 g7)
    have := dist_triangle4 p w w' q
    rw [dist_comm w' q] at this
    linarith
  have e : rest .marks (surfaceInput x ω) a s = P2078.Φ x ω '' closure (P2078.kidsRaw x ω a fun τ => s < τ) := P2078.kids_chart a _
  rw [e]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  exact (h1 z z' ((key z hz z' hz').trans_lt (half_lt_self h0))).le

end Sample

/-! ### Short passages -/

variable {r : K13.Input × K13.Data} {V : S12.Address → K13.Visit} {a : S12.Address}

/-- **Near a time the passages lie near the place.** -/
theorem local_small (h : Fine r V) {τ : ℝ≥0} (ha : Alive r.1 a τ) {O : Set ST1.Sphere} (hO : IsOpen O) (hin : point r V a τ ∈ O) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t : ℝ≥0, s ∈ Metric.ball τ η → t ∈ Metric.ball τ η → (∀ i k, BornAt r.1 a i k τ → ¬ (s < τ ∧ τ < t)) → span r.1 a s t ⊆ O := by
  obtain ⟨η, h0, h1⟩ := Metric.eventually_nhds_iff.1 (((h.good.cont ha).eventually_mem (hO.mem_nhds hin)).and (P2082.alive_nhds ha))
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = η/2 := ⟨⟨η/2, (half_pos h0).le⟩, rfl⟩
  have hd0 : 0 < d := NNReal.coe_pos.1 (by rw [hd]; exact half_pos h0)
  have h2 : ∀ u : ℝ≥0, τ - d ≤ u → u ≤ τ + d → dist u τ < η := fun u u1 u2 => by
    have u1 : (τ : ℝ) ≤ u + d := by exact_mod_cast tsub_le_iff_right.1 u1
    have u2 : (u : ℝ) ≤ τ + d := by exact_mod_cast u2
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
  have hlt : τ - d < τ + d := tsub_le_self.trans_lt (lt_add_of_pos_right τ hd0)
  have ht : P598.trunk .marks r.1 a (τ - d) (τ + d) ⊆ O := by
    rw [h.good.trunk hlt (h1 (h2 _ hlt.le le_rfl)).2]
    rintro _ ⟨w, ⟨w1, w2⟩, rfl⟩
    obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
    exact (h1 (h2 _ (le_of_add_le_add_left w1) (le_of_add_le_add_left w2))).1
  set K : ℝ → Set ST1.Sphere := fun ε => closure (⋃ i ∈ {i | ∃ k σ c, BornAt r.1 a i k σ ∧ τ - d < σ ∧ σ < τ + d ∧ P598.nodeAt r.1 (kid a i) = some c ∧ P598.perimOf c < ε}, core .marks r.1 (kid a i)) with hK
  have mono : ∀ {ε ε' : ℝ}, ε ≤ ε' → K ε ⊆ K ε' := fun hε => closure_mono (biUnion_mono (fun _ ⟨k, τ, c, q1, q2, q3, q4, q5⟩ => ⟨k, τ, c, q1, q2, q3, q4, q5.trans_le hε⟩) fun _ _ => subset_rfl)
  obtain ⟨⟨ε, hε⟩, he⟩ : ∃ ε : Ioi (0 : ℝ), K ε ⊆ O := by
    refine exists_subset_nhds_of_isCompact' (V := fun ε : Ioi (0 : ℝ) => K ε) (fun x y => ⟨⟨min x.1 y.1, mem_Ioi.2 (lt_min (mem_Ioi.1 x.2) (mem_Ioi.1 y.2))⟩, mono (min_le_left _ _), mono (min_le_right _ _)⟩)
      (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure) (hO.mem_nhdsSet.2 fun x hx => ht ?_)
    exact mem_iInter₂.2 fun ε hε => mem_iInter.1 hx ⟨ε, hε⟩
  have hε : 0 < ε := hε
  have fin : {σ : ℝ≥0 | ∃ i k c, BornAt r.1 a i k σ ∧ P598.nodeAt r.1 (kid a i) = some c ∧ ε / 2 < P598.perimOf c}.Finite := by
    refine ((h.tree.big a (ε / 2) (half_pos hε)).biUnion (t := fun i => {σ | ∃ k, BornAt r.1 a i k σ}) fun i _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro x ⟨k, hx⟩ y ⟨k', hy⟩; exact h.tree.once a i k k' x y hx hy
    · rintro σ ⟨i, k, c, q1, q2, q3⟩; exact mem_iUnion₂.2 ⟨i, ⟨c, q2, q3⟩, k, q1⟩
  obtain ⟨η', h3, h4⟩ := Metric.mem_nhds_iff.1 (((fin.subset (sdiff_subset (t := {τ}))).isClosed.isOpen_compl).mem_nhds (x := τ) fun k => k.2 rfl)
  refine ⟨min d η', lt_min hd0 h3, fun s t hs ht hne => Subset.trans (closure_mono (biUnion_mono ?_ fun _ _ => subset_rfl)) he⟩
  rintro i ⟨k, σ, q1, q2, q3⟩
  obtain ⟨p, c, g1, g2, g3⟩ := id q1
  have hs' := abs_lt.1 (by rw [← NNReal.dist_eq]; exact hs)
  have ht' := abs_lt.1 (by rw [← NNReal.dist_eq]; exact ht)
  have m1 := min_le_left (d : ℝ) η'
  have m2 := min_le_right (d : ℝ) η'
  have q2' := NNReal.coe_lt_coe.2 q2
  have q3' := NNReal.coe_lt_coe.2 q3
  have p2 : σ < τ + d := by rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith [ht'.2]
  have p1 : τ - d < σ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    exact ⟨by linarith [hs'.1], s.2.trans_lt q2'⟩
  refine ⟨k, σ, c, q1, p1, p2, g2, ?_⟩
  by_contra hn
  refine h4 (show σ ∈ Metric.ball τ η' from ?_) ⟨⟨i, k, c, q1, g2, by linarith [not_lt.1 hn]⟩, fun e => ?_⟩
  · rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]; constructor <;> linarith [ht'.2, hs'.1]
  · obtain rfl : σ = τ := e
    exact hne i k q1 ⟨q2, q3⟩

/-- **Short passages are small.** -/
theorem sweeps_small (h : Fine r V) {σ : ℝ≥0} (ha : Alive r.1 a σ) {ε : ℝ} (hε : 0 < ε) : ∃ B : Set ℕ, B.Finite ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s < t → t ≤ σ → (t : ℝ) - s < δ →
    (∀ i ∈ B, ∀ k τ, BornAt r.1 a i k τ → ¬ (s < τ ∧ τ < t)) → Tiny ε (span r.1 a s t) := by
  have hal : ∀ τ : Icc (0 : ℝ≥0) σ, Alive r.1 a τ := fun τ => P2148.alive_mono ha τ.2.2
  choose η h1 h2 using fun τ : Icc (0 : ℝ≥0) σ => local_small h (hal τ) (O := Metric.ball (point r V a τ) (ε/2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun τ : Icc (0 : ℝ≥0) σ => Metric.ball (τ : ℝ≥0) (η τ)) (fun _ => Metric.isOpen_ball) fun u hu => mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self (h1 _)⟩
  obtain ⟨δ, hδ, h3⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ≥0) σ) isCompact_Icc (c := fun τ : t => Metric.ball ((τ : Icc (0 : ℝ≥0) σ) : ℝ≥0) (η τ)) (fun _ => Metric.isOpen_ball) (by rwa [iUnion_subtype])
  refine ⟨⋃ τ ∈ t, {i | ∃ k, BornAt r.1 a i k τ}, t.finite_toSet.biUnion fun τ _ => Set.Subsingleton.finite ?_, δ, hδ, fun s u hsu hu hd hB => ?_⟩
  · rintro i ⟨k, hi⟩ i' ⟨k', hi'⟩; exact h.tree.apart _ _ _ _ _ _ hi hi'
  obtain ⟨τ, hτ⟩ := h3 s ⟨zero_le, hsu.le.trans hu⟩
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hu' : u ∈ Metric.ball s δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hsu))]; exact hd
  have h4 := h2 τ s u (hτ hs) (hτ hu') fun i k hb => hB i (mem_iUnion₂.2 ⟨τ, τ.2, k, hb⟩) k _ hb
  intro p hp q hq
  have := h4 hp
  have := h4 hq
  rw [Metric.mem_ball] at *
  linarith [dist_triangle_right p q (point r V a τ)]

end CriticalFK.P2146
