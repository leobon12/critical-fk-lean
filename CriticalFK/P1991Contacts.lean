import CriticalFK.P1991Disk
import CriticalFK.P1991Defs
import CriticalFK.P1991Mate
import CriticalFK.P2037
import CriticalFK.P1992
import CriticalFK.P1991Clock

/-! P1991: **`Contacts` for every exploration of every surface** (`contacts_every`): the facts on one fresh disk (`P1991Disk`), brought to all callers by `P1862.transfer`, in words of the sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S07 (branchPath sidePath sideJump IsJump jumpComponent)
open CriticalFK.I01
open K13 (Met Data Input IsExploration)
open P1552 (Full Visits life track side jump piece)
open P1553 (aim height rimSpot)
open S10 (childDomain)
open P1862 (marks filling br Piece Stay between)

section Sphere
variable {f : ℂ → Sph} (hf : Continuous f) (hi : InjOn f (Metric.closedBall 0 1))
include hf hi

theorem closure_embed {A : Set ℂ} (hA : A ⊆ Metric.ball 0 1) {y : ℂ} (hy : ‖y‖ ≤ 1) : f y ∈ closure (f '' A) ↔ y ∈ closure A := by
  have hc : closure A ⊆ Metric.closedBall (0 : ℂ) 1 := closure_minimal (hA.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have e : closure (f '' A) = f '' closure A := (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hc).image hf).isClosed.closure_subset_iff.2 (image_mono subset_closure) |>.antisymm
    (image_closure_subset_closure_image hf)
  rw [e]
  exact ⟨fun ⟨x, hx, h⟩ => hi (hc hx) (mem_closedBall_zero_iff.2 hy) h ▸ hx, mem_image_of_mem f⟩
end Sphere

variable {w : Full} {V : Visits}

/-- One caller. -/
structure Good1 (r : P1832.Tour) (n : ℕ) : Prop where
  rim : Rim (marks r n) (P1862.height r n) (filling r n)
  run : ∀ j, P1860.NiceRun (K13.branchOf r.2.1 n j)
  inside : ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life r.2 n j → ‖(K13.branchOf r.2.1 n j).exploration.geometry.trunk u‖ ≤ 1
  cont : Continuous (K13.quantum r.2.1 n).embed
  inj : InjOn (K13.quantum r.2.1 n).embed (Metric.closedBall 0 1)

section One
variable {r : P1832.Tour} {n : ℕ} (G : Good1 r n)
include G

omit G in
theorem br_eq (r : P1832.Tour) (n j : ℕ) : br (marks r n) (P1862.height r n) (filling r n) j = K13.branchOf r.2.1 n j := rfl

theorem Good1.matched (j : ℕ) : S07.MatchedJumps (K13.branchOf r.2.1 n j) := by
  obtain ⟨H, g, e, E, -⟩ := G.rim.full j
  rw [br_eq] at e
  rw [e]; exact E.env.smp.matched

theorem Good1.within (j : ℕ) (σ : S07.Side) (t : ℝ≥0) : P2037.pieceB (K13.branchOf r.2.1 n j) σ t ⊆ Metric.ball 0 1 := by
  obtain ⟨τ, S⟩ := G.rim.split
  have := S.inside j σ t
  rwa [br_eq] at this

theorem Good1.down {j : ℕ} {σ : S07.Side} {t : ℝ≥0} (h : Down r.2 n j σ t) :
    ∃ k, Piece (marks r n) (P1862.height r n) (filling r n) j (t,σ) k ∧ piece r.2 n j σ t = (K13.quantum r.2.1 n).embed '' childDomain k ∧
      childDomain k ⊆ Metric.ball 0 1 := by
  have hj : IsJump (branchPath (K13.branchOf r.2.1 n j)) (t,σ) := ⟨h.1, h.2.1, h.2.2.ne⟩
  have hM := G.matched j
  obtain ⟨m, ⟨c, h1, h2, h3⟩, -⟩ := hM.2 (t,σ) hj
  have hc := component_eq hM h1 h2 h3 hj
  have hw := G.within j σ t
  unfold P2037.pieceB at hw
  rw [hc] at hw
  refine ⟨c, ?_, ?_, hw⟩
  · unfold Piece; rw [br_eq]; exact ⟨hj, hc⟩
  · unfold piece; rw [hc]; rfl

theorem Good1.stays {j : ℕ} {σ : S07.Side} {t : ℝ≥0} (h : Down r.2 n j σ t) (i : ℕ) : Passes r.2 n j σ t i ↔ aim r.2 n i ∈ closure (piece r.2 n j σ t) := by
  obtain ⟨k, hk, e, hs⟩ := G.down h
  rw [e]
  refine Iff.trans ?_ (closure_embed G.cont G.inj hs (G.rim.circle i).le).symm
  refine Iff.trans ?_ (G.rim.stays hk h.2.2 i)
  cases σ <;> exact Iff.rfl

theorem Good1.some {j : ℕ} {σ : S07.Side} {t : ℝ≥0} (h : Down r.2 n j σ t) : (∃ i, Passes r.2 n j σ t i) ↔ HasArc (rimSet r.2 n) (closure (piece r.2 n j σ t)) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk, e, hs⟩ := G.down h
    have hS : Stay _ _ _ j (t,σ) i := (G.rim.stays hk h.2.2 i).2 ((closure_embed G.cont G.inj hs (G.rim.circle i).le).1 (e ▸ (G.stays h i).1 hi))
    obtain ⟨K, K1, K2, K3, K4⟩ := G.rim.arc_in hk h.2.2 hS
    refine ⟨((K13.quantum r.2.1 n).embed '' K)ᶜ, (K1.image G.cont).isClosed.isOpen_compl, ⟨aim r.2 n i, ?_, ⟨_, G.rim.circle i, rfl⟩⟩, ?_⟩
    · rintro ⟨z, hz, hz'⟩
      exact K3 (G.inj (mem_closedBall_zero_iff.2 (K2 z hz).le) (mem_closedBall_zero_iff.2 (G.rim.circle i).le) hz' ▸ hz)
    · rintro _ ⟨h1, z, hz, rfl⟩
      have hz : ‖z‖ = 1 := hz
      rw [e]
      exact (closure_embed G.cont G.inj hs hz.le).2 (K4 z hz fun k => h1 ⟨z, k, rfl⟩)
  · rintro ⟨O, hO, ⟨_, h1, z, hz, rfl⟩, h2⟩
    obtain ⟨_, h3, i, rfl⟩ := mem_closure_iff.1 (G.rim.dense z hz) _ (hO.preimage G.cont) h1
    exact ⟨i, (G.stays h i).2 (h2 ⟨h3, _, G.rim.circle i, rfl⟩)⟩

theorem Good1.gone (j : ℕ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) (i : ℕ) : rimSpot r.2 n j u i = none ↔ ∃ t ≤ u, ∃ σ, Down r.2 n j σ t ∧ Passes r.2 n j σ t i := by
  have h1 : rimSpot r.2 n j u i = none ↔ ∀ a, sInf (side r.2 n j a '' Iic u) ≤ height r.2 n j a i := by
    unfold rimSpot
    split_ifs with a b
    · exact ⟨fun h => by simp at h, fun h => absurd a (not_lt.2 (h .right))⟩
    · exact ⟨fun h => by simp at h, fun h => absurd b (not_lt.2 (h .left))⟩
    · exact ⟨fun _ a => by cases a <;> exact not_lt.1 ‹_›, fun _ => rfl⟩
  have e : ∀ a, height r.2 n j a i = between (marks r n) j a i := fun a => by cases a <;> rfl
  rw [h1]
  refine Iff.trans (forall_congr' fun a => by rw [e a]; exact Iff.rfl) ((G.rim.gone i j hu).trans ?_)
  refine exists_congr fun t => and_congr_right fun _ => exists_congr fun σ => ?_
  have e2 : Stay (marks r n) (P1862.height r n) (filling r n) j (t,σ) i ↔ Passes r.2 n j σ t i := by unfold Passes; rw [e σ]; exact Iff.rfl
  rw [e2]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a.1, a.2.1, b⟩, c⟩, fun ⟨a, c⟩ => ⟨⟨a.1, a.2.1, a.2.2.ne⟩, a.2.2, c⟩⟩

/-- The trunk is continuous from the left. -/
theorem Good1.left (j : ℕ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < life r.2 n j) : Tendsto (track r.2 n j) (𝓝[<] t) (𝓝 (track r.2 n j t)) := by
  have h := G.run j
  have hfin : life r.2 n j ≠ ⊤ := h.dies.ne
  have h1 : t < (life r.2 n j).toNNReal := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]; exact ht
  have h2 : ContinuousWithinAt (S07.completedTrunk (K13.branchOf r.2.1 n j)) (Iio t) t := (h.trunk.1 t ⟨zero_le, h1.le⟩).mono fun s hs => ⟨zero_le, (le_of_lt hs).trans h1.le⟩
  have h3 := (G.cont.tendsto _).comp h2
  rw [S07.completedTrunk_before _ t ht] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  show (K13.quantum r.2.1 n).embed _ = _
  rw [S07.completedTrunk_before _ s (lt_trans (ENNReal.coe_lt_coe.2 hs) ht)]; rfl

theorem Good1.keep {j : ℕ} {σ : S07.Side} {t : ℝ≥0} (h : Down r.2 n j σ t) {i : ℕ} (hp : Passes r.2 n j σ t i) : (t : ℝ≥0∞) < life r.2 n i ∧ track r.2 n i t = track r.2 n j t := by
  obtain ⟨τ, S⟩ := G.rim.split
  have hS : Stay (marks r n) (P1862.height r n) (filling r n) j (t,σ) i := by cases σ <;> exact hp
  have hj : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) (t,σ) := ⟨h.1, h.2.1, h.2.2.ne⟩
  obtain ⟨hij, ht⟩ := S.of_stay j i _ hj hS
  replace ht : τ j i = t := ht
  have hl : (t : ℝ≥0∞) < life r.2 n i := by rw [← ht, S.symm]; exact S.life i j hij.symm
  refine ⟨hl, ?_⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h.1⟩
  refine tendsto_nhds_unique (G.left i hl) ((G.left j h.2.1).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact congrArg (K13.quantum r.2.1 n).embed (S.agree j i hij s (by rw [ht]; exact hs) s le_rfl).1

theorem Good1.simple (j : ℕ) : InjOn (track r.2 n j) {u | (u : ℝ≥0∞) < life r.2 n j} := by
  intro u hu v hv e
  have h := G.run j
  have hfin : life r.2 n j ≠ ⊤ := h.dies.ne
  have key : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < life r.2 n j → u ∈ Icc 0 (life r.2 n j).toNNReal := fun hu =>
    ⟨zero_le, (ENNReal.coe_le_coe.1 (by rw [ENNReal.coe_toNNReal hfin]; exact hu.le))⟩
  have h1 := G.inj (mem_closedBall_zero_iff.2 (G.inside j u hu)) (mem_closedBall_zero_iff.2 (G.inside j v hv)) e
  refine h.trunk.2 (key hu) (key hv) ?_
  rw [S07.completedTrunk_before _ u hu, S07.completedTrunk_before _ v hv]; exact h1
end One

theorem contacts_of (h : ∀ n, Met w.2.1 n → Good1 (w.1.1,w.2) n) (hT : P1552.Tour w V) : Contacts w V := by
  have g : ∀ n, P1552.Visited V n → Good1 (w.1.1,w.2) n := fun n ⟨a, ha⟩ => h n (ha ▸ tour_met hT.1 a)
  exact ⟨fun n hv j σ t hd i => (g n hv).stays hd i, fun n hv j σ t hd => (g n hv).some hd, fun n hv j u hu i => (g n hv).gone j hu i,
    fun n hv j σ t hd i hp => (g n hv).keep hd hp, fun n hv j => (g n hv).simple j⟩

/-- The named steps. -/
structure Steps : Prop where
  cut : P1860.CutInputs
  fork : CriticalFK.S44.Q13_fork
  branches : CriticalFK.S07.P5_7a
  read : CriticalFK.S44.CriticalReadout_measurable
  law : CriticalFK.S44.Q17_law
  loops : CriticalFK.S02.CLE4SphereLaw
  walls : CriticalFK.S10.P6_1

theorem good1_ae (H : Steps) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Good1 r n := by
  filter_upwards [P1902.Gap3_of H.loops H.walls Λ q inferInstance hΛ hq,
    P1862.transfer P472.limit4 (rim_ae H.cut.h53' H.cut.mixed H.cut.dense H.cut.clock H.fork H.branches H.read H.law) Λ q inferInstance hΛ hq, P1860.nice_ae H.cut hq, hq.shown]
    with r h1 h2 h3 h4 n hn
  obtain ⟨k, hk⟩ := h1.2 n hn
  have R := h2 n hn k hk
  refine ⟨R, (h3 n hn).run, fun j u hu => ?_, (K13.quantum r.2.1 n).continuous_embed, ?_⟩
  · obtain ⟨H, g, e, E, -⟩ := R.full j
    have hb : K13.branchOf r.2.1 n j = _ := e
    rw [hb]
    exact P100.trace_le E.env.smp.crit.gen.fair E.env.smp.marks _
  · have := (h4.charts n hn).2.1
    rwa [P112.closureD] at this

/-- **`Contacts` for every kind of surface.** -/
theorem contacts_every (H : Steps) : Everywhere Contacts := by
  intro κ Ω _ _ x T F L hx q hq
  have := K13.surface_finite hx.1
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.loops H.walls.1)
  exact (P1992.lower hF hx.1 hq (good1_ae H (K13.surface_onSphere hx.1) hq)).mono fun w h V hV => contacts_of h hV

end CriticalFK.P1991
#print axioms CriticalFK.P1991.contacts_every
