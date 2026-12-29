import CriticalFK.P2049Count
import CriticalFK.P2137Names

/-! P2049: the large rings of one address a. From some size on they are finitely many (`jumps_bounded`), and the ring with a fixed rank is, along the sizes, one `P1867.RingRun` over one child of a (`rank_run`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2049
open I01 S03 P1153 P1374
open P1867 (RingRun Seen)
open P2067 (turned)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The number of steps above a cutoff is bounded. -/
theorem jumps_bounded {p : PrimaryData Ω} {ω : Ω} (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ) (f : Bool) :
    ∃ N : ℕ, ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ f).length ≤ N := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (fun η hη => finite_big (path v) (top v) hη) hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  refine ⟨J.sup (rk (G (path v)) J) + 1, ?_⟩
  filter_upwards [base_ev g hv hε₀, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP
  by_contra hc
  obtain ⟨τ, h1, -, -, h2⟩ := of_rank M (hS _ le_rfl) hP (List.getElem?_eq_getElem (not_le.1 hc))
  have := Finset.le_sup (f := rk (G (path v)) J) h1
  omega

/-- A step above the cutoff in the list of faces is a face step. -/
theorem jump_face {X : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {l : ℕ} {e} (hl : l ∈ jumpIndices X a P κ true) (he : (requestTrace X a)[l]? = some e) :
    ∃ s runs, e.step = .face s runs := by
  have h := (List.mem_filter.mp hl).2
  rw [he] at h
  cases hs : e.step with
  | bridge s j => simp [hs] at h
  | face s runs => exact ⟨s, runs, rfl⟩

/-- A face step with more than κ P outer bases is in the list. -/
theorem face_jump {X : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {l : ℕ} {e} (he : (requestTrace X a)[l]? = some e) {s runs} (hs : e.step = .face s runs) (h : (κ : ℝ) * P < runs.length) :
    l ∈ jumpIndices X a P κ true := by
  refine List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 he).1, ?_⟩
  rw [he]
  simp only [Option.map_some, hs, true_and, decide_eq_true_eq]
  exact h.trans_le (by exact_mod_cast le_max_left _ _)

/-- The ring of the step with the rank r. -/
def ringAt (X : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (r : ℕ) : RingPanel (ST1.representative X.2.1.1.1) :=
  if h : ∃ q : ℕ × PeelState (ST1.representative X.2.1.1.1) × PeelEvent (ST1.representative X.2.1.1.1), (jumpIndices X a P κ true)[r]? = some q.1 ∧
      requestState X a q.1 = some q.2.1 ∧ (requestTrace X a)[q.1]? = some q.2.2 then facePanel X.2.1 h.choose.2.1 h.choose.2.2 else emptyPanel _

theorem ringAt_eq {X : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {r l : ℕ} {z e} (h1 : (jumpIndices X a P κ true)[r]? = some l) (h2 : requestState X a l = some z)
    (h3 : (requestTrace X a)[l]? = some e) : ringAt X a P κ r = facePanel X.2.1 z e := by
  have h : ∃ q : ℕ × PeelState (ST1.representative X.2.1.1.1) × PeelEvent (ST1.representative X.2.1.1.1), (jumpIndices X a P κ true)[r]? = some q.1 ∧
      requestState X a q.1 = some q.2.1 ∧ (requestTrace X a)[q.1]? = some q.2.2 := ⟨(l, z, e), h1, h2, h3⟩
  unfold ringAt
  rw [dite_eq_left h]
  obtain ⟨q1, q2, q3⟩ := h.choose_spec
  generalize h.choose = q at q1 q2 q3
  obtain ⟨l', z', e'⟩ := q
  obtain rfl : l = l' := Option.some.inj (h1.symm.trans q1)
  obtain rfl : z = z' := Option.some.inj (h2.symm.trans q2)
  obtain rfl : e = e' := Option.some.inj (h3.symm.trans q3)
  rfl

variable {x : RawSurfaceData Ω} {ω : Ω}

/-- **The rings with the rank r are one run over one child.** -/
theorem rank_run (S : P1860.Fit x ω) (S' : Seen x.primary ω) {a : S12.Address} {κ : ℚ} (hκ : 0 < κ) {r : ℕ}
    (h : ∃ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ true)[r]?).isSome) :
    ∃ b ρ, RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ (fun j => ringAt (x.primary.finite j ω) a (x.primary.scale j) κ r) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Paced (ringAt (x.primary.finite j ω) a (x.primary.scale j) κ r) (ε * x.primary.scale j) := by
  have g := S.sam.fine.base
  obtain ⟨v, hv, -⟩ := S'.bits a
  obtain ⟨I, τ, hτ, h0, hI, hs⟩ := jump_selected g hv hκ h
  obtain ⟨I', n, hI', hn⟩ := jump_kid g hv hτ h0
  have key : ∀ᶠ j in atTop, ∃ z e s runs, requestState (x.primary.finite j ω) a (I j) = some z ∧ (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧ e.step = .face s runs ∧
      finiteCaller (x.primary.finite j ω) (P873.child a n) = some (freshCaller (x.primary.finite j ω).2.1 e.child true) ∧
      ringAt (x.primary.finite j ω) a (x.primary.scale j) κ r = facePanel (x.primary.finite j ω).2.1 z e ∧ IsPeelEvent (x.primary.finite j ω).2.1 z e ∧ 0 < e.child.filling.1 := by
    filter_upwards [hs, hn, hI.same g hv hI', kid_pos g hv hI h0] with j j1 ⟨e, c, e1, e2, e3⟩ j3 j4
    rw [← j3] at e1
    obtain ⟨z, z1, z2, -, -⟩ := P1479.state_before e2 e1
    obtain ⟨s, runs, hst⟩ := jump_face (List.mem_of_getElem? j1) e1
    exact ⟨z, e, s, runs, z1, e1, hst, by rw [e3]; simp [detachedCaller, hst], ringAt_eq j1 z1 e1, z2, j4 e e1⟩
  refine ⟨P873.child a n, |G (path v) τ|, ?_, fun ε hε => ?_⟩
  · have ht : turned (surfaceInput x ω) (P873.child a n) = P1867.leftBit (x.primary.limit ω).tree (P873.child a n) := by
      unfold P2067.turned
      rw [ite_eq_right (P1696.child_ne a n).1]; rfl
    rw [ht]
    refine S'.face_run (A := a) (abs_pos.2 h0) (P1311.tendsto_of_close fun ε hε => ?_) (key.mono fun j ⟨z, e, s, runs, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨I j, z, e, s, runs, a1, a2, a3, a4, a5, by rw [a5]; exact P1481.panel_outer a6 a3, a7⟩)
    filter_upwards [key, hI.size g hv (half_pos hε), g.ring a (ε / 2) (half_pos hε), g.scale.eventually_gt_atTop 0]
      with j ⟨z, e, s, runs, _, a2, a3, _, a5, a6, _⟩ q1 q2 hP
    have q3 := q1 e a2
    rw [a3] at q3
    have := P1481.outer_near hP q3 (q2 e (List.mem_of_getElem? a2) s runs a3)
    rw [a5, P1481.panel_outer a6 a3]; linarith
  · filter_upwards [key, (S'.slice ε hε).2 a] with j ⟨z, e, s, runs, _, a2, a3, _, a5, a6, _⟩ q
    rw [a5]
    exact face_paced a6 a3 (q e (List.mem_of_getElem? a2) s runs a3)

end CriticalFK.P2049
#print axioms CriticalFK.P2049.jumps_bounded
#print axioms CriticalFK.P2049.rank_run
