import CriticalFK.P2013Slot
import CriticalFK.P2013Draw

/-! P2013: from ultrafilters to `P1491.Tends`: the pieces of the beginning and of the end of a sequence of drawn explorations. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491

section General
variable {Z : ℕ → Type*} {Y : Type*} [PseudoMetricSpace Y]

/-- `Tends` is tested on sequences along ultrafilters. -/
theorem tends_of {A : ∀ n, Set (Z n)} {h : ∀ n, Z n → Y} {Q : Set Y} [∀ n, Nonempty (Z n)]
    (H : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ q : ∀ n, Z n, (∀ᶠ n in U, q n ∈ A n) →
      ∃ z ∈ Q, Tendsto (fun n => h n (q n)) U (𝓝 z)) : Tends A h Q := by
  intro ε hε
  refine Filter.mem_iff_ultrafilter.2 fun U hU => ?_
  by_contra hcon
  have h1 : ∀ᶠ n in (U : Filter ℕ), ¬ ∀ p ∈ A n, ∃ u ∈ Q, dist (h n p) u < ε := Ultrafilter.eventually_not.2 hcon
  have h2 : ∀ n, ∃ p : Z n, (¬ ∀ p ∈ A n, ∃ u ∈ Q, dist (h n p) u < ε) → p ∈ A n ∧ ¬ ∃ u ∈ Q, dist (h n p) u < ε := fun n => by
    by_cases h3 : ∀ p ∈ A n, ∃ u ∈ Q, dist (h n p) u < ε
    · exact ⟨Classical.arbitrary _, fun h4 => (h4 h3).elim⟩
    · rw [not_forall] at h3
      obtain ⟨p, h3⟩ := h3
      exact ⟨p, fun _ => Classical.not_imp.1 h3⟩
  choose q hq using h2
  obtain ⟨z, hz, h4⟩ := H U hU q (h1.mono fun n hn => (hq n hn).1)
  obtain ⟨n, h5, h6⟩ := (h1.and ((Metric.tendsto_nhds.1 h4) ε hε)).exists
  exact (hq n h5).2 ⟨z, hz, h6⟩

theorem tends_union {A B : ∀ n, Set (Z n)} {h : ∀ n, Z n → Y} {Q : Set Y} (h1 : Tends A h Q) (h2 : Tends B h Q) :
    Tends (fun n => A n ∪ B n) h Q := fun ε hε => by
  filter_upwards [h1 ε hε, h2 ε hε] with n g1 g2 p hp using hp.elim (g1 p) (g2 p)

theorem tends_mono {A B : ∀ n, Set (Z n)} {h : ∀ n, Z n → Y} {Q : Set Y} (h1 : Tends A h Q) (h2 : ∀ᶠ n in atTop, B n ⊆ A n) : Tends B h Q :=
  fun ε hε => by filter_upwards [h1 ε hε, h2] with n g1 g2 p hp using g1 p (g2 hp)

theorem tends_closure [∀ n, TopologicalSpace (Z n)] {A C : ∀ n, Set (Z n)} {h : ∀ n, Z n → Y} {Q : Set Y} (h1 : Tends A h Q)
    (hc : ∀ n, ContinuousOn (h n) (C n)) (hC : ∀ n, IsClosed (C n)) (hs : ∀ᶠ n in atTop, A n ⊆ C n) : Tends (fun n => closure (A n)) h Q := by
  intro ε hε
  filter_upwards [h1 (ε/2) (by linarith), hs] with n g1 g2 p hp
  have h3 : h n p ∈ closure (h n '' A n) := ((hc n p (closure_minimal g2 (hC n) hp)).mono g2).mem_closure_image hp
  obtain ⟨_, ⟨p', hp', rfl⟩, h4⟩ := Metric.mem_closure_iff.1 h3 (ε/2) (by linarith)
  obtain ⟨u, hu, h5⟩ := g1 p' hp'
  exact ⟨u, hu, (dist_triangle _ _ _).trans_lt (by linarith)⟩

theorem away_of {A : ∀ n, Set (Z n)} {h : ∀ n, Z n → Y} {Q Q' : Set Y} (h1 : Tends A h Q) (hQ : IsCompact Q) (hQ' : IsClosed Q')
    (hd : Disjoint Q Q') : Away A h Q' := by
  obtain ⟨r, hr, h2⟩ := Metric.exists_pos_forall_lt_edist hQ hQ' hd
  have hr' : (0:ℝ) < r := hr
  refine ⟨r/2, by linarith, ?_⟩
  filter_upwards [h1 (r/2) (by linarith)] with n g1 p hp u hu
  obtain ⟨z, hz, h3⟩ := g1 p hp
  have h4 := h2 z hz u hu
  rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at h4
  have h5 := dist_triangle_left z u (h n p)
  linarith
end General

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- What is known of a sequence of inner explorations. -/
structure Good (e : PassageCase) (ρ : ℕ → ℝ) (G : ∀ n, DrawnTrace (M n)) (x o : ℕ → ℕ) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere)
    (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) : Prop where
  tr : Traced ρ G x h s X view σ
  rho : Tendsto ρ atTop atTop
  quiet : ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (cutTime s q, a)
  valid : e.regime.Valid
  nums : ∀ᶠ n in atTop, Nums e (ρ n) (unitPerimeter (ρ n)) (G n).trace (o n) ∧ o n < (G n).trace.perimeter
  drew : ∀ n, Drew (G n)
  one : ∀ n, (1:ℝ) < (G n).trace.perimeter
  word : ∀ᶠ n in atTop, (runLengths (splitAt (G n).trace (x n)) (wordOf (G n).trace)).isSome
  cont : ∀ n, ContinuousOn (h n) ((G n).state 0).cell

variable {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x o : ℕ → ℕ} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData}
  {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {e : PassageCase}

/-- Detached disks and first slots of the steps in `A`. -/
def pieces {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) (A : Set ℕ) : Set (ST1.FlagSphere M.1.val) :=
  ⋃ u ∈ A, ((G.child u).cell ∪ (G.state u).slotTrace 0 ∪ (G.state (u+1)).slotTrace 0)

namespace Good
variable (K : Good e ρ G x o h s X view σ)
include K

theorem flow {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) : ∃ l, Flow U ρ G x h s X view σ l := by
  refine exists_flow K.tr hU K.rho K.one ?_ fun n u hu => (K.drew n).fill hu
  filter_upwards [K.tr.target, K.word] with n h1 h2 using ⟨h1.1, h1.2, h2⟩

theorem eta : 0 < e.regime.helperEta := K.valid.2.2.1

theorem limits : Cuts X.path (cutTime s e.regime.helperEta) (cutTime s e.regime.helperOuter) ((e.regime.v : ℝ)/s) ((e.regime.D : ℝ)/s) := by
  obtain ⟨l, F⟩ := K.flow (U := Ultrafilter.of atTop) (Ultrafilter.of_le _)
  exact F.cuts K.rho K.valid (F.ultra (K.nums.mono fun n hn => hn.1)) K.quiet K.eta

theorem unit_large (B : ℝ) : ∀ᶠ n in atTop, B < (e.regime.v : ℝ) * unitPerimeter (ρ n) :=
  ((unit_tendsto K.rho).const_mul_atTop (P1930.reals K.valid).1).eventually (eventually_gt_atTop B)

/-- The ring triangles lie near these pieces. -/
theorem expose {A : ℕ → Set ℕ} {Q : Set ST1.Sphere} (hA : ∀ n, ∀ u ∈ A n, u < (G n).trace.steps.length)
    (H : Tends (fun n => pieces (G n) (A n)) h Q) : Tends (fun n => (G n).trunk (A n)) h Q := by
  intro ε hε
  filter_upwards [H (ε/2) (by linarith), K.tr.exposed (ε/2) (by linarith)] with n h1 h2 p hp
  obtain ⟨u, hu, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨q, hq, h3⟩ := h2 u (hA n u hu) p hp
  obtain ⟨z, hz, h4⟩ := h1 q (mem_iUnion₂.2 ⟨u, hu, hq⟩)
  exact ⟨z, hz, (dist_triangle _ _ _).trans_lt (by linarith)⟩

/-- Pieces whose times lie in the part `I` of the contour. -/
theorem tends_pieces {A : ℕ → Set ℕ} {I : S07.Side → Set ℝ} (hA : ∀ n, ∀ u ∈ A n, u < (G n).trace.steps.length)
    (H : ∀ {U : Ultrafilter ℕ} {l}, (F : Flow U ρ G x h s X view σ l) → ∀ u : ℕ → ℕ, (∀ᶠ n in U, u n ∈ A n) →
      (∀ w : ℕ → ℕ, (w = u ∨ w = fun n => u n + 1) → (∀ t p, Mid U G X.path l w t p → stateCoordinate X.path .right t p ∈ I .right) ∧
        (Late U G X.path w → S07.contourEnd X.path .right ∈ I .right)) ∧
      ∀ j c a, X.piece j = some c → P489.IsJ X.branch c a → (∀ᶠ n in U, σ j n = u n) →
        Icc (S07.contourBefore X.path a c.time) (S07.contourAfter X.path a c.time) ⊆ I a) :
    Tends (fun n => pieces (G n) (A n)) h (view '' fill X I) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (M n).1.val) := fun n => ⟨(slotTrace_nonempty ((G n).state 0) 0).some⟩
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := K.flow hU
  have h1 : ∀ n, ∃ u, q n ∈ pieces (G n) (A n) → u ∈ A n ∧
      q n ∈ ((G n).child u).cell ∪ ((G n).state u).slotTrace 0 ∪ ((G n).state (u+1)).slotTrace 0 := fun n => by
    by_cases h2 : q n ∈ pieces (G n) (A n)
    · obtain ⟨u, hu, h3⟩ := mem_iUnion₂.1 h2; exact ⟨u, fun _ => ⟨hu, h3⟩⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose u hu using h1
  have h2 : ∀ᶠ n in U, u n ∈ A n := hq.mono fun n hn => (hu n hn).1
  have h3 := hq.mono fun n hn => (hu n hn).2
  obtain ⟨g1, g2⟩ := H F u h2
  have h4 : ∀ᶠ n in U, u n < (G n).trace.steps.length := h2.mono fun n hn => hA n _ hn
  simp only [mem_union] at h3
  rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or] at h3
  rcases h3 with (h3 | h3) | h3
  · obtain ⟨z, hz, h5⟩ := F.child_fill (h4.mono fun n hn => hn.le) h3 (g1 u (.inl rfl)).1 (g1 u (.inl rfl)).2 g2
    exact ⟨_, mem_image_of_mem _ hz, h5⟩
  · obtain ⟨z, hz, h5⟩ := F.tip_fill (h4.mono fun n hn => hn.le) h3 (g1 u (.inl rfl)).1 (g1 u (.inl rfl)).2
    exact ⟨_, mem_image_of_mem _ (.inl hz), h5⟩
  · obtain ⟨z, hz, h5⟩ := F.tip_fill (u := fun n => u n + 1) (h4.mono fun n hn => hn) h3 (g1 _ (.inr rfl)).1 (g1 _ (.inr rfl)).2
    exact ⟨_, mem_image_of_mem _ (.inl hz), h5⟩

/-- Slots of small depth, at the start or at the first cut. -/
theorem tends_shallow {κ : ℝ} (h0 : 0 ≤ κ) (h6 : κ ≤ 34/5) {B : ∀ n, Set (ST1.FlagSphere (M n).1.val)}
    (hB : ∀ᶠ n in atTop, ∀ p ∈ B n, ∃ i ≤ helperInner e (ρ n), ∃ k < ((G n).state i).filling.1, p ∈ ((G n).state i).slotTrace k ∧
      dep ((G n).state i).filling.1 k ≤ κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n))) :
    Tends B h (view '' skel X (start X.path (cutTime s e.regime.helperEta) ((e.regime.v : ℝ)/s) (κ + 1/5))) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (M n).1.val) := fun n => ⟨(slotTrace_nonempty ((G n).state 0) 0).some⟩
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := K.flow hU
  have h1 : ∀ n, ∃ i k, (∃ i ≤ helperInner e (ρ n), ∃ k < ((G n).state i).filling.1, q n ∈ ((G n).state i).slotTrace k ∧
      dep ((G n).state i).filling.1 k ≤ κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n))) →
      i ≤ helperInner e (ρ n) ∧ k < ((G n).state i).filling.1 ∧ q n ∈ ((G n).state i).slotTrace k ∧
      dep ((G n).state i).filling.1 k ≤ κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) := fun n => by
    by_cases h2 : ∃ i ≤ helperInner e (ρ n), ∃ k < ((G n).state i).filling.1, q n ∈ ((G n).state i).slotTrace k ∧
      dep ((G n).state i).filling.1 k ≤ κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n))
    · obtain ⟨i, hi, k, hk⟩ := h2; exact ⟨i, k, fun _ => ⟨hi, hk⟩⟩
    · exact ⟨0, 0, fun h3 => (h2 h3).elim⟩
  choose i k hik using h1
  have h2 := (hq.and (hU hB)).mono fun n hn => hik n (hn.2 _ hn.1)
  obtain ⟨z, hz, h5⟩ := F.slot_shallow (F.ultra (K.nums.mono fun n hn => hn.1)) K.valid K.limits K.rho K.eta
    (h2.mono fun n hn => hn.1) h0 (by linarith) (h2.mono fun n hn => hn.2)
  exact ⟨_, mem_image_of_mem _ hz, h5⟩

theorem tends_deep {κ : ℝ} {B : ∀ n, Set (ST1.FlagSphere (M n).1.val)}
    (hB : ∀ᶠ n in atTop, ∀ p ∈ B n, ∃ k < ((G n).state 0).filling.1, p ∈ ((G n).state 0).slotTrace k ∧
      κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) ≤ dep ((G n).state 0).filling.1 k) :
    Tends B h (view '' skel X (below X.path ((e.regime.v : ℝ)/s) κ)) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (M n).1.val) := fun n => ⟨(slotTrace_nonempty ((G n).state 0) 0).some⟩
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := K.flow hU
  have h1 : ∀ n, ∃ k, (∃ k < ((G n).state 0).filling.1, q n ∈ ((G n).state 0).slotTrace k ∧
      κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) ≤ dep ((G n).state 0).filling.1 k) →
      k < ((G n).state 0).filling.1 ∧ q n ∈ ((G n).state 0).slotTrace k ∧
      κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) ≤ dep ((G n).state 0).filling.1 k := fun n => by
    by_cases h2 : ∃ k < ((G n).state 0).filling.1, q n ∈ ((G n).state 0).slotTrace k ∧
      κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) ≤ dep ((G n).state 0).filling.1 k
    · obtain ⟨k, hk⟩ := h2; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose k hk using h1
  obtain ⟨z, hz, h5⟩ := F.slot_deep K.limits (k := k) (q := q) (κ := κ) (by filter_upwards [hq, hU hB] with n g1 g2 using hk n (g2 _ g1))
  exact ⟨_, mem_image_of_mem _ hz, h5⟩

end Good
end CriticalFK.P2013
