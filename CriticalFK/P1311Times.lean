import CriticalFK.P1311Node
import CriticalFK.P562Scales

/-! P1311: the side lengths at the times of a mosaic converge, and the jump designated by a request
converges. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-- Side lengths of a primary caller after `i` steps. -/
def fs (x : PalmSample) (a : S12.Address) (i : ℕ) : SideLengths :=
  ((finiteCaller x a).map fun c => P661.callerSides x.2.1 c i).getD ⟨0,0⟩

theorem fs_some {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) (i : ℕ) :
    fs x a i = P661.callerSides x.2.1 c i := by simp [fs, h]

/-- The frame of a state of the mosaic language. -/
theorem state_sides {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) {i : ℕ} {z}
    (h : mosaicState x n i = some z) : z.frame.lengths = fs x a i := by
  unfold mosaicState at h
  obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.mp h
  clear h
  rw [fs_some (hf ▸ hc)]
  unfold P661.callerSides
  split_ifs at h' with h0
  · subst h0
    obtain rfl := Option.some.inj h'
    simp [S48.callerSplit]
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at he
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
    rw [min_eq_left (by omega), List.getElem?_cons_succ, List.getElem?_map, he]
    rfl

theorem trace_same {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) :
    mosaicTrace x n = requestTrace x a := by simp only [mosaicTrace, requestTrace, hf]

theorem jumps_same {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a)
    (P : ℝ) (κ : ℚ) (f : Bool) : mosaicJumpIndices x n P κ f = jumpIndices x a P κ f := by
  unfold mosaicJumpIndices jumpIndices
  rw [trace_same hf]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- One side length of the finite path at a neutral time. -/
def markValue (p : PrimaryData Ω) (a : S12.Address) (s : Fin 2) (lo hi : ℚ) (k : ℕ) (j : ℕ) (z : Ω × MosaicMarks) : ℝ :=
  (sd (fs (p.finite j z.1) a ⌊F05.peelingTime (p.scale j) * mosaicTime z.2 (.mark lo hi k)⌋₊) s : ℝ) / p.scale j

/-- At the neutral times the side lengths of every node converge. -/
def MarkLimits (p : PrimaryData Ω) (z : Ω × MosaicMarks) : Prop :=
  ∀ a, (∃ v, (p.limit z.1).tree a = .inr v) → ∀ s lo hi k, 0 ≤ lo → lo < hi →
    ∃ w, Tendsto (fun j => markValue p a s lo hi k j z) atTop (𝓝 w)

/-- The cutoffs of all jump requests are positive. -/
def Positive (q : MosaicRequests) : Prop :=
  ∀ r ∈ q, ∀ b ε, (r = .bridge b ε ∨ r = .face b ε ∨ ∃ t u, r = .chunk b ε t u) → 0 < ε

/-- What a request asks for: kind and cutoff of its jump. -/
def asks : MosaicRequest → Option (S12.Address × ℚ × Bool)
  | .bridge b ε => some (b, ε, false)
  | .face b ε | .chunk b ε _ _ => some (b, ε, true)
  | _ => none

theorem Positive.asks {q : MosaicRequests} (h : Positive q) {r} (hr : r ∈ q) {b ε f}
    (ha : asks r = some (b, ε, f)) : 0 < ε := by
  cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
    obtain ⟨rfl, rfl, rfl⟩ := ha
  · exact h _ hr _ _ (.inl rfl)
  · exact h _ hr _ _ (.inr (.inl rfl))
  · exact h _ hr _ _ (.inr (.inr ⟨_, _, rfl⟩))

theorem designated_asks {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : S12.Address} {i : ℕ}
    (h : (designatedStep x P q m n i).isSome) : ∃ r ∈ q, ∃ ε f, asks r = some (n, ε, f) ∧
      ∀ (x : PalmSample) (P : ℝ), designatedStep x P q m n i = (mosaicJumpIndices x n P ε f)[m.2[i]?.getD 0]? := by
  unfold designatedStep at h ⊢
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    have hm := List.mem_of_getElem? hr
    cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at h
    all_goals
      split_ifs at h with hb
      · subst hb
        exact ⟨_, hm, _, _, rfl, fun x P => by simp⟩
      · simp at h

/-- The jump designated by a request, with the side lengths on both sides of it. -/
theorem designated_limit (g : Good p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) {i : ℕ}
    (h : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) :
    ∃ τ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ i₀, designatedStep (p.finite j ω) (p.scale j) q m n i = some i₀ ∧
      ∀ s, |(sd (fs (p.finite j ω) a (i₀ + 1)) s : ℝ) / p.scale j - cd (path v) s τ| ≤ ε ∧
        |(sd (fs (p.finite j ω) a i₀) s : ℝ) / p.scale j - Function.leftLim (cd (path v) s) τ| ≤ ε := by
  obtain ⟨j₀, h0⟩ := h.exists
  obtain ⟨r, hr, κ, f, ha, hD⟩ := designated_asks h0
  have hκ := hq.asks hr ha
  obtain ⟨τ, k, hτ⟩ := jump_limit g hv hκ (f := f) (r := m.2[i]?.getD 0) ((h.and hf).frequently.mono fun j ⟨h1, h2⟩ => by
    rw [hD, jumps_same h2] at h1; exact h1)
  refine ⟨τ, fun ε hε => ?_⟩
  filter_upwards [hτ ε hε, hf] with j ⟨i₀, e, c, q1, _, q3, _, _, _, q7⟩ hj
  refine ⟨i₀, by rw [hD, jumps_same hj, q1], fun s => ?_⟩
  rw [fs_some q3, fs_some q3]
  exact q7 s

theorem tendsto_of_close {f : ℕ → ℝ} {y : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |f j - y| ≤ ε) :
    Tendsto f atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq]; linarith

/-- **Side lengths at the times of a mosaic.** -/
theorem time_limit (g : Good p ω) (hm : MarkLimits p (ω, m)) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q)
    {t : MosaicTime} (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) (s : Fin 2) :
    ∃ w, Tendsto (fun j => (sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) q m n t)) s : ℝ) /
      p.scale j) atTop (𝓝 w) := by
  cases t with
  | mark lo hi k =>
    obtain ⟨j, h1, -⟩ := ht.exists
    obtain ⟨w, hw⟩ := hm a ⟨v, hv⟩ s lo hi k (by exact_mod_cast h1.1) h1.2.1
    exact ⟨w, hw⟩
  | start =>
    obtain ⟨h1, h2⟩ := P873.node_limit hv (g.node a)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have hat : ContinuousAt (fun t => path v t) 0 := by
      have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
      have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
      rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
    have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
    refine ⟨path v 0 s, ((h0.tendsto _).comp hpath).congr' ?_⟩
    filter_upwards [h2, g.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id]
    change cd (callerPath (p.finite j ω).2.1 c (p.scale j)) s 0 = _
    rw [P661.callerPath_eq, sides_cd hP, fs_some hc]
    simp [requestStep]
  | stop => exact absurd rfl (ht.exists.choose_spec.2.1)
  | beforeJump i =>
    obtain ⟨τ, hτ⟩ := designated_limit g hv hf hq (ht.mono fun j h => h.2.2 i (.inl rfl))
    refine ⟨Function.leftLim (cd (path v) s) τ, tendsto_of_close fun ε hε => (hτ ε hε).mono ?_⟩
    rintro j ⟨i₀, h1, h2⟩
    simp only [requestStep, h1, Option.getD_some]
    exact (h2 s).2
  | afterJump i =>
    obtain ⟨τ, hτ⟩ := designated_limit g hv hf hq (ht.mono fun j h => h.2.2 i (.inr rfl))
    refine ⟨cd (path v) s τ, tendsto_of_close fun ε hε => (hτ ε hε).mono ?_⟩
    rintro j ⟨i₀, h1, h2⟩
    simp only [requestStep, h1, Option.map_some, Option.getD_some]
    exact (h2 s).1

/-- The event which a jump request reads. -/
theorem event_limit (g : Good p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {κ : ℚ} (hκ : 0 < κ) {f : Bool} {r : ℕ}
    (h : ∀ᶠ j in atTop, (mosaicJump (p.finite j ω) n (p.scale j) κ f r).isSome) :
    ∃ y : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ i e, mosaicJump (p.finite j ω) n (p.scale j) κ f r = some (i, e) ∧
      e ∈ requestTrace (p.finite j ω) a ∧ isFace e.step = f ∧
      |(stepSize e.step : ℝ) / p.scale j - y| ≤ ε := by
  have hcall := (node_parts g.scale hv (g.node a) (g.life a v hv)).1
  have hJ : ∀ᶠ j in atTop, mosaicJump (p.finite j ω) n (p.scale j) κ f r =
      requestJump (p.finite j ω) a (p.scale j) κ f r := by
    filter_upwards [hcall, hf] with j ⟨c, hc⟩ hj
    exact P874.jump_name hc (hj.trans hc) _ _ _ _
  obtain ⟨τ, k, hτ⟩ := jump_limit g hv hκ (f := f) (r := r) ((h.and hJ).frequently.mono fun j ⟨h1, h2⟩ => by
    rw [h2] at h1
    obtain ⟨⟨i, e⟩, he⟩ := Option.isSome_iff_exists.mp h1
    rw [(P873.requestJump_some he).1]; rfl)
  refine ⟨|G (path v) τ|, fun ε hε => ?_⟩
  filter_upwards [hτ ε hε, hJ] with j ⟨i₀, e, c, q1, q2, _, _, q5, q6, _⟩ hj
  refine ⟨i₀, e, ?_, List.mem_of_getElem? q2, q6, q5⟩
  rw [hj]
  simp [requestJump, q1, q2]

end CriticalFK.P1311
