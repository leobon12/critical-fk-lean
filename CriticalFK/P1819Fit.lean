import CriticalFK.P966Fine
import CriticalFK.P1159Base
import CriticalFK.P1159Quiet
import CriticalFK.P1311Birth

/-! P1819: `P1311Node`, `P1311Times` for samples whose seeds need not converge: `Fit` is `P1311.Good` without the clauses on
sources and targets, with quiet marks. (The seed of a caller which is not fresh is not seen in the tree, so two sequences
with one limit tree, put alternately into one sequence, are `Fit` but not `Good`.) -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1311

/-- No entry of the target list of a primary caller is its source. -/
def Apart (t : S12.PrimaryInput) : Prop := ∀ a v, t a = .inr v → ∀ k, v.2.2.2.2.2.2.2.1 k ≠ .inr v.2.2.2.1

/-- What is used at one sample with its marks. -/
structure Fit {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  base : P1374.Base p ω
  slice : SliceBalance p ω
  quiet : P1159.Quiet (p.limit ω).tree m.1
  full : ∀ a, ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ 0 < c.disk.filling.1
  seeds : SeedRange p ω
  apart : Apart (p.limit ω).tree

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- `P1153.matched_ev` with both side lengths. -/
theorem linked_ev (g : Fit p ω m) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v)) ((life v).toReal + 2).toNNReal ε R ∧
      ∀ i τ c, R i τ → finiteCaller (p.finite j ω) a = some c → ∀ s,
        |(sd (P661.callerSides (p.finite j ω).2.1 c (i + 1)) s : ℝ) / p.scale j - cd (path v) s τ| ≤ ε ∧
        |(sd (P661.callerSides (p.finite j ω).2.1 c i) s : ℝ) / p.scale j -
          Function.leftLim (cd (path v) s) τ| ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := node_parts g.base.scale hv (g.base.node a) (g.base.life a v hv)
  set δ : ℝ := min (ε / 10) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 10 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.base.scale).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.base.scale)).eventually_lt_const hδ).mono
      fun _ h => h.le
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ ((life v).toReal + 2).toNNReal, h4, h5, g.base.ring a δ hδ, g.base.scale.eventually_gt_atTop 1]
    with j ⟨c, hc⟩ h2 h3 h4 h5 h6 h7
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine ⟨_, matched_link hc h7 hδ (by linarith) l1 h5 l2 ?_ h6, fun i τ c' hR hc' s => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  · cases hc.symm.trans hc'
    obtain ⟨q1, q2⟩ := link_sides h7 l2 hR s
    exact ⟨q1.trans (by linarith), q2.trans (by linarith)⟩

/-- **The jump of a fixed rank**: size, kind, side lengths on both sides of it, number of its child. -/
theorem jump_limit (g : Fit p ω m) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ (τ : ℝ≥0) (n : ℕ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ i e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
      abs ((stepSize e.step : ℝ) / p.scale j - |G (path v) τ|) ≤ ε ∧ isFace e.step = f ∧
      ∀ s, |(sd (P661.callerSides (p.finite j ω).2.1 c (i + 1)) s : ℝ) / p.scale j - cd (path v) s τ| ≤ ε ∧
        |(sd (P661.callerSides (p.finite j ω).2.1 c i) s : ℝ) / p.scale j -
          Function.leftLim (cd (path v) s) τ| ≤ ε := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  set K : ℝ≥0 := ((life v).toReal + 2).toNNReal
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ K hη
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' fun τ _ => (g.base.free a v hv κ hκ τ).1
  have C : Ctx p ω a (G (path v)) K κ J ε₀ :=
    ⟨g.base.scale, fun ε hε => matched_ev g.base.scale hv (g.base.node a) (g.base.life a v hv) g.base.ring hε, hε₀, hS⟩
  obtain ⟨τ, hτ, hd, hr⟩ : ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
    obtain ⟨j, hj, ⟨R, M⟩, hP⟩ :=
      (h.and_eventually ((C.ev ε₀ hε₀).and (g.base.scale.eventually_gt_atTop 0))).exists
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (hS _ le_rfl) hP hi
    exact ⟨τ, h1, h2, h3⟩
  obtain ⟨n, hn⟩ := kid_exists C hfin hκ' g.base.ring (node_parts g.base.scale hv (g.base.node a) (g.base.life a v hv)).1
    (g.base.req a) hτ
  refine ⟨τ, n, fun ε hε => ?_⟩
  filter_upwards [hn, linked_ev g hv (lt_min hε hε₀), g.base.scale.eventually_gt_atTop 0]
    with j ⟨i, e, c, q1, q2, q3, q4⟩ ⟨R, M, hR⟩ hP
  have S := hS _ (min_le_right ε ε₀)
  rw [hd, hr] at q1
  obtain ⟨τ', h1, h2, h3, h4⟩ := of_rank M S hP q1
  obtain rfl := rk_inj h1 hτ (h3.trans hd.symm) (h4.trans hr.symm)
  have hm : min ε ε₀ ≤ ε := min_le_left _ _
  refine ⟨i, e, c, q1, q2, q3, q4, (M.size h2 q2).trans hm, ?_, fun s => ?_⟩
  · rw [M.kind h2 q2 (S.small.trans ((S.mem _).mp h1).2), hd]
  · obtain ⟨q5, q6⟩ := hR i _ c h2 q3 s
    exact ⟨q5.trans hm, q6.trans hm⟩

/-- The jump designated by a request, with the side lengths on both sides of it. -/
theorem designated_limit (g : Fit p ω m) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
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

/-- Side lengths at neutral times converge. -/
theorem mark_limits (g : Fit p ω m) : MarkLimits p (ω, m) := by
  rintro a ⟨v, hv⟩ s lo hi k h1 h2
  have h1' : (0:ℝ) ≤ lo := by exact_mod_cast h1
  set t : ℝ≥0 := (mosaicTime m (.mark lo hi k)).toNNReal with ht
  have hct : ContinuousAt (fun t => path v t) t := P966.continuous_of_flat g.base hv (g.quiet a v hv lo hi k h1' h2)
  obtain ⟨q1, q2⟩ := P873.node_limit hv (g.base.node a)
  have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
  refine ⟨path v t s, ((h0.tendsto _).comp (P661.tendsto_eval ((hc1.tendsto _).comp q1) hct)).congr' ?_⟩
  filter_upwards [q2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
  have h5 : ⌊F05.peelingTime (p.scale j) * (t : ℝ)⌋₊ = ⌊F05.peelingTime (p.scale j) * mosaicTime m (.mark lo hi k)⌋₊ := by
    rcases le_total 0 (mosaicTime m (.mark lo hi k)) with h | h
    · rw [ht, Real.coe_toNNReal _ h]
    · rw [ht, Real.toNNReal_of_nonpos h, NNReal.coe_zero, mul_zero, Nat.floor_zero,
        Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (P163.clock_pos hP).le h)]
  have h6 := side_eval hP (p.finite j ω) a s _ t rfl
  rw [h5] at h6
  simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h6 ⊢
  exact h6.symm

/-- **Side lengths at the times of a mosaic.** -/
theorem time_limit (g : Fit p ω m) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q)
    {t : MosaicTime} (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) (s : Fin 2) :
    ∃ w, Tendsto (fun j => (sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) q m n t)) s : ℝ) /
      p.scale j) atTop (𝓝 w) := by
  cases t with
  | mark lo hi k =>
    obtain ⟨j, h1, -⟩ := ht.exists
    obtain ⟨w, hw⟩ := mark_limits g a ⟨v, hv⟩ s lo hi k (by exact_mod_cast h1.1) h1.2.1
    exact ⟨w, hw⟩
  | start =>
    obtain ⟨h1, h2⟩ := P873.node_limit hv (g.base.node a)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have hat : ContinuousAt (fun t => path v t) 0 := by
      have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
      have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
      rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
    have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
    refine ⟨path v 0 s, ((h0.tendsto _).comp hpath).congr' ?_⟩
    filter_upwards [h2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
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
theorem event_limit (g : Fit p ω m) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {κ : ℚ} (hκ : 0 < κ) {f : Bool} {r : ℕ}
    (h : ∀ᶠ j in atTop, (mosaicJump (p.finite j ω) n (p.scale j) κ f r).isSome) :
    ∃ y : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ i e, mosaicJump (p.finite j ω) n (p.scale j) κ f r = some (i, e) ∧
      e ∈ requestTrace (p.finite j ω) a ∧ isFace e.step = f ∧
      |(stepSize e.step : ℝ) / p.scale j - y| ≤ ε := by
  have hcall := (node_parts g.base.scale hv (g.base.node a) (g.base.life a v hv)).1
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

end CriticalFK.P1819
