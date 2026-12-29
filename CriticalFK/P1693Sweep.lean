import CriticalFK.P1693Lists

/-! P1693: along a run, the disk cut off at a jump of a caller belongs to a sweep of this caller exactly if the limiting path of
the sweep has a jump of its perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159 P594

/-- Perimeter of a caller, 0 if there is none. -/
def osz {x : PalmSample} (o : Option (FanCaller (ST1.representative x.2.1.1.1))) : ℕ := (o.map fun d => d.disk.filling.1).getD 0

theorem osz_kid (x : PalmSample) (d) (e : PeelEvent (ST1.representative x.2.1.1.1)) :
    osz (x := x) (some (detachedCaller x.2.1 d e)) = e.child.filling.1 := by
  change (detachedCaller x.2.1 d e).disk.filling.1 = _
  rw [P505.detachedCaller_disk]

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

theorem per_ev (hT : TreeGood t) (hS : Seq P x t) (H : ∀ j, Placement (x j)) (l : S12.Address) :
    Tendsto (fun j => (osz (finiteCaller (x j) l) : ℝ) / P j) atTop (𝓝 (perimOf (t l))) := by
  obtain ⟨v, hv, -⟩ := hT.node l
  have h := P874.length_limit (p := seqData P x t H) (ω := ()) hS.scale hv (hS.node l)
    (F := fun j => (osz (finiteCaller (x j) l) : ℝ) / P j) (.of_forall fun j d hd => by
      change finiteCaller (x j) l = some d at hd
      simp only [osz, hd]; rfl)
  rwa [perimeter_eq] at h

theorem per_pos (hT : TreeGood t) (l : S12.Address) : 0 < perimOf (t l) := by
  obtain ⟨v, hv, -, h, -⟩ := hT.node l
  rw [hv]; exact h

/-- The perimeter of a detached disk is close to the size of its step. -/
theorem child_near (hS : Seq P x t) (a : S12.Address) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (y : ℕ) e, (requestTrace (x j) a)[y]? = some e →
      abs ((e.child.filling.1 : ℝ) / P j - (stepSize e.step : ℝ) / P j) ≤ ε := by
  filter_upwards [hS.ring a ε hε, hS.scale.eventually_gt_atTop 0] with j h1 h2 y e hy
  cases hc : finiteCaller (x j) a with
  | none => simp [requestTrace, hc] at hy
  | some d =>
    have ht : requestTrace (x j) a = callerTrace (x j).2.1 d := by simp [requestTrace, hc]
    have he := List.mem_of_getElem? hy
    obtain ⟨h3, h4⟩ := child_size (ht ▸ he) (by positivity : 0 ≤ ε * P j) (h1 e he)
    rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_le]
    constructor <;> linarith

/-- **The child at a jump**, with its perimeter. -/
theorem kid_at (hT : TreeGood t) (hS : Seq P x t) (g : P1374.Base (seqData P x t H) ()) {a : S12.Address} {v} (ha : t a = .inr v)
    {τ : ℝ≥0} (hτ : τ ≤ P1374.top v) (h0 : G (path v) τ ≠ 0) :
    ∃ (I : ℕ → ℕ) (k : ℕ), P1374.At (seqData P x t H) () a v I τ ∧
      (∀ᶠ j in atTop, ∃ e d, (requestTrace (x j) a)[I j]? = some e ∧ finiteCaller (x j) a = some d ∧
        finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d e)) ∧
      perimOf (t (P873.child a k)) = |G (path v) τ| := by
  obtain ⟨I, k, h1, h2⟩ := P1374.jump_kid g ha hτ h0
  refine ⟨I, k, h1, h2, tendsto_nhds_unique (per_ev hT hS H _) ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h2, h1.size g ha (show 0 < ε / 3 by positivity), child_near hS a (show 0 < ε / 3 by positivity)]
    with j ⟨e, d, q1, q2, q3⟩ h4 h5
  have h6 := h4 e q1
  have h7 := h5 _ e q1
  change finiteCaller (x j) _ = _ at q3
  change abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ ε / 3 at h6
  have h8 : osz (finiteCaller (x j) (P873.child a k)) = e.child.filling.1 := by
    exact (congrArg osz q3).trans (osz_kid _ d e)
  rw [Real.dist_eq, h8, abs_lt]
  rw [abs_le] at h6 h7
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

/-- First and last step of a sweep. -/
abbrev lo (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (n : S12.Address) (y : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n y

section sweep
variable {i : ℕ} {n a : S12.Address} {y z : MosaicTime} {v : S12.PrimaryNode} {w : S12.SidePath}

/-- **The window of a sweep and the jumps of its limiting path.** -/
theorem window_iff (hT : TreeGood t) (g : P1374.Base (seqData P x t H) ()) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z))
    (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a)
    (hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 w))
    {I : ℕ → ℕ} {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) (hI : P1374.At (seqData P x t H) () a v I τ)
    (hst : ∀ᶠ j in atTop, ∃ e, (requestTrace (x j) a)[I j]? = some e) :
    ((∃ θ, |G w θ| = |G (path v) τ|) ∧ ∀ᶠ j in atTop, lo c P x m n y j ≤ I j ∧ I j < lo c P x m n z j) ∨
      ((¬ ∃ θ, |G w θ| = |G (path v) τ|) ∧ ∀ᶠ j in atTop, ¬ (lo c P x m n y j ≤ I j ∧ I j < lo c P x m n z j)) := by
  have hg : 0 < |G (path v) τ| := abs_pos.2 h0
  have hP : Tendsto P atTop atTop := g.scale
  have hTT := P1153.T_atTop (p := seqData P x t H) g.scale
  refine jump_iff hW hg (τ + 2) (fun ε he => ?_) ?_
  · filter_upwards [hf, hst, P1374.At.size g (a := a) (v := v) ha hI (half_pos he), change_size g a (half_pos he),
      P1374.At.near g (a := a) (v := v) ha hI one_pos, hP.eventually_gt_atTop 1, hTT.eventually_ge_atTop 1]
      with j h2 ⟨e, h3⟩ h4 h5 h6 h7 h8 ⟨q1, q2⟩
    set f := lo c P x m n y j
    refine ⟨((I j - f + 1 : ℕ) : ℝ≥0) * P163.clockMesh (P j), ?_, ?_⟩
    · rw [← NNReal.coe_le_coe]
      have hm : (P163.clockMesh (P j) : ℝ) = 1 / F05.peelingTime (P j) :=
        Real.coe_toNNReal _ (by have := P163.clock_pos h7; positivity)
      change (1:ℝ) ≤ F05.peelingTime (P j) at h8
      change |(I j : ℝ) / F05.peelingTime (P j) - τ| ≤ 1 at h6
      have h10 : ((((I j - f : ℕ) : ℝ≥0) : ℝ)) = (I j : ℝ) - f := by rw [NNReal.coe_natCast, Nat.cast_sub q1]
      rw [NNReal.coe_mul, hm, mul_one_div, Nat.cast_add, NNReal.coe_add, h10, Nat.cast_one, NNReal.coe_one, NNReal.coe_add, NNReal.coe_ofNat]
      have h9 : ((I j : ℝ) - f + 1) / F05.peelingTime (P j) ≤ (I j : ℝ) / F05.peelingTime (P j) + 1 := by
        rw [div_add_one (by positivity)]
        exact div_le_div_of_nonneg_right (by have : (0:ℝ) ≤ f := Nat.cast_nonneg _; linarith) (by positivity)
      linarith [(abs_le.1 h6).2]
    · rw [sweep_word j hr h2, move_jump h7 _ (z := forgetStep e.step)]
      · have r1 := h4 e h3
        have r2 := h5 _ e h3
        change abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ ε / 2 at r1
        rw [abs_le] at r1 r2 ⊢
        constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
      · rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by change I j - f < lo c P x m n z j - f; omega), List.getElem?_drop,
          Nat.add_sub_cancel' q1, h3]; rfl
  · obtain ⟨ε, he, ho⟩ := only_step hT g ha h0 hI
    refine ⟨min (ε / 2) (|G (path v) τ| / 2), by positivity, ?_⟩
    filter_upwards [hf, ho, change_size g a (half_pos he), hP.eventually_gt_atTop 1] with j h2 h3 h4 h5 θ hθ
    rw [sweep_word j hr h2] at hθ
    have r1 := hθ.trans (min_le_left _ _)
    have r2 := hθ.trans (min_le_right _ _)
    obtain ⟨b, z', h6, h7⟩ := jump_move h5 _ (θ := θ) (by
      intro h6; rw [h6, abs_zero, zero_sub, abs_neg, abs_of_pos hg] at r2; linarith)
    rw [List.getElem?_map, List.getElem?_take] at h6
    split_ifs at h6 with h8
    · rw [List.getElem?_drop] at h6
      obtain ⟨e, h9, rfl⟩ := Option.map_eq_some_iff.1 h6
      have r3 := h4 _ e h9
      rw [h7] at r1
      have r4 := h3 _ e h9 (by
        rw [abs_le] at r1 r3 ⊢
        constructor <;> linarith [r1.1, r1.2, r3.1, r3.2])
      change lo c P x m n y j + b = I j at r4
      change b < lo c P x m n z j - lo c P x m n y j at h8
      exact ⟨by omega, by omega⟩
    · simp at h6

/-- Every jump of the limiting path of a sweep has the size of a jump of its caller. -/
theorem jump_from (g : P1374.Base (seqData P x t H) ()) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z))
    (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a)
    (hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 w))
    {θ : ℝ≥0} (h0 : G w θ ≠ 0) : ∃ τ ≤ P1374.top v, |G (path v) τ| = |G w θ| := by
  have hg : 0 < |G w θ| := abs_pos.2 h0
  have hfin := finite_big (path v) (P1374.top v) (half_pos hg)
  obtain ⟨δ, hd, hδ⟩ := finset_gap hfin.toFinset fun σ => |G (path v) σ| - |G w θ|
  set ε : ℝ := min (δ / 16) (|G w θ| / 16) with hε
  have he : 0 < ε := by positivity
  have e1 : ε ≤ δ / 16 := min_le_left _ _
  have e2 : ε ≤ |G w θ| / 16 := min_le_right _ _
  have near := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hW
  have hP : Tendsto P atTop atTop := g.scale
  obtain ⟨j, h1, h2, ⟨R, M⟩, ⟨l, _, h4⟩, h5⟩ := (hf.and ((change_size g a he).and ((P1374.base_ev g (a := a) (v := v) ha he).and
    ((near ε he θ).and (hP.eventually_gt_atTop 1))))).exists
  have h6 := (abs_abs_sub_abs_le _ _).trans (jump_near he.le h4 le_rfl)
  rw [sweep_word j hr h1] at h6
  obtain ⟨b, z', h7, h8⟩ := jump_move h5 _ (θ := l θ) (by
    intro h7; rw [h7, abs_zero, zero_sub, abs_neg, abs_of_pos hg] at h6; linarith)
  rw [List.getElem?_map, List.getElem?_take] at h7
  split_ifs at h7
  · rw [List.getElem?_drop] at h7
    obtain ⟨e, h9, rfl⟩ := Option.map_eq_some_iff.1 h7
    have r3 := h2 _ e h9
    rw [h8] at h6
    obtain ⟨σ, hσ⟩ := M.all _ (List.getElem?_eq_some_iff.1 h9).1
    have r4 := M.size hσ h9
    change abs ((stepSize e.step : ℝ) / P j - |G (path v) σ|) ≤ ε at r4
    rw [abs_le] at h6 r3 r4
    refine ⟨σ, (M.dom hσ).2, ?_⟩
    by_contra hne
    have h10 := hδ σ (hfin.mem_toFinset.2 ⟨(M.dom hσ).2, by linarith [h6.1, r3.1, r3.2, r4.1, r4.2]⟩) (sub_ne_zero.2 hne)
    have h11 : abs (|G (path v) σ| - |G w θ|) ≤ 6 * ε := by
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, r3.1, r3.2, r4.1, r4.2]
    linarith
  · simp at h7

end sweep
end CriticalFK.P1693
#print axioms CriticalFK.P1693.window_iff
#print axioms CriticalFK.P1693.jump_from
