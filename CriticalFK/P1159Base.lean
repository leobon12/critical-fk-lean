import CriticalFK.P1159End

/-! P1159: `SeqBase`. Every node of a good limit tree has a fixed step: a child with a positive limit is no survivor, so
a step cut it off; the size of this step tends to the perimeter of the child, and only one jump of the path has this size. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

section one
variable {p : PrimaryData Unit}

/-- **Every child has a fixed step.** -/
theorem requested (hP : Tendsto p.scale atTop atTop) (ht : TreeGood (p.limit ()).tree)
    (hn : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ()) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ()).tree a))) (hr : RingBalance p ()) (a : S12.Address) (i : ℕ) : Requested p () a i := by
  obtain ⟨v, hv, hfin, -, -⟩ := ht.node a
  obtain ⟨w, hw, -, hs, -⟩ := ht.node (P873.child a i)
  set s := tot (path w) 0
  set K : ℝ≥0 := ((life v).toReal + 2).toNNReal
  have hbig : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ K hη
  obtain ⟨κ, hκ, hκs, hκn⟩ := cutoff_exists hbig (half_pos hs)
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hbig hκ' hκn
  obtain ⟨μ, hμ, hμJ⟩ := margin J fun τ => abs (|G (path v) τ| - s)
  set ε := min (ε₀ / 2) (min (μ / 4) (s / 8))
  have e1 : ε ≤ ε₀ / 2 := min_le_left _ _
  have e2 : ε ≤ μ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ s / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := by positivity
  -- the perimeter of the child
  have hper : Tendsto (fun j => (P594.diskPerimeter (P873.child a i) (p.finite j ()) : ℝ) / p.scale j) atTop (𝓝 s) := by
    have h0 : (p.limit ()).perimeter (P873.child a i) = s := by rw [P594.perimeter_eq, hw]; rfl
    rw [← h0]
    exact P874.length_limit hP hw (hn _) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  have key : ∀ᶠ j in atTop, ∃ (R : ℕ → ℝ≥0 → Prop) (n : ℕ), ∃ e c, Matched (p.finite j ()) a (p.scale j) (G (path v)) K ε R ∧
      (requestTrace (p.finite j ()) a)[n]? = some e ∧ finiteCaller (p.finite j ()) a = some c ∧
      finiteCaller (p.finite j ()) (P873.child a i) = some (detachedCaller (p.finite j ()).2.1 c e) ∧
      abs ((stepSize e.step : ℝ) / p.scale j - s) ≤ 2 * ε := by
    filter_upwards [matched_ev hP hv (hn a) hfin hr hε, (node_parts hP hv (hn a) hfin).1,
      (P873.node_limit hw (hn _)).2, survivor_small hP ht hv (hn a) (half_pos hs), hr a ε hε,
      hP.eventually_gt_atTop 0, Metric.tendsto_nhds.1 hper ε hε] with j ⟨R, M⟩ ⟨c, hc⟩ ⟨d, hd⟩ h1 h2 h3 h4
    have h5 : (P594.diskPerimeter (P873.child a i) (p.finite j ()) : ℝ) = d.disk.filling.1 := by
      simp [P594.diskPerimeter, hd]
    rw [h5, Real.dist_eq, abs_lt] at h4
    have hns : terminalCaller (p.finite j ()).2.1 c ≠ some d := fun h => by
      have := h1 c d hc h
      rw [← div_lt_iff₀ h3] at this
      linarith
    obtain ⟨n, e, c', q1, q2, q3⟩ := P1380.from_trace hc hd hns
    cases hc.symm.trans q2
    refine ⟨R, n, e, c, M, q1, hc, q3, ?_⟩
    have htr : requestTrace (p.finite j ()) a = callerTrace (p.finite j ()).2.1 c := by simp [requestTrace, hc]
    have he := List.mem_of_getElem? q1
    have h6 := child_size (htr ▸ he) (by positivity : 0 ≤ ε * p.scale j) (h2 e he)
    have h7 : d.disk.filling.1 = e.child.filling.1 := by
      rw [Option.some.inj (hd.symm.trans q3), P505.detachedCaller_disk]
    rw [h7] at h4
    have h8 := div_le_div_of_nonneg_right h6.1 h3.le
    have h9 := div_le_div_of_nonneg_right h6.2 h3.le
    rw [sub_div, mul_div_cancel_right₀ _ h3.ne'] at h9
    rw [abs_le]; constructor <;> linarith
  -- a step of this size is the step at one jump
  have only : ∀ {j R n e}, Matched (p.finite j ()) a (p.scale j) (G (path v)) K ε R → 0 < p.scale j →
      (requestTrace (p.finite j ()) a)[n]? = some e → abs ((stepSize e.step : ℝ) / p.scale j - s) ≤ 2 * ε →
      ∃ τ ∈ J, R n τ ∧ |G (path v) τ| = s := by
    intro j R n e M h3 he hsz
    obtain ⟨τ, hτ⟩ := M.all n (List.getElem?_eq_some_iff.1 he).1
    have h1 := abs_le.1 (M.size hτ he)
    have h2 := abs_le.1 hsz
    have hJ : τ ∈ J := ((hS ε₀ le_rfl).mem τ).2 ⟨(M.dom hτ).2, by linarith⟩
    refine ⟨τ, hJ, hτ, ?_⟩
    by_contra hne
    have h4 := hμJ τ hJ (abs_pos.2 (sub_ne_zero.2 hne))
    rcases lt_abs.1 h4 with h | h <;> linarith
  obtain ⟨j₀, ⟨R₀, n₀, e₀, c₀, M₀, q₀, -, -, z₀⟩, hj₀⟩ := (key.and (hP.eventually_gt_atTop 0)).exists
  obtain ⟨τ, hτJ, -, hτs⟩ := only M₀ hj₀ q₀ z₀
  refine ⟨decide (0 < G (path v) τ), κ, rk (G (path v)) J τ, ε₀ / 2, hκ, half_pos hε₀, ?_⟩
  filter_upwards [key, hP.eventually_gt_atTop 0] with j ⟨R, n, e, c, M, q1, q2, q3, q4⟩ hP0
  refine ⟨fun e' he' => ?_, n, e, c, ?_, q1, q2, q3⟩
  · obtain ⟨n', hn'⟩ := List.getElem?_of_mem he'
    have h1 := size_gap M (κ := κ) (η := ε₀ / 2) (fun σ hσ => by linarith [(hS ε₀ le_rfl).gap σ hσ]) hn'
    have h2 : |(stepSize e'.step : ℝ) - κ * p.scale j| = |(stepSize e'.step : ℝ) / p.scale j - κ| * p.scale j := by
      rw [← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0]
      congr 1; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 hP0.le
  · obtain ⟨σ, hσJ, hσ, hσs⟩ := only M hP0 q1 q4
    obtain rfl : τ = σ := ht.ties a v hv τ σ (fun h => by rw [h, abs_zero] at hτs; exact hs.ne hτs) (hτs.trans hσs.symm)
    exact jump_rank M (hS ε (e1.trans (by linarith))) hP0 hσ hσJ

end one

theorem SeqBase_of : SeqBase := by
  intro P x t H ht hs
  have hP : Tendsto (seqData P x t H).scale atTop atTop := hs.scale
  have hn : ∀ a, Tendsto (fun j => finitePrimary ((seqData P x t H).finite j ()) ((seqData P x t H).scale j)
      (pairAreaUnit ((seqData P x t H).scale j)) a) atTop (𝓝 (((seqData P x t H).limit ()).tree a)) := hs.node
  have hr : RingBalance (seqData P x t H) () := fun a ε hε => hs.ring a ε hε
  have ht' : TreeGood ((seqData P x t H).limit ()).tree := ht
  have hpos : ∀ a, 0 < ((seqData P x t H).limit ()).perimeter a := fun a => by
    obtain ⟨v, hv, -, h, -⟩ := ht'.node a
    rw [P594.perimeter_eq, hv]; exact h
  refine ⟨⟨hP, hn, hr, fun a v hv => ?_, hpos [], ?_, fun a i _ => requested hP ht' hn hr a i, fun a v hv κ hκ τ => ?_⟩, fun A => ?_⟩
  · obtain ⟨v', hv', h, -⟩ := ht'.node a
    cases Sum.inr.inj (hv.symm.trans hv'); exact h
  · obtain ⟨v, hv, -⟩ := ht'.node []
    exact blue_limit hP hv (hn [])
  · rw [P594.perimeter_eq]; exact ht'.free a v hv κ hκ τ
  · obtain ⟨v, hv, -⟩ := ht'.node A
    have h1 := P874.length_limit hP hv (hn A) (F := fun j => (P594.diskPerimeter A ((seqData P x t H).finite j ()) : ℝ) /
      (seqData P x t H).scale j) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
    filter_upwards [(P873.node_limit hv (hn A)).2, h1.eventually_const_lt (hpos A)] with j ⟨c, hc⟩ h2
    refine ⟨c, hc, Nat.pos_of_ne_zero fun h0 => ?_⟩
    simp [P594.diskPerimeter, hc, h0] at h2

end CriticalFK.P1159
#print axioms CriticalFK.P1159.SeqBase_of
