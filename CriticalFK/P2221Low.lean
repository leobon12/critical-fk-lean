import CriticalFK.P2177Cuts

/-! P2221, part 1: the least side length between two converging steps of a caller tends to the infimum of the limit side over the window (`low_limit`), and the side length at the end of the window tends to the left limit (`stop_sides`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2221
open S08 I01 P1153 P1374 P966
open P1311 (fs sd cd)

/-- Least length of the side k of a between the steps l and r. -/
def least (x : PalmSample) (a : S12.Address) (l r : ℕ) (k : Fin 2) : ℕ := sInf {n | ∃ i, l ≤ i ∧ i ≤ r ∧ n = sd (fs x a i) k}

theorem least_le {x : PalmSample} {a : S12.Address} {l r i : ℕ} (h1 : l ≤ i) (h2 : i ≤ r) (k : Fin 2) : least x a l r k ≤ sd (fs x a i) k := Nat.sInf_le ⟨i, h1, h2, rfl⟩

theorem least_mem {x : PalmSample} {a : S12.Address} {l r : ℕ} (h : l ≤ r) (k : Fin 2) : ∃ i, l ≤ i ∧ i ≤ r ∧ least x a l r k = sd (fs x a i) k :=
  Nat.sInf_mem (s := {n | ∃ i, l ≤ i ∧ i ≤ r ∧ n = sd (fs x a i) k}) ⟨_, l, le_rfl, h, rfl⟩

/-- Value of the finite path. -/
theorem value {P : ℝ} (hP : 1 < P) {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) (k : Fin 2) (u : ℝ≥0) :
    callerPath x.2.1 c P u k = (sd (fs x a ⌊F05.peelingTime P * u⌋₊) k : ℝ) / P := by
  rw [← P1311.mesh_floor hP, fs_some' hc]
  exact P1311.sides_cd hP _ k u
where
  fs_some' {c} (hc : finiteCaller x a = some c) {i : ℕ} : fs x a i = P661.callerSides x.2.1 c i := P1311.fs_some hc i

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {f h : ℕ → ℕ} {s t : ℝ≥0}

/-- The least side length is not above the limit side. -/
theorem least_upper (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hf : StartAt p ω a v f s) (hh : StopAt p ω a v h t) (k : Fin 2) {u : ℝ≥0} (h1 : s ≤ u) (h2 : u < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (least (p.finite j ω) a (f j) (h j) k : ℝ) / p.scale j ≤ path v u k + ε := by
  have h2' : (u : ℝ) < t := by exact_mod_cast h2
  set δ : ℝ := min ε (((t : ℝ) - u) / 4) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  filter_upwards [pinned g hv hf hh (h1.trans h2.le) hδ0 t, call_ev g hv, g.scale.eventually_gt_atTop 1,
    (hh.tendsto g hv).eventually_const_lt (show (t : ℝ) - (t - u) / 4 < t by linarith)] with j H ⟨c, hc⟩ hP hj
  obtain ⟨l, l1, l2, l3, -⟩ := H c hc
  have hT := P163.clock_pos hP
  have e := value hP hc k (l u)
  have d := (P1311.cd_dist _ _ k).trans (l2 u h2.le)
  rw [e] at d
  have d' := (abs_le.1 d).2
  have low : f j ≤ ⌊F05.peelingTime (p.scale j) * l u⌋₊ := by
    refine Nat.le_floor ?_
    have : (l s : ℝ) ≤ l u := by exact_mod_cast l.monotone h1
    rw [l3, mesh_mul hP, div_le_iff₀ hT] at this
    linarith
  have up : ⌊F05.peelingTime (p.scale j) * l u⌋₊ ≤ h j := by
    have b1 : (⌊F05.peelingTime (p.scale j) * l u⌋₊ : ℝ) ≤ F05.peelingTime (p.scale j) * l u := Nat.floor_le (by positivity)
    have b2 := (abs_le.1 (l1 u)).2
    have b3 : δ ≤ ((t : ℝ) - u) / 4 := min_le_right _ _
    have b4 : (l u : ℝ) ≤ (h j : ℝ) / F05.peelingTime (p.scale j) := by change _ < (h j : ℝ) / F05.peelingTime (p.scale j) at hj; linarith
    rw [le_div_iff₀ hT] at b4
    have : (⌊F05.peelingTime (p.scale j) * l u⌋₊ : ℝ) ≤ h j := by linarith
    exact_mod_cast this
  have : (least (p.finite j ω) a (f j) (h j) k : ℝ) / p.scale j ≤ (sd (fs (p.finite j ω) a ⌊F05.peelingTime (p.scale j) * l u⌋₊) k : ℝ) / p.scale j :=
    div_le_div_of_nonneg_right (by exact_mod_cast least_le low up k) (by linarith)
  have : δ ≤ ε := min_le_left _ _
  linarith

/-- The least side length is not below the infimum. -/
theorem least_lower (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hf : StartAt p ω a v f s) (hh : StopAt p ω a v h t) (hst : s < t) (hle : ∀ᶠ j in atTop, f j ≤ h j) (k : Fin 2) {M : ℝ}
    (hM : ∀ u, s ≤ u → u < t → M ≤ path v u k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, M - ε ≤ (least (p.finite j ω) a (f j) (h j) k : ℝ) / p.scale j := by
  have co : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u k) := by fun_prop
  obtain ⟨ρ, hρ, near⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : ℝ≥0, s ≤ u → (u < t ∨ ContinuousAt (fun r => path v r) t) → (u : ℝ) < t + ρ → M - ε / 2 ≤ path v u k := by
    by_cases hc : ContinuousAt (fun r => path v r) t
    · have hc' : ContinuousAt (fun r => path v r k) t := co.continuousAt.comp hc
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
      have ht : M ≤ path v t k := by
        refine ge_of_tendsto (hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r h4 h5 using hM r (le_of_lt h5) h4
      obtain ⟨ρ, hρ, H⟩ := Metric.continuousAt_iff.1 hc' (ε / 2) (half_pos hε)
      refine ⟨ρ, hρ, fun u h1 _ h3 => ?_⟩
      rcases lt_or_ge u t with h4 | h4
      · linarith [hM u h1 h4]
      · have h4' : (t : ℝ) ≤ u := by exact_mod_cast h4
        have := H (show dist u t < ρ by rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith)
        rw [Real.dist_eq] at this
        linarith [(abs_lt.1 this).1]
    · exact ⟨1, one_pos, fun u h1 h2 _ => by linarith [hM u h1 (h2.resolve_right hc)]⟩
  have hδ0 : 0 < min (ε / 2) (ρ / 3) := lt_min (half_pos hε) (by linarith)
  filter_upwards [pinned g hv hf hh hst.le hδ0 (t + ρ.toNNReal), call_ev g hv, g.scale.eventually_gt_atTop 1, hle,
    (hh.tendsto g hv).eventually_lt_const (show (t : ℝ) < t + ρ / 3 by linarith)] with j H ⟨c, hc⟩ hP hl hj
  obtain ⟨l, l1, l2, l3, l4⟩ := H c hc
  have hT := P163.clock_pos hP
  obtain ⟨i, i1, i2, e⟩ := least_mem (x := p.finite j ω) (a := a) hl k
  rw [e]
  have hm : 0 < P163.clockMesh (p.scale j) := Real.toNNReal_pos.2 (by positivity)
  set u := l.symm (i * P163.clockMesh (p.scale j)) with hu
  have lu : l u = i * P163.clockMesh (p.scale j) := l.apply_symm_apply _
  have lur : (l u : ℝ) = i / F05.peelingTime (p.scale j) := by rw [lu, mesh_mul hP]
  have b2 := (abs_le.1 (l1 u)).1
  have b3 : min (ε / 2) (ρ / 3) ≤ ρ / 3 := min_le_right _ _
  have b4 : min (ε / 2) (ρ / 3) ≤ ε / 2 := min_le_left _ _
  have b5 : (l u : ℝ) ≤ (h j : ℝ) / F05.peelingTime (p.scale j) := by rw [lur]; exact div_le_div_of_nonneg_right (by exact_mod_cast i2) hT.le
  have b6 : (h j : ℝ) / F05.peelingTime (p.scale j) < t + ρ / 3 := hj
  have q1 : s ≤ u := by
    rw [← l.le_iff_le, l3, lu]
    exact mul_le_mul_left (by exact_mod_cast i1) _
  have q3 : (u : ℝ) < t + ρ := by linarith
  have q2 : u < t ∨ ContinuousAt (fun r => path v r) t := by
    by_cases hn : ContinuousAt (fun r => path v r) t
    · exact .inr hn
    · refine .inl (l.lt_iff_lt.1 (lt_of_le_of_lt ?_ (l4 hn)))
      rw [lu]; exact mul_le_mul_left (by exact_mod_cast i2) _
  have q4 := near u q1 q2 q3
  have d := (P1311.cd_dist _ _ k).trans (l2 u (by rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hρ.le]; exact q3.le))
  rw [value hP hc k (l u)] at d
  have fl : ⌊F05.peelingTime (p.scale j) * (l u : ℝ)⌋₊ = i := by
    rw [lur, mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
  rw [fl] at d
  linarith [(abs_le.1 d).1]

/-- **The running minimum.** -/
theorem low_limit (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hf : StartAt p ω a v f s) (hh : StopAt p ω a v h t) (hst : s < t) (hle : ∀ᶠ j in atTop, f j ≤ h j) (k : Fin 2) :
    ∃ M, 0 ≤ M ∧ IsGLB ((fun u => path v u k) '' Ico s t) M ∧ Tendsto (fun j => (least (p.finite j ω) a (f j) (h j) k : ℝ) / p.scale j) atTop (𝓝 M) := by
  have pos : ∀ u, s ≤ u → u < t → 0 ≤ path v u k := fun u h1 h2 => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, h3, h4⟩ := ((least_upper g hv hf hh k h1 h2 hε).and (g.scale.eventually_gt_atTop 0)).exists
    exact le_trans (by positivity) h3
  have ne : ((fun u => path v u k) '' Ico s t).Nonempty := ⟨_, s, ⟨le_rfl, hst⟩, rfl⟩
  have low : (0 : ℝ) ∈ lowerBounds ((fun u => path v u k) '' Ico s t) := by rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩; exact pos u h1 h2
  have G := isGLB_csInf ne ⟨0, low⟩
  refine ⟨_, G.2 low, G, P1311.tendsto_of_close fun ε hε => ?_⟩
  obtain ⟨_, ⟨u, ⟨h1, h2⟩, rfl⟩, h3⟩ := (isGLB_lt_iff G).1 (lt_add_of_pos_right _ (half_pos hε))
  filter_upwards [least_upper g hv hf hh k h1 h2 (half_pos hε), least_lower g hv hf hh hst hle k (fun u h1 h2 => G.1 ⟨u, ⟨h1, h2⟩, rfl⟩) hε] with j c1 c2
  exact abs_le.2 ⟨by linarith, by dsimp only at h3; linarith⟩

/-- Side lengths at the end of a piece: the left limit. -/
theorem stop_sides {m : MosaicMarks} (g : P1819.Fit p ω m) (hv : (p.limit ω).tree a = .inr v) (hh : StopAt p ω a v h t) (k : Fin 2) :
    Tendsto (fun j => (sd (fs (p.finite j ω) a (h j)) k : ℝ) / p.scale j) atTop (𝓝 (Function.leftLim (cd (path v) k) t)) := by
  rcases hh with ⟨h0, h⟩ | ⟨-, ⟨e₀, he, hI⟩⟩
  · have hc := P966.continuous_of_flat g.base hv h0
    have h0' : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u k) := by fun_prop
    have e : Function.leftLim (cd (path v) k) t = path v t k := by
      by_cases hb : 𝓝[<] t = ⊥
      · exact leftLim_eq_of_eq_bot _ hb
      · have : (𝓝[<] t).NeBot := ⟨hb⟩
        exact leftLim_eq_of_tendsto ((h0'.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds)
    rw [e]
    obtain ⟨q1, q2⟩ := P873.node_limit hv (g.base.node a)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    refine ((h0'.tendsto _).comp (P661.tendsto_eval ((hc1.tendsto _).comp q1) hc)).congr' ?_
    filter_upwards [q2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    have h6 := P1311.side_eval hP (p.finite j ω) a k _ t rfl
    rw [← h j] at h6
    simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h6 ⊢
    exact h6.symm
  · refine P1311.tendsto_of_close fun ε hε => ?_
    filter_upwards [P1819.linked_ev g hv (lt_min hε he), hI _ (min_le_right ε e₀), (P873.node_limit hv (g.base.node a)).2] with j ⟨R, M, hR⟩ h1 ⟨c, hc⟩
    have h3 := (hR _ _ _ (h1 R M) hc k).2
    rw [← P1311.fs_some hc] at h3
    exact h3.trans (min_le_left _ _)

end CriticalFK.P2221
