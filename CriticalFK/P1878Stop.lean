import CriticalFK.P1878Tree

/-! P1878: the certificate `P1825.Along` for a primary caller which is stopped at a time strictly before the end of its route. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1878
open S03 S08 S48 I01 P656 P1153 P1291 P1825
open P1665 (under)
open P913 (rg)

section finite

/-- The survivor of a route has no dart in common with a disk which was cut off. -/
theorem last_apart {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {e l : PeelEvent (ST1.representative x.1.1)}
    (he : e ∈ callerTrace x c) (hl : (callerTrace x c).getLast? = some l) : Disjoint (rg e.child) (rg l.after.disk) := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at he
  | some t =>
    have h := (P913.trace_split (x := x) (6 * (k + 1) + 1) ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩).2.1
    have h0 : callerTrace x c = peelTrace x (6 * (k + 1) + 1) ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
      simp [callerTrace, ht, routeTrace]
    rw [← h0] at h
    have := (h e he).2
    unfold P656.finalState at this
    rw [← h0, hl] at this
    exact this

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- A child of a stopped caller which is cut off from the caller is cut off after the stop. -/
theorem stop_child (hn : mosaicCaller x n = some c) (hc : CallerValid (x := x.2.1) c) {l : ℕ} {z} (hz : mosaicState x n l = some z)
    (hl : l < (callerTrace x.2.1 c).length) {b} (hb : b ∈ callerChildren x.2.1 (stopped (x := x.2.1) c z)) {I : ℕ} {e}
    (he : (callerTrace x.2.1 c)[I]? = some e) (hbe : b = detachedCaller x.2.1 c e) (hp : 0 < b.disk.filling.1) :
    ∃ s, I = l + s ∧ (callerTrace x.2.1 (stopped (x := x.2.1) c z))[s]? = some e ∧
      detachedCaller x.2.1 (stopped (x := x.2.1) c z) e = b := by
  have hz' : P872.before (P872.start x.2.1 c) (callerTrace x.2.1 c) l = some z := by
    rw [P874.requestState_eq hn, P874.requestTrace_eq hn] at hz; exact hz
  obtain ⟨k1, -⟩ := P1665.stopped_children hn hc hz hl
  have htr : callerTrace x.2.1 (stopped (x := x.2.1) c z) = (callerTrace x.2.1 c).drop l := by
    cases ht : (stopped (x := x.2.1) c z).target x.2.1 with
    | none => rw [P1665.no_children ht] at hb; simp at hb
    | some t => exact (stopped_trace hc hz' ht).1
  have hd : b.disk = e.child := by rw [hbe, P505.detachedCaller_disk]
  rw [callerChildren, List.mem_mergeSort] at hb
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨e', he', h1⟩ := List.mem_map.1 hb
    obtain ⟨s, hs⟩ := List.getElem?_of_mem he'
    have hs' := hs
    rw [htr, List.getElem?_drop] at hs'
    have h2 := step_unique he hs' (hd ▸ hp) (by rw [← hbe, ← h1, k1 e' he'])
    subst h2
    cases he.symm.trans hs'
    exact ⟨s, rfl, hs, h1⟩
  · exfalso
    have hb := Option.mem_toList.1 hb
    have hlast : (callerTrace x.2.1 (stopped (x := x.2.1) c z)).getLast? = (callerTrace x.2.1 c).getLast? := by
      rw [htr, List.getLast?_drop, ite_eq_right (by omega)]
    obtain ⟨f, hf⟩ : ∃ f, (callerTrace x.2.1 c).getLast? = some f := by
      rw [← Option.isSome_iff_exists, List.getLast?_isSome]
      exact List.ne_nil_of_length_pos (by omega)
    have h3 : b.disk = f.after.disk := by
      have hb' : terminalCaller x.2.1 (stopped (x := x.2.1) c z) = some b := hb
      unfold terminalCaller at hb'
      obtain ⟨t, -, hb'⟩ := Option.bind_eq_some_iff.1 hb'
      rw [hlast, hf] at hb'
      dsimp only at hb'
      split_ifs at hb'
      cases hb'
      rfl
    have h4 := last_apart (List.mem_of_getElem? he) hf
    rw [← hd, ← h3] at h4
    exact P874.key_ne_of_disjoint hp h4 rfl
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A stop strictly before the end. -/
theorem stop_firm (T : P1697.Typ p ω) (H : Hold p ω) (hbit : ∀ j, (p.finite j ω).2.2.2 = false) {n A : S12.Address} {v}
    (hv : (p.limit ω).tree A = .inr v) (hf : P873.Follows p ω n A) {S : ℕ → ℕ} {σ : ℝ}
    (hS : Tendsto (fun j => (S j : ℝ) / P1153.T p j) atTop (𝓝 σ)) {θ : ℝ} (hθ : 0 < θ) (hθ' : σ + θ < (life v).toReal) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop, ∀ c z, mosaicCaller (p.finite j ω) n = some c → mosaicState (p.finite j ω) n (S j) = some z →
      P1825.Firm (p.finite j ω).2.1 (p.scale j) κ θ K (stopped (x := (p.finite j ω).2.1) c z) (stopped (x := (p.finite j ω).2.1) c z) := by
  set ε : ℝ≥0 := (θ / 2).toNNReal with hε
  have e : (ε : ℝ) = θ / 2 := Real.coe_toNNReal _ (by positivity)
  have hε0 : 0 < ε := by rw [← NNReal.coe_pos, e]; positivity
  obtain ⟨δ, hδ, h1⟩ := steps_ev T H hv hε0
  obtain ⟨N, h2⟩ := aims_ev T A
  refine ⟨δ, hδ, N + 1, ?_⟩
  filter_upwards [h1, h2, clock_ev T (show (0 : ℝ) < ε by exact_mod_cast hε0), T.base.scale.eventually_gt_atTop 1,
    room T hv hS (θ := ε) (by rw [e]; linarith), P1697.data_ev T A, hf]
    with j a1 a2 a3 a4 a5 ⟨c', b1, _, b3, _⟩ hf c z hc hz
  have hc' := hf ▸ hc
  cases b1.symm.trans hc'
  have hcv := (mosaic_good (hbit j) hc).1
  have hz' : P872.before (P872.start (p.finite j ω).2.1 c') (callerTrace (p.finite j ω).2.1 c') (S j) = some z := by
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
  have ha := (a2 c' hc').stop b3 hcv hz'
  obtain ⟨t, ht, -⟩ := (a2 c' hc').target hcv
  have ht' := P1666.stopped_keeps hcv hz' ht
  obtain ⟨-, zv, -⟩ := stopped_target hcv hz' ht'
  have hV : CallerValid (x := (p.finite j ω).2.1) (stopped (x := (p.finite j ω).2.1) c' z) := by
    have hi : Function.Injective z.pointedDisk.dart := by
      obtain ⟨E, r, hE, -⟩ := pointed_root zv
      rw [hE]
      exact zv.1.comp r.injective
    refine ⟨hi, fun u hu => ?_, ?_⟩
    · exact of_decide_eq_true (List.mem_filter.1 (show u ∈ c'.eligible.filter (· ∈ z.pointedDisk.boundary) from hu)).2
    · left
      rw [← boundary_length]
      exact List.length_pos_of_mem (of_decide_eq_true (List.mem_filter.1
        (show t ∈ c'.eligible.filter (· ∈ z.pointedDisk.boundary) from (target_spec ht').1)).2)
  have h5 := a5 c' hc'
  have h6 : (ε : ℝ) * F05.peelingTime (p.scale j) ≤ (callerTrace (p.finite j ω).2.1 (stopped (x := (p.finite j ω).2.1) c' z)).length := by
    rw [(stopped_trace hcv hz' ht').1, List.length_drop]
    have hle : S j ≤ (callerTrace (p.finite j ω).2.1 c').length := by
      have : (S j : ℝ) ≤ (callerTrace (p.finite j ω).2.1 c').length := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hle]; linarith
  have := firm_of hV rfl rfl ⟨rfl, rfl⟩ ha (by linarith) hδ ((a1 c' hc').stop a4 hε0 hcv hz') a3 h6
  rwa [e, show 2 * (θ / 2) = θ by ring] at this

/-- **The certificate of a stopped caller.** -/
theorem stop_ev (T : P1697.Typ p ω) (H : Hold p ω) (g : P1311.Good p ω) (hd : Dense p ω) (hbit : ∀ j, (p.finite j ω).2.2.2 = false)
    {n A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (hf : P873.Follows p ω n A) {S : ℕ → ℕ} {σ : ℝ≥0}
    (hS : Tendsto (fun j => (S j : ℝ) / P1153.T p j) atTop (𝓝 σ)) (hσ : (σ : ℝ) < (life v).toReal) (a : List ℕ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop, ∀ c z,
      mosaicCaller (p.finite j ω) n = some c → mosaicState (p.finite j ω) n (S j) = some z →
      Along (p.finite j ω).2.1 (p.scale j) κ θ K (stopped (x := (p.finite j ω).2.1) c z) (stopped (x := (p.finite j ω).2.1) c z) a := by
  cases a with
  | nil =>
    refine ⟨_, half_pos (sub_pos.2 hσ), fun θ h1 h2 => ?_⟩
    exact stop_firm T H hbit hv hf hS h1 (by linarith)
  | cons i r =>
    obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node A) (g.life A v hv)
    obtain ⟨η, hη, hM⟩ := many_of g hd hv (τ := (life v).toNNReal)
      (by rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]; exact hσ)
      (by rw [ENNReal.coe_toNNReal_eq_toReal]) hS
      (by rw [ENNReal.coe_toNNReal_eq_toReal]; exact hlen) (i + 1)
    obtain ⟨B, hB⟩ := P1665.kids_bounded g hv hη
    choose I τ t1 t2 t3 using fun i' => kid_ev T hv i'
    choose f f0 hF using fun i' => tree_ev T H r (P873.child A i')
    obtain ⟨θ₁, q1, q2⟩ := margin (Finset.range (B + 1)) fun i' => min (f i') (((life v).toReal - τ i') / 2)
    have q2 : ∀ i' ∈ Finset.range (B + 1), θ₁ < min (f i') (((life v).toReal - τ i') / 2) := fun i' hi' =>
      q2 i' hi' (lt_min (f0 i') (half_pos (sub_pos.2 (t1 i'))))
    refine ⟨min θ₁ (((life v).toReal - σ) / 2), lt_min q1 (half_pos (sub_pos.2 hσ)), fun θ h1 h2 => ?_⟩
    have h2a := h2.trans (min_le_left _ _)
    have h2b := h2.trans (min_le_right _ _)
    obtain ⟨κ₁, k1, K₁, h3⟩ := stop_firm T H hbit hv hf hS h1 (by linarith)
    have hF : ∀ i', ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, i' ∈ Finset.range (B + 1) → ∀ᶠ j in atTop, ∀ c d,
        finiteCaller (p.finite j ω) (P873.child A i') = some c → (c.fresh = false → Kin d c) →
        Rest (p.finite j ω).2.1 (p.scale j) κ θ K d c r := fun i' => by
      by_cases hi' : i' ∈ Finset.range (B + 1)
      · obtain ⟨κ, k, K, h⟩ := hF i' θ h1 (h2a.trans ((q2 i' hi').le.trans (min_le_left _ _)))
        exact ⟨κ, k, K, fun _ => h⟩
      · exact ⟨1, one_pos, 0, fun h => absurd h hi'⟩
    choose κf k2 Kf hF using hF
    obtain ⟨κ₂, k3, k4⟩ := margin (Finset.range (B + 1)) κf
    refine ⟨min κ₁ κ₂, lt_min k1 k3, max K₁ ((Finset.range (B + 1)).sup Kf), ?_⟩
    have hlt := room T hv hS (θ := 0) (by linarith)
    filter_upwards [h3, hM, hB, hf, hlt, T.base.scale.eventually_gt_atTop 0,
      (eventually_all_finset (Finset.range (B + 1))).2 fun i' hi' => hF i' hi',
      (eventually_all_finset (Finset.range (B + 1))).2 fun i' _ => t3 i',
      (eventually_all_finset (Finset.range (B + 1))).2 fun i' hi' => room T hv (t2 i') (θ := θ)
        (by have := h2a.trans_lt ((q2 i' hi').trans_le (min_le_right _ _)); linarith)]
      with j h3 ⟨s, hs, hs'⟩ hB hf hlt hP hF t3 hR c z hc hz
    have hc' := hf ▸ hc
    have htr := trace_same hc'
    have hcv := (mosaic_good (hbit j) hc).1
    have hlt : S j < (callerTrace (p.finite j ω).2.1 c).length := by
      have := hlt c hc'
      have : (S j : ℝ) < (callerTrace (p.finite j ω).2.1 c).length := by linarith
      exact_mod_cast this
    have hz' : P872.before (P872.start (p.finite j ω).2.1 c) (callerTrace (p.finite j ω).2.1 c) (S j) = some z := by
      rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
    have hfirm := h3 c z hc hz
    set d := stopped (x := (p.finite j ω).2.1) c z with hdd
    obtain ⟨t', ht'⟩ : ∃ t', d.target (p.finite j ω).2.1 = some t' := by
      cases h2 : c.target (p.finite j ω).2.1 with
      | none => simp [callerTrace, h2] at hlt
      | some t => exact ⟨t, P1666.stopped_keeps hcv hz' h2⟩
    have hdt : callerTrace (p.finite j ω).2.1 d = (callerTrace (p.finite j ω).2.1 c).drop (S j) := (stopped_trace hcv hz' ht').1
    have hcount : i < ((callerTrace (p.finite j ω).2.1 d).map (detachedCaller (p.finite j ω).2.1 d) ++
        (terminalCaller (p.finite j ω).2.1 d).toList).countP
          (fun y => decide (η * p.scale j ≤ (y.disk.filling.1 : ℝ))) := by
      refine lt_of_lt_of_le (Nat.lt_of_succ_le hs) ?_
      rw [List.countP_append, List.countP_map, hdt]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine P1665.count_at _ _ (S j) s fun i hi => ?_
      obtain ⟨h3, -, e, h5, h6⟩ := hs' i hi
      rw [htr] at h5
      refine ⟨h3, e, by rw [List.getElem?_drop, Nat.add_sub_cancel' h3]; exact h5, decide_eq_true ?_⟩
      rw [P505.detachedCaller_disk]; exact h6
    have hli : i < (callerChildren (p.finite j ω).2.1 d).length := by
      unfold callerChildren
      rw [List.length_mergeSort]
      exact hcount.trans_le List.countP_le_length
    obtain ⟨b, hb⟩ : ∃ b, (callerChildren (p.finite j ω).2.1 d)[i]? = some b := ⟨_, List.getElem?_eq_getElem hli⟩
    have hbig : η * p.scale j ≤ b.disk.filling.1 :=
      sorted_big (fun d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => d.disk.filling.1) _ hcount hb
    have hbp : 0 < b.disk.filling.1 := by
      have : (0 : ℝ) < b.disk.filling.1 := (mul_pos hη hP).trans_le hbig
      exact_mod_cast this
    have hmem := List.mem_of_getElem? hb
    obtain ⟨i', hi', h4⟩ := hB c b hc' ((P1665.stopped_children hc hcv hz hlt).2 b hmem) hbig
    have hi' : i' ∈ Finset.range (B + 1) := Finset.mem_range.2 (by omega)
    obtain ⟨e, c'', e1, e2, e3⟩ := t3 i' hi'
    cases hc'.symm.trans e2
    obtain ⟨s', e4, e5, e6⟩ := stop_child hc hcv hz hlt hmem e1 (Option.some.inj (h4.symm.trans e3)) hbp
    have hroom := hR i' hi' c hc'
    refine ⟨Firm.mono hP hfirm (min_le_left _ _) (le_max_left _ _), s', e, e5, ?_, e6 ▸ hb, ?_⟩
    · rw [hdt, List.length_drop, Nat.cast_sub hlt.le]
      rw [e4] at hroom
      push_cast at hroom
      linarith
    · have hkin : (detachedCaller (p.finite j ω).2.1 d e).fresh = false → Kin d (detachedCaller (p.finite j ω).2.1 d e) :=
        fun h => Kin.kid ⟨rfl, rfl⟩ e h
      have := hF i' hi' _ d (e6 ▸ h4) hkin
      exact Rest.mono hP ((min_le_right _ _).trans (k4 i' hi' (k2 i')).le)
        ((Finset.le_sup (f := Kf) hi').trans (le_max_right _ _)) this

end CriticalFK.P1878
