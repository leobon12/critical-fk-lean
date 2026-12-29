import CriticalFK.P1665Tree
import CriticalFK.P1665End
import CriticalFK.P1291Entries

/-! P1665: children of macroscopic perimeter have bounded numbers; entries of terminals and sweeps are found
at finitely many addresses of the primary tree. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1665
open S08 I01 P1153 P1311 P1291

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- **Every child of macroscopic perimeter** has a bounded number, also the last survivor. -/
theorem kids_bounded (g : P1311.Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {η : ℝ} (hη : 0 < η) : ∃ B : ℕ, ∀ᶠ j in atTop, ∀ c d, finiteCaller (p.finite j ω) a = some c →
      d ∈ callerChildren (p.finite j ω).2.1 c → η * p.scale j ≤ d.disk.filling.1 →
      ∃ i ≤ B, finiteCaller (p.finite j ω) (P873.child a i) = some d := by
  set N := (finite_big (path v) ((life v).toReal + 2).toNNReal
    (show 0 < η / 4 by positivity)).toFinset with hN
  refine ⟨N.card + 1, ?_⟩
  filter_upwards [good_matched g hv (show 0 < η / 4 by positivity),
    g.scale.eventually_gt_atTop 0, g.ring a (η / 2) (by positivity)] with j ⟨R, M⟩ hP hr c d hc hd hbig
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by
    simp [requestTrace, hc]
  have early : ∀ e ∈ callerTrace (p.finite j ω).2.1 c, η * p.scale j ≤ e.child.filling.1 →
      ∃ i ≤ N.card, finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e) := by
    intro e he hb
    obtain ⟨i₀, hi⟩ := List.getElem?_of_mem (ht ▸ he)
    have h2 := (child_size he (by positivity) (hr e (ht ▸ he))).1
    exact child_rank M hP hc (δ := η / 2) (m := η / 2) (by positivity) (by positivity)
      hr (N := N) (fun τ h5 h6 => by
        rw [hN, Set.Finite.mem_toFinset]; exact ⟨h5, by linarith⟩) hi
      (by rw [add_halves]; exact hb.trans h2)
  have cases_of : ∀ d' ∈ callerChildren (p.finite j ω).2.1 c, (∃ e ∈ callerTrace (p.finite j ω).2.1 c,
      d' = detachedCaller (p.finite j ω).2.1 c e) ∨ terminalCaller (p.finite j ω).2.1 c = some d' := by
    intro d' h
    rw [callerChildren, List.mem_mergeSort] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact .inl ⟨e, he, rfl⟩
    · exact .inr (by simpa using h)
  rcases cases_of d hd with ⟨e, he, rfl⟩ | hT
  · rw [P505.detachedCaller_disk] at hbig
    obtain ⟨i, h1, h2⟩ := early e he hbig
    exact ⟨i, by omega, h2⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    have at_child : ∀ {n d'}, (callerChildren (p.finite j ω).2.1 c)[n]? = some d' →
        finiteCaller (p.finite j ω) (P873.child a n) = some d' := fun {n d'} h => by
      rw [P873.finiteCaller_child, hc]; exact h
    rcases Nat.lt_or_ge (N.card + 1) i with h | h
    · have hlt : N.card + 1 < (callerChildren (p.finite j ω).2.1 c).length :=
        h.trans (List.getElem?_eq_some_iff.1 hi).1
      have h1 := List.getElem?_eq_getElem hlt
      set d' := (callerChildren (p.finite j ω).2.1 c)[N.card + 1]
      have h2 : η * p.scale j ≤ d'.disk.filling.1 :=
        hbig.trans (by exact_mod_cast children_sorted _ c h.le hi h1)
      rcases cases_of d' (List.mem_of_getElem? h1) with ⟨e, he, h3⟩ | h3
      · exfalso
        have h4 : d'.disk = e.child := by rw [h3, P505.detachedCaller_disk]
        obtain ⟨i', h5, h6⟩ := early e he (h4 ▸ h2)
        rw [← h3] at h6
        have hpos : 0 < d'.disk.filling.1 := by
          have : (0 : ℝ) < d'.disk.filling.1 := lt_of_lt_of_le (by positivity) h2
          exact_mod_cast this
        have := P873.child_unique (at_child h1) h6 hpos
        omega
      · exact ⟨_, le_rfl, (at_child h1).trans (h3.symm.trans hT)⟩
    · exact ⟨i, h, at_child hi⟩

theorem count_at {α : Type*} (M : List α) (q : α → Bool) (l : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, l ≤ i ∧ ∃ e, M[i - l]? = some e ∧ q e = true) : s.card ≤ M.countP q := by
  have hinj : Set.InjOn (fun i => i - l) (s : Set ℕ) := by
    intro i hi i' hi' h
    have := (hs i hi).1; have := (hs i' hi').1
    dsimp only at h; omega
  rw [← Finset.card_image_of_injOn hinj]
  have h := count_ofFn (fun i : Fin M.length => M[i]) q (s.image fun i => i - l) fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨h1, e, h2, h3⟩ := hs i hi
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h2
    exact ⟨h5, by change q (M[i - l]) = true; rw [h6]; exact h3⟩
  have e : List.ofFn (fun i : Fin M.length => M[i]) = M := List.ofFn_getElem
  rwa [e] at h

/-- The node `a` below the caller `d` has the path of a node of the primary tree at an address in `F`. -/
def Reach (F : Finset S12.Address) (x : PalmSample) (P : ℝ) (a : S12.Address)
    (d : FanCaller (ST1.representative x.2.1.1.1)) : Prop :=
  ∀ d', descendCaller x.2.1 d a = some d' → ∃ b ∈ F, ∃ d'', finiteCaller x b = some d'' ∧
    callerPath x.2.1 d' P = callerPath x.2.1 d'' P

theorem Reach.mono {F F' : Finset S12.Address} (h : F ⊆ F') {x P a} {d : FanCaller (ST1.representative x.2.1.1.1)}
    (H : Reach F x P a d) : Reach F' x P a d := fun d' hd => by
  obtain ⟨b, hb, H⟩ := H d' hd; exact ⟨b, h hb, H⟩

theorem reach_of {F : Finset S12.Address} {x : PalmSample} {P : ℝ} {a b : S12.Address} {d}
    (hd : finiteCaller x b = some d) (hF : under b a ∈ F) : Reach F x P a d := fun d' h =>
  ⟨_, hF, d', by rw [finiteCaller_under, hd]; exact h, rfl⟩

/-- The caller which enters a terminal. -/
theorem entry_cases {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i : ℕ} {n t} {d}
    (hd : terminalEntry x (readMosaicPiece x P q m i (.terminal n t)) = some d) :
    ∃ c z, mosaicCaller x n = some c ∧ mosaicState x n (requestStep x P q m n t) = some z ∧
      ((d = c ∧ requestStep x P q m n t = 0) ∨ d = stopped (x := x.2.1) c z) := by
  unfold terminalEntry at hd
  obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc'' : mosaicCaller x (readMosaicPiece x P q m i (.terminal n t)).request.address = some c' := hc'
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
  refine ⟨c', z, hc', hz, ?_⟩
  split_ifs at hd with h3
  · exact .inl ⟨(Option.some.inj hd).symm, h3.1⟩
  · right
    rw [ite_eq_right (by
      rintro ⟨q1, q2⟩
      exact h3 ⟨q1, by simpa [hc''] using q2⟩)] at hD
    subst hD
    exact (Option.some.inj hd).symm

theorem state_le {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {w}
    (hw : mosaicState x n l = some w) : l ≤ (mosaicTrace x n).length := by
  rcases l with - | l
  · omega
  · rw [P874.requestState_eq hc] at hw
    simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hw
    exact (List.getElem?_eq_some_iff.mp he).1

/-- **Entries of a terminal.** -/
theorem terminal_reach (g : P1311.Good p ω) (hd : Dense p ω) (hE : Ends p ω m)
    (hbit : ∀ j, (p.finite j ω).2.2.2 = false) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) (a : S12.Address) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d, terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d →
      (a ≠ [] ∨ requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = 0) →
      Reach F (p.finite j ω) (p.scale j) a d := by
  have h0 := hl.at hr
  obtain ⟨a₀, v, hv, hf⟩ := follow g n (h0.mono fun j hj => state_caller hj.2.1)
  by_cases ht : t = .start
  · subst ht
    refine ⟨{under a₀ a}, hf.mono fun j hf d hd _ => ?_⟩
    obtain ⟨c, z, hc, hz, h1⟩ := entry_cases hd
    have hc' := hf ▸ hc
    rcases h1 with ⟨rfl, -⟩ | rfl
    · exact reach_of hc' (Finset.mem_singleton_self _)
    · obtain rfl : P872.start (p.finite j ω).2.1 c = z := by
        have hz : mosaicState (p.finite j ω) n 0 = some z := hz
        rw [P874.requestState_zero hc] at hz
        exact Option.some.inj hz
      intro d' hd'
      obtain ⟨d'', h2, h3⟩ := start_tree (p.scale j) a (mosaic_good (hbit j) hc).1 hd'
      exact ⟨_, Finset.mem_singleton_self _, d'', by rw [finiteCaller_under, hc']; exact h2, h3⟩
  set S := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t with hS
  have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t ∧ 0 < S j := by
    refine h0.mono fun j hj => ?_
    have hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    exact ⟨hj.1, hj.2 ht⟩
  cases a with
  | nil =>
    refine ⟨∅, hV.mono fun j hj d _ h1 => ?_⟩
    rcases h1 with h1 | h1
    · exact absurd rfl h1
    · exact absurd h1 hj.2.ne'
  | cons k r =>
  have hle : ∀ᶠ j in atTop, S j ≤ (requestTrace (p.finite j ω) a₀).length := by
    filter_upwards [h0, hf] with j hj hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.2.1
    obtain ⟨c, hc⟩ := state_caller hj.2.1
    rw [← trace_same hf]
    exact state_le hc (show mosaicState (p.finite j ω) n (S j) = some z from hz)
  obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hl.positive (hV.mono fun j h => h.1)
  obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node a₀) (g.life a₀ v hv)
  have hT := T_atTop g.scale
  have hσl : (σ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hσ hlen (by
    filter_upwards [hle, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
  have hσ' : (σ : ℝ) < (life v).toReal := by
    refine lt_of_le_of_ne hσl fun he => ?_
    obtain ⟨e1, e2⟩ := hE a₀ v hv
    rcases kσ with ⟨h1, -⟩ | ⟨lo, hi, k, rfl, h1, h2, -⟩ | ⟨h1, -⟩
    · exact ht h1
    · exact e2 lo hi k h1 (h2.symm.trans he)
    · refine h1 ?_
      have : σ = (life v).toNNReal := by
        rw [← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal]; exact he
      rw [this]; exact e1
  have hlt : ∀ᶠ j in atTop, S j < (requestTrace (p.finite j ω) a₀).length := by
    filter_upwards [hσ.eventually_lt hlen hσ', hT.eventually_gt_atTop 0] with j h1 h2
    exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1
  obtain ⟨η, hη, hM⟩ := many_of g hd hv (τ := (life v).toNNReal)
    (by rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]; exact hσ')
    (by rw [ENNReal.coe_toNNReal_eq_toReal]) hσ
    (by rw [ENNReal.coe_toNNReal_eq_toReal]; exact hlen) (k + 1)
  obtain ⟨B, hB⟩ := kids_bounded g hv hη
  refine ⟨(Finset.range (B + 1)).image fun i => under (P873.child a₀ i) r, ?_⟩
  filter_upwards [hV, hlt, hM, hB, hf] with j ⟨_, hpos⟩ hlt ⟨s, hs, hs'⟩ hB hf d hd _
  obtain ⟨c, z, hc, hz, h1⟩ := entry_cases hd
  obtain rfl := h1.resolve_left fun h => hpos.ne' h.2
  have hc' := hf ▸ hc
  have htr : requestTrace (p.finite j ω) a₀ = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc']
  have hcv := (mosaic_good (hbit j) hc).1
  rw [htr] at hlt
  obtain ⟨k1, k2⟩ := stopped_children hc hcv hz hlt
  intro d' hd'
  obtain ⟨b, hb, hd'⟩ := Option.bind_eq_some_iff.1 hd'
  have hz' : P872.before (P872.start (p.finite j ω).2.1 c) (callerTrace (p.finite j ω).2.1 c) (S j) = some z := by
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
  obtain ⟨t', ht'⟩ : ∃ t', (stopped (x := (p.finite j ω).2.1) c z).target (p.finite j ω).2.1 = some t' := by
    cases h2 : (stopped (x := (p.finite j ω).2.1) c z).target (p.finite j ω).2.1 with
    | none => rw [no_children h2] at hb; simp at hb
    | some t' => exact ⟨t', rfl⟩
  have hbig : η * p.scale j ≤ b.disk.filling.1 := by
    refine sorted_big (fun d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => d.disk.filling.1) _
      (lt_of_lt_of_le (Nat.lt_of_succ_le hs) ?_) hb
    rw [List.countP_append, List.countP_map, (stopped_trace hcv hz' ht').1]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine count_at _ _ (S j) s fun i hi => ?_
    obtain ⟨h3, -, e, h5, h6⟩ := hs' i hi
    rw [htr] at h5
    refine ⟨h3, e, by rw [List.getElem?_drop, Nat.add_sub_cancel' h3]; exact h5, decide_eq_true ?_⟩
    rw [P505.detachedCaller_disk]; exact h6
  obtain ⟨i, hi, h4⟩ := hB c b hc' (k2 b (List.mem_of_getElem? hb)) hbig
  exact reach_of h4 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩) d' hd'

/-- **Entries of a sweep** with macroscopic perimeter. -/
theorem sweep_reach (g : P1311.Good p ω) {h : ℕ} {n a₀ : S12.Address} {v t u} (S : Swept p ω m h n a₀ v t u)
    (i : ℕ) {η : ℝ} (hη : 0 < η) (a : S12.Address) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ k d, sweepEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)) k = some d →
      η * p.scale j ≤ d.disk.filling.1 → Reach F (p.finite j ω) (p.scale j) a d := by
  obtain ⟨B, hB⟩ := kids_bounded g S.node hη
  refine ⟨(Finset.range (B + 1)).image fun i => under (P873.child a₀ i) a, ?_⟩
  filter_upwards [hB, S.name] with j hB hf k d hd hper
  unfold sweepEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl := Option.some.inj hd
  have hc : mosaicCaller (p.finite j ω) n = some c := hc
  have hmem := List.mem_of_getElem? (P1118.sweep_event rfl he)
  rw [P874.requestTrace_eq hc] at hmem
  obtain ⟨i, hi, h4⟩ := hB c _ (hf ▸ hc) (by
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)) hper
  exact reach_of h4 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)

end CriticalFK.P1665
