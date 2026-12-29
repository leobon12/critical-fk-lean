import CriticalFK.P1878Stop
import CriticalFK.P1825Plan

/-! P1878: **`P1825.Gap1`**. Entries of a terminal are primary callers or stopped ones; entries of a sweep with large perimeter
are primary callers at finitely many addresses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1878
open S03 S08 S48 I01 P656 P1153 P1311 P1291 P1825 P1665

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- First θ, then κ and K, then the size. -/
def Order (Q : ℝ → ℝ → ℕ → ℕ → Prop) : Prop := ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop, Q θ κ K j

theorem order_all {ι : Type*} [Finite ι] {Q : ι → ℝ → ℝ → ℕ → ℕ → Prop}
    (mono : ∀ r θ κ κ' K K' j, κ' ≤ κ → K ≤ K' → Q r θ κ K j → Q r θ κ' K' j) (h : ∀ r, Order (Q r)) :
    Order fun θ κ K j => ∀ r, Q r θ κ K j := by
  have := Fintype.ofFinite ι
  choose f f0 h using h
  obtain ⟨θ₀, h1, h2⟩ := margin (Finset.univ : Finset ι) f
  refine ⟨θ₀, h1, fun θ h3 h4 => ?_⟩
  choose κ k0 K h using fun r => h r θ h3 (h4.trans (h2 r (Finset.mem_univ r) (f0 r)).le)
  obtain ⟨κ₀, k1, k2⟩ := margin (Finset.univ : Finset ι) κ
  refine ⟨κ₀, k1, Finset.univ.sup K, (eventually_all.2 h).mono fun j hj r => ?_⟩
  exact mono r θ _ _ _ _ j (k2 r (Finset.mem_univ r) (k0 r)).le (Finset.le_sup (f := K) (Finset.mem_univ r)) (hj r)

/-- What is used at one sample. -/
structure Sound (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  bit : ∀ j, (p.finite j ω).2.2.2 = false
  good : P1311.Good p ω
  dense : Dense p ω
  neutral : Neutral p ω m
  typ : P1697.Typ p ω
  hold : Hold p ω
  ends : Ends p ω m

/-- The certificate of the entry d, if it continues a list. -/
def Cert (p : PrimaryData Ω) (ω : Ω) (a : List ℕ) (θ κ : ℝ) (K j : ℕ) (d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)) : Prop :=
  0 < p.scale j → d.fresh = false → Along (p.finite j ω).2.1 (p.scale j) κ θ K d d a

theorem Cert.mono {a : List ℕ} {θ κ κ' : ℝ} {K K' j : ℕ} {d} (hκ : κ' ≤ κ) (hK : K ≤ K') (h : Cert p ω a θ κ K j d) :
    Cert p ω a θ κ' K' j d := fun hP hf => Along.mono hP hκ hK a (h hP hf)

/-- Primary callers at a fixed address. -/
theorem node_cert (T : P1697.Typ p ω) (H : Hold p ω) (a : List ℕ) (A : S12.Address) : Order fun θ κ K j => ∀ d,
    finiteCaller (p.finite j ω) A = some d → Cert p ω a θ κ K j d := by
  obtain ⟨θ₀, h1, h2⟩ := tree_ev T H a A
  refine ⟨θ₀, h1, fun θ h3 h4 => ?_⟩
  obtain ⟨κ, h5, K, h6⟩ := h2 θ h3 h4
  refine ⟨κ, h5, K, h6.mono fun j h d hd _ hf => ?_⟩
  have := h d d hd fun _ => ⟨rfl, rfl⟩
  unfold Rest at this
  rwa [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)] at this

/-- **Entries of a terminal.** -/
theorem terminal_cert (U : Sound p ω m) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) (a : List ℕ) : Order fun θ κ K j => ∀ d, terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d → Cert p ω a θ κ K j d := by
  have g := U.good
  have h0 := hl.at hr
  obtain ⟨A, v, hv, hf⟩ := follow g n (h0.mono fun j hj => P1311.state_caller hj.2.1)
  have hlife : 0 < (life v).toReal := by
    obtain ⟨v', hv', hg⟩ := P964.present U.typ.conv.good A
    cases Sum.inr.inj (hv.symm.trans hv')
    exact ENNReal.toReal_pos hg.life_pos.ne' hg.life_top
  set S := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t with hS
  -- the stop has a time strictly before the end
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ≥0, Tendsto (fun j => (S j : ℝ) / P1153.T p j) atTop (𝓝 σ) ∧ (σ : ℝ) < (life v).toReal := by
    by_cases ht : t = .start
    · subst ht
      refine ⟨0, ?_, hlife⟩
      have : ∀ j, S j = 0 := fun j => rfl
      simp [this]
    have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t ∧ 0 < S j := by
      refine h0.mono fun j hj => ?_
      have hj := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj
      exact ⟨hj.1, hj.2 ht⟩
    have hle : ∀ᶠ j in atTop, S j ≤ (requestTrace (p.finite j ω) A).length := by
      filter_upwards [h0, hf] with j hj hf
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.2.1
      obtain ⟨c, hc⟩ := P1311.state_caller hj.2.1
      rw [← P1311.trace_same hf]
      exact state_le hc (show mosaicState (p.finite j ω) n (S j) = some z from hz)
    obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hl.positive (hV.mono fun j h => h.1)
    obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node A) (g.life A v hv)
    have hσl : (σ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hσ hlen (by
      filter_upwards [hle, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
    refine ⟨σ, hσ, lt_of_le_of_ne hσl fun he => ?_⟩
    obtain ⟨e1, e2⟩ := U.ends A v hv
    rcases kσ with ⟨h1, -⟩ | ⟨lo, hi, k, rfl, h1, h2, -⟩ | ⟨h1, -⟩
    · exact ht h1
    · exact e2 lo hi k h1 (h2.symm.trans he)
    · refine h1 ?_
      have : σ = (life v).toNNReal := by
        rw [← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal]; exact he
      rw [this]; exact e1
  obtain ⟨θ₁, q1, h1⟩ := node_cert U.typ U.hold a A
  obtain ⟨θ₂, q2, h2⟩ := stop_ev U.typ U.hold g U.dense U.bit hv hf hσ hσ' a
  refine ⟨min θ₁ θ₂, lt_min q1 q2, fun θ h3 h4 => ?_⟩
  obtain ⟨κ₁, k1, K₁, h1⟩ := h1 θ h3 (h4.trans (min_le_left _ _))
  obtain ⟨κ₂, k2, K₂, h2⟩ := h2 θ h3 (h4.trans (min_le_right _ _))
  refine ⟨min κ₁ κ₂, lt_min k1 k2, max K₁ K₂, ?_⟩
  filter_upwards [h1, h2, hf] with j h1 h2 hf d hd
  obtain ⟨c, z, hc, hz, h5⟩ := entry_cases hd
  rcases h5 with ⟨rfl, -⟩ | rfl
  · exact (h1 _ (hf ▸ hc)).mono (min_le_left _ _) (le_max_left _ _)
  · exact fun hP _ => Along.mono hP (min_le_right _ _) (le_max_right _ _) a (h2 c z hc hz)

/-- **Entries of a sweep** with large perimeter. -/
theorem sweep_cert (U : Sound p ω m) {h : ℕ} {n A : S12.Address} {v t u} (S : Swept p ω m h n A v t u) (i : ℕ) {η : ℝ} (hη : 0 < η)
    (a : List ℕ) : Order fun θ κ K j => ∀ k d, sweepEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)) k = some d →
      η * p.scale j ≤ d.disk.filling.1 → Cert p ω a θ κ K j d := by
  obtain ⟨B, hB⟩ := kids_bounded U.good S.node hη
  obtain ⟨θ₀, h1, h2⟩ := order_all (ι := Fin (B + 1)) (Q := fun i θ κ K j => ∀ d,
      finiteCaller (p.finite j ω) (P873.child A i) = some d → Cert p ω a θ κ K j d)
    (fun r θ κ κ' K K' j hκ hK h d hd => (h d hd).mono hκ hK) fun i => node_cert U.typ U.hold a (P873.child A i)
  refine ⟨θ₀, h1, fun θ h3 h4 => ?_⟩
  obtain ⟨κ, k1, K, h5⟩ := h2 θ h3 h4
  refine ⟨κ, k1, K, ?_⟩
  filter_upwards [h5, hB, S.name] with j h5 hB hf k d hd hper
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
  exact h5 ⟨i, by omega⟩ _ h4

/-- **Entries of a block.** -/
theorem block_cert (U : Sound p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (b : Fin c.blocks) (i : ℕ)
    (a : List ℕ) : Order fun θ κ K j => ∀ d, blockEntry c b (p.finite j ω) (p.scale j) m i = some d → Cert p ω a θ κ K j d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) U.good U.dense U.neutral hl i
  obtain ⟨θ₁, q1, ht⟩ := order_all (ι := Fin (compiledLayout c b).terminals.length) (Q := fun r θ κ K j => ∀ q d,
      (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[(compiledLayout c b).terminals[r]]? = some q →
      terminalEntry (p.finite j ω) q = some d → Cert p ω a θ κ K j d)
    (fun r θ κ κ' K K' j hκ hK h q d h2 h3 => (h q d h2 h3).mono hκ hK) fun r => by
    obtain ⟨j₀, h0⟩ := hr.exists
    obtain ⟨-, h1⟩ := P1118.terminal_group h0 (P1118.layout_terminal (List.getElem_mem r.isLt))
    obtain ⟨n, t, h2⟩ : ∃ n t, (mosaicRequests c.key.requests)[(compiledLayout c b).terminals[r.val]]? =
        some (.terminal n t) := by
      unfold retainedTerminal at h1
      cases h3 : (mosaicRequests c.key.requests)[(compiledLayout c b).terminals[r.val]]? with
      | none => rw [h3] at h1; cases h1
      | some q =>
        rw [h3] at h1
        cases q <;> try cases h1
        exact ⟨_, _, rfl⟩
    obtain ⟨θ₀, h3, h4⟩ := terminal_cert U hl h2 a
    refine ⟨θ₀, h3, fun θ h5 h6 => ?_⟩
    obtain ⟨κ, h7, K, h8⟩ := h4 θ h5 h6
    refine ⟨κ, h7, K, h8.mono fun j h4 q d hq hd => ?_⟩
    obtain rfl := Option.some.inj ((piece_get h2).symm.trans hq)
    exact h4 d hd
  obtain ⟨θ₂, q2, hs⟩ := order_all (ι := Fin (compiledLayout c b).sweeps.length) (Q := fun r θ κ K j => ∀ q k d,
      pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) (compiledLayout c b).sweeps[r] = some q →
      sweepEntry (p.finite j ω) q k = some d → η * p.scale j ≤ d.disk.filling.1 → Cert p ω a θ κ K j d)
    (fun r θ κ κ' K K' j hκ hK h q k d h2 h3 h4 => (h q k d h2 h3 h4).mono hκ hK) fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine ⟨1, one_pos, fun θ _ _ => ⟨1, one_pos, 0, Eventually.of_forall fun j q k d hq => ?_⟩⟩
      rw [h] at hq; cases hq
    · obtain ⟨A, v, S⟩ := swept_of U.good hl h1
      obtain ⟨θ₀, h3, h4⟩ := sweep_cert U S i hη a
      refine ⟨θ₀, h3, fun θ h5 h6 => ?_⟩
      obtain ⟨κ, h7, K, h8⟩ := h4 θ h5 h6
      refine ⟨κ, h7, K, h8.mono fun j h3 q k d hq hd hper => ?_⟩
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      exact h3 k d hd hper
  refine ⟨min θ₁ θ₂, lt_min q1 q2, fun θ h3 h4 => ?_⟩
  obtain ⟨κ₁, k1, K₁, ht⟩ := ht θ h3 (h4.trans (min_le_left _ _))
  obtain ⟨κ₂, k2, K₂, hs⟩ := hs θ h3 (h4.trans (min_le_right _ _))
  refine ⟨min κ₁ κ₂, lt_min k1 k2, max K₁ K₂, ?_⟩
  filter_upwards [ht, hs, hbig] with j ht hs hbig d hd
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  have hbig := hbig (not_le.1 hi)
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd
    have h1 : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    exact (ht r q d hq hd).mono (min_le_left _ _) (le_max_left _ _)
  · rw [hrr] at hd hbig
    have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    refine (hs r q k d hq hd ((hbig rfl).trans (le_of_eq ?_))).mono (min_le_right _ _) (le_max_right _ _)
    unfold sweepEntry at hd
    obtain ⟨c', -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    rw [P1295.detached_disk]
    have hw : actualSweep (p.finite j ω) (p.scale j) c.key.requests m (compiledLayout c b).sweeps[r] =
        q.events.map eventDecoration := by simp only [actualSweep, hq, Option.map_some, Option.getD_some]
    have key : ∀ (L : List (S08.RawMove × StepDecoration)) (k : ℕ) (hk : k < L.length),
        L = q.events.map eventDecoration → q.events[k]? = some e → L[k].2.2 = e.child.filling := by
      rintro L k hk rfl he
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 he
      rw [List.getElem_map, h2]; rfl
    exact congrArg (fun D : Filling => (D.1 : ℝ)) (key _ k.val k.isLt hw he)

/-- **`P1825.Gap1`**, no hypotheses. -/
theorem Gap1_of : CriticalFK.P1825.Gap1 := by
  intro h1 h3 Ω _ p hp c _ b i bound a δ hδ
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (P1665.ends_ae h1 h3 hp),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1341.tame_ae h1 h3 hp))] with z g hE hT
  obtain ⟨θ₀, h4, h5⟩ := block_cert ⟨g.bit, g.good, g.dense, g.neutral, g.typ, hT.held, hE⟩ g.real b i a
  have h6 : 0 < min θ₀ (min δ (1 / 2)) := lt_min h4 (lt_min hδ (by norm_num))
  obtain ⟨κ, h7, K, h8⟩ := h5 _ h6 (min_le_left _ _)
  refine ⟨_, h6, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), κ, h7, K, ?_⟩
  filter_upwards [h8, g.good.scale.eventually_gt_atTop 0] with j h8 hP d hd hf
  exact h8 d hd hP hf

end CriticalFK.P1878
#print axioms CriticalFK.P1878.Gap1_of
#check (CriticalFK.P1878.Gap1_of : CriticalFK.P1825.Gap1)
