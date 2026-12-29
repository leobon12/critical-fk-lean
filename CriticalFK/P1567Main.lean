import CriticalFK.P1567Rank
import CriticalFK.P1192Transfer
import CriticalFK.P560Reach
import CriticalFK.P1291Limit
import CriticalFK.P551Final
import CriticalFK.P551Marking

/-! P1567: `P1190.Gap4`. At almost every limit scale all sweep paths have arbitrarily many negative jumps. J1 convergence
gives them back to every sequence of keys, and the ranks of the disks then have positive perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S08 I01 P1190 P1311 P1291

/-- There is no sweep number s. -/
def NoSweep (c : FiniteChartCode) (s : ℕ) : Prop :=
  ∀ (x : PalmSample) P m, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = none

/-- All sweep paths have arbitrarily many negative jumps. -/
def Rich (c : FiniteChartCode) (s : ChartScales) : Prop :=
  ∀ i, NoSweep c i ∨ ∀ N, ∃ η > 0, ∃ M, Deep (s.2.2 i) N η M

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

theorem rich_finite (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (bound : ℕ) : ∀ᵐ z ∂limitChartMeasure p c bound, ∀ i, NoSweep c i ∨ ∀ N, ∃ η > 0, ∃ M,
      ∀ᶠ j in atTop, Deep ((finiteScales c (p.finite j z.1) (p.scale j) z.2).2.2 i) N η M := by
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hgood := P1311.good_ae hp ((P872.mesh_of_marked hp).mono fun ω h => h.2.2.2.2) (P1311.limitCutoffs_of h1 h3 _ p hp)
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.2.1 j).2.1
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (hgood.and (falling_ae h1 h3 hp))),
    ae_restrict_of_ae (neutral_ae hp), ae_restrict_mem (stable_measurable p hms c bound)] with z ⟨hg, hd⟩ hN hS i
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 :=
    (show ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j from hS).mono fun j hj => hj.2
  rcases sweep_request c.key.requests i with h | ⟨i₀, n, t, u, e1, e2⟩
  · exact .inl h
  · exact .inr fun N => word_deep hg hd hN (hr.mono fun j hj => hj.1.2.1) (hr.mono fun j hj => hj.1.2.2.1) e1 e2 N

/-- **Almost every limit scale is rich.** -/
theorem rich_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L)
    (hc : c.Separable) (B : P1192.BorelReads) (bound : ℕ) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), Rich c s := by
  have hL := h.2.2.2
  have i1 := P591.scales_nice.borel
  have i2 := P591.scales_nice.metric
  have i3 := P591.scales_nice.second
  have i4 := (P591.cut_nice c).borel
  have i5 := (P591.cut_nice c).metric
  have i6 := (P591.cut_nice c).second
  have i7 := (P591.input_nice).borel
  have i8 := (P591.input_nice).metric
  have i9 := (P591.input_nice).second
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mf : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have mt : Measurable fun ω => (p.limit ω).tree := h.1.1.2.2.1.2.1
  obtain ⟨e1, e2, e3, e4, -⟩ := hL.2.2 c bound
  have e2' : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ ∞ := isFiniteMeasure_restrict.1 e2
  have jm : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
    P564.finiteJoint_measurable (mf j) (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
  have jM : Measurable fun z : Ω × MosaicMarks => (((p.limit z.1).tree, (fun b => L.actual c b z), L.cut c z) : BlockJoint c) :=
    (mt.comp measurable_fst).prodMk (Measurable.prodMk (Measurable.of_eval fun b => hL.1 c b) (hL.2.1 c))
  have hm := P1159.mass_tendsto jm jM e3 e2 e4
  let f : ℕ → Ω × MosaicMarks → ChartScales := fun j z => finiteScales c (p.finite j z.1) (p.scale j) z.2
  have hπ : Measurable fun e : BlockJoint c => e.2.2.1 := measurable_snd.snd.fst
  let π : C(BlockJoint c, ChartScales) := ⟨fun q => q.2.2.1, continuous_snd.snd.fst⟩
  have mG : ∀ j, Measurable (f j) := fun j => hπ.comp (jm j)
  have mF : Measurable fun z => (L.cut c z).1 := hπ.comp jM
  have hw := P560.weakLimit_map (Y := ChartScales) e4 π hπ
  have w1 : ∀ j, (finiteChartJoint p F c bound j).map π =
      ((p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)).map (f j) := fun j => Measure.map_map hπ (jm j)
  have w2 : (limitChartJoint p L c bound).map π =
      ((p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound)).map (fun z => (L.cut c z).1) := Measure.map_map hπ jM
  simp only [w1, w2] at hw
  let D : ℕ → ℕ → Set ChartScales := fun κ r =>
    {s | NoSweep c κ.unpair.1 ∨ Deep (s.2.2 κ.unpair.1) κ.unpair.2 (1 / ((r : ℝ) + 1)) r}
  let Q : ℕ → ℕ → ℕ → Set (Ω × MosaicMarks) := fun κ r j => {z | keyScales c (p.scale j) (finiteKey p c j z) ∈ D κ r}
  have hD : ∀ κ r r', r ≤ r' → D κ r ⊆ D κ r' := by
    intro κ r r' hr s hs
    have : (r : ℝ) ≤ r' := by exact_mod_cast hr
    exact hs.imp_right fun hs => hs.mono (by gcongr) (by exact_mod_cast hr)
  obtain ⟨ρ, hρ⟩ := P560.reach_ae e1 e2' (fun z hz => hz) hm mG mF hw (K := fun _ _ => univ) (Q := Q)
    (fun n => .of_forall fun z => .of_forall fun j => mem_univ _) (fun _ _ _ _ => subset_rfl) (fun κ => by
      refine P560.mass_of_ae e1 e2' (fun z hz => hz) hm (Q := fun r j => Q κ r j) (fun r j => ?_)
        (fun r r' j hr z hz => hD κ r r' hr hz) ?_
      · exact P564.finiteKey_measurable (mf j) (Set.to_countable {k | keyScales c (p.scale j) k ∈ D κ r}).measurableSet
      · filter_upwards [rich_finite h1 h3 h.1 c bound, ae_restrict_mem₀ e1] with z z1 z2
        rcases z1 κ.unpair.1 with z1 | z1
        · exact ⟨0, .of_forall fun j => .inl z1⟩
        · obtain ⟨η, hη, M, z1⟩ := z1 κ.unpair.2
          obtain ⟨r1, hr1⟩ := exists_nat_one_div_lt hη
          obtain ⟨r2, hr2⟩ := exists_nat_ge M
          refine ⟨max r1 r2, ?_⟩
          filter_upwards [z1, (show ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j from z2)] with j z1 z3
          refine .inr ?_
          rw [P1192.key_scales hc z3]
          refine z1.mono ((Nat.one_div_le_one_div (le_max_left _ _)).trans hr1.le) (hr2.trans ?_)
          exact_mod_cast le_max_right r1 r2)
  have hR : MeasurableSet (⋃ i, P560.reach f (finiteChartEvent p c bound) (fun _ _ => univ) Q (ρ i)) :=
    .iUnion fun i => (P560.reach_closed _ _ _ _ _).measurableSet
  refine ((ae_map_iff mF.aemeasurable hR).2 hρ).mono fun s hs i => ?_
  obtain ⟨i', hs⟩ := mem_iUnion.1 hs
  obtain ⟨J, w, hJ, hw, hq, hlim⟩ := P560.reach_seq hs
  by_cases hno : NoSweep c i
  · exact .inl hno
  refine .inr fun N => ?_
  have hx : Tendsto (fun n => (f (J n) (w n)).2.2 i) atTop (𝓝 (s.2.2 i)) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
  refine ⟨_, half_pos (Nat.one_div_pos_of_nat (n := ρ i' (Nat.pair i N))), _, Deep.lim hx
    (Nat.one_div_pos_of_nat (n := ρ i' (Nat.pair i N))) (M := (ρ i' (Nat.pair i N) : ℝ≥0)) ?_⟩
  filter_upwards [hq (Nat.pair i N)] with n hn
  have hn : keyScales c (p.scale (J n)) (finiteKey p c (J n) (w n)) ∈ D (Nat.pair i N) (ρ i' (Nat.pair i N)) := hn
  rw [P1192.key_scales hc (hw n).1] at hn
  simp only [D, Nat.unpair_pair] at hn
  exact hn.resolve_left hno

/-- **At a rich limit scale every entry is safe**, along every sequence of keys. -/
theorem rich_safe (h : IsBlockExtraction p F L) (hc : c.Separable) (B : P1192.BorelReads) {bound : ℕ} {s : ChartScales}
    (hs : Rich c s) (i : ℕ) : P1192.Surely p c bound s fun j z => SafeEntry p c j z i := by
  have hP : Tendsto p.scale atTop atTop := h.1.1.1
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure p.law
  let x₀ : PalmSample := p.finite 0 ω₀
  refine P1192.surely_of_key h hc B (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun σ hσ => ?_
  cases hr : (mosaicRequests c.key.requests)[i.unpair.1]? with
  | none =>
    refine .of_forall fun j z _ _ _ d hd => ?_
    have hn : (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2)[i.unpair.1]? = none := by
      simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]
    unfold P564.entryAt nuisanceEntry at hd
    dsimp only at hd
    split at hd
    · cases hd
    · obtain ⟨q', h1, -⟩ := Option.bind_eq_some_iff.1 hd
      rw [hn] at h1; cases h1
  | some q =>
    have read : ∀ j (z : Ω × MosaicMarks) d, P564.entryAt p c j z i = some d →
        (match (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 i.unpair.1 q).request with
          | .terminal _ _ => if i.unpair.2 = 0 then terminalEntry (p.finite j z.1) (readMosaicPiece (p.finite j z.1)
              (p.scale j) (mosaicRequests c.key.requests) z.2 i.unpair.1 q) else none
          | .sweep _ _ _ => (((List.range (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests)
              z.2 i.unpair.1 q).events.length).filterMap (sweepEntry (p.finite j z.1) (readMosaicPiece (p.finite j z.1)
              (p.scale j) (mosaicRequests c.key.requests) z.2 i.unpair.1 q))).mergeSort
                (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[i.unpair.2]?
          | _ => none) = some d := by
      intro j z d hd
      unfold P564.entryAt nuisanceEntry at hd
      dsimp only at hd
      split at hd
      · cases hd
      · obtain ⟨q', h1, h2⟩ := Option.bind_eq_some_iff.1 hd
        rw [piece_at hr] at h1; cases h1
        exact h2
    cases q with
    | terminal n t =>
      refine .of_forall fun j z _ hreal _ d hd => ?_
      have hd := read j z d hd
      simp only [P562.readMosaicPiece_request] at hd
      split_ifs at hd
      obtain ⟨z', hz', hz0⟩ := hreal.1.2.2.2.2.2.2.2.2.1.2.1 _ (List.mem_of_getElem? (piece_at hr)) n t
        (P562.readMosaicPiece_request _ _ _ _ _ _)
      obtain ⟨h1, h2⟩ := terminal_safe rfl ⟨z', hz', hz0⟩ hd
      exact ⟨h1, fun _ => h2⟩
    | sweep n t u =>
      obtain ⟨s₀, hs₀⟩ := sweep_number hr
      obtain ⟨η, hη, M, hdeep⟩ := (hs s₀).resolve_left (fun hno => by
        have := (hno x₀ 0 default).symm.trans (hs₀ x₀ 0 default); cases this) (i.unpair.2 + 1)
      have hx : Tendsto (fun j => (σ j).2.2 s₀) atTop (𝓝 (s.2.2 s₀)) :=
        ((continuous_apply s₀).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hσ
      filter_upwards [hdeep.near hx hη, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop (6 / η)]
        with j hj hP1 hP2 z _ _ hz d hd
      rw [← hz] at hj
      obtain ⟨I, hI, hI'⟩ := hj.moves hP1 (half_pos hη)
      have hd := read j z d hd
      simp only [P562.readMosaicPiece_request] at hd
      have hbig : 3 ≤ η / 2 * p.scale j := by
        have := (div_le_iff₀ hη).1 hP2; linarith
      obtain ⟨h1, h2⟩ := sweep_safe rfl I (Nat.lt_of_succ_le hI) (fun k hk => by
        obtain ⟨y, h3, h4⟩ := hI' k hk
        refine ⟨y, ?_, ?_⟩
        · simp only [actualSweep, hs₀, Option.map_some, Option.getD_some] at h3
          exact h3
        · have : (y.2 : ℝ) ≤ ((-3 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this) hd
      exact ⟨h1, fun _ => h2⟩
    | _ =>
      refine .of_forall fun j z _ _ _ d hd => ?_
      have hd := read j z d hd
      simp only [P562.readMosaicPiece_request] at hd
      cases hd

/-- **Gap4 of P1190.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1190.Gap4 := by
  intro Ω _ p F L h c hc bound
  have B : P1192.BorelReads := ⟨CriticalFK.P551.BlockReadoutBorel_of, CriticalFK.P551.ChartCutBorel_of,
    CriticalFK.P551.ChartMarkingFinite_of⟩
  exact ⟨{s | Rich c s}, rich_ae h1 h3 h hc B bound, fun s hs a ha i => rich_safe h hc B hs i a ha⟩

end CriticalFK.P1567
#print axioms CriticalFK.P1567.Gap4_of
