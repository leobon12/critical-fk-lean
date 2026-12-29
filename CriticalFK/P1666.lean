import CriticalFK.P1666Stop
import CriticalFK.P967Plan
import CriticalFK.P967Disks
import CriticalFK.P1291Marks

/-! P1666: `P967.Gap6`. The entry of each stopped terminal converges along the realized sizes, at almost every sample
with its marks: its name leads to one primary caller, and the stop is a marked time or the end of a matched jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1666
open S08 I01 P1153 P1374

/-- A terminal does not stop just before a designated jump: the piece of this jump would come after the stop. -/
theorem terminal_ends {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} (ha : finiteMosaicAdmissible x P h m) {n : ℕ} {b t}
    (hr : (mosaicRequests h)[n]? = some (.terminal b t)) (i : ℕ) : t ≠ .beforeJump i := by
  rintro rfl
  obtain ⟨-, hv, hs, -⟩ := ha
  have hn := hv _ (P1311.piece_mem hr)
  obtain ⟨-, -, -, hy, -⟩ := hn
  obtain ⟨r, ε, f, h1, h2, h3⟩ := P966.designated_get (hy.2.2 i (.inl rfl))
  obtain ⟨⟨I, e⟩, h5⟩ := Option.isSome_iff_exists.mp (P1311.jump_piece h2 (hv _ (P1311.piece_mem h1)))
  have h6 : (mosaicJumpIndices x b P ε f)[m.2[i]?.getD 0]? = some I := by
    obtain ⟨i', q1, q2⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨e', q3, q4⟩ := Option.bind_eq_some_iff.mp q2
    cases q4; exact q1
  obtain ⟨-, w2⟩ := P966.jump_window (q := mosaicRequests h) h2 h5
  have hne : n ≠ i := by
    rintro rfl
    rw [hr] at h1; cases h1; simp [P1311.asks] at h2
  set p := readMosaicPiece x P (mosaicRequests h) m n (.terminal b (.beforeJump i)) with hp
  set q := readMosaicPiece x P (mosaicRequests h) m i r with hq
  have g1 : (finiteMosaicPieces x P h m)[n]? = some p := P1159.piece_at hr
  have g2 : (finiteMosaicPieces x P h m)[i]? = some q := P1159.piece_at h1
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp g1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp g2
  have hsep : p.Separate q ∨ q.Separate p := by
    rw [List.pairwise_iff_getElem] at hs
    rcases lt_or_gt_of_ne hne with hl | hl
    · left; have := hs n i l1 l2 hl; rwa [e1, e2] at this
    · right; have := hs i n l2 l1 hl; rwa [e1, e2] at this
  have hpr : p.request = .terminal b (.beforeJump i) := P562.readMosaicPiece_request ..
  have hqr : q.request = r := P562.readMosaicPiece_request ..
  have hf : p.first = I := by simp [hp, readMosaicPiece, requestStep, MosaicRequest.address, h3, h6]
  have hle : q.last ≤ p.first := by
    unfold MosaicPiece.Separate at hsep
    rw [hpr, hqr] at hsep
    cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h2 <;>
      obtain ⟨rfl, rfl, rfl⟩ := h2 <;> simpa [MosaicRequest.address] using hsep
  omega

/-- The chart with the same requests and no blocks: entry `(n,0)` of its nuisance part is the entry of the terminal number `n`. -/
def bare (c : FiniteChartCode) : FiniteChartCode := { c with groups := [] }

/-- The path of the entry of the terminal number `n`. -/
def read (c : FiniteChartCode) (n : ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : S12.SidePath :=
  P967.cutPath (bare c) z.1 P z.2 none (Nat.pair n 0) []

theorem read_measurable (c : FiniteChartCode) (n : ℕ) (P : ℝ) : Measurable (read c n P) := by
  have h1 : Measurable fun z : PalmSample × MosaicMarks =>
      (finiteChartCut (bare c) z.1 P z.2).2.2 none (Nat.pair n 0) [] :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      (measurable_snd.comp (measurable_snd.comp (P967.cut_borel (bare c) P)))))
  exact P967.nodePath_continuous.measurable.comp h1

/-- The path of an entry. -/
def entryPath (x : PalmSample) (P : ℝ) (d : Option (FanCaller (ST1.representative x.2.1.1.1))) : S12.SidePath :=
  P967.nodePath ((d.map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary [])

theorem cut_entry (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (o i) :
    P967.cutPath c x P m o i [] = entryPath x P (cutEntry c x P m o i) := rfl

theorem entryPath_some (x : PalmSample) (P : ℝ) (d) : entryPath x P (some d) = callerPath x.2.1 d P := rfl

theorem read_eq {c : FiniteChartCode} {n : ℕ} {a t} (hr : (mosaicRequests c.key.requests)[n]? = some (.terminal a t))
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    read c n P (x, m) = entryPath x P (terminalEntry x (readMosaicPiece x P (mosaicRequests c.key.requests) m n (.terminal a t))) := by
  unfold read
  rw [cut_entry]
  congr 1
  have hp : (finiteMosaicPieces x P (bare c).key.requests m)[n]? =
      some (readMosaicPiece x P (mosaicRequests c.key.requests) m n (.terminal a t)) := P1159.piece_at hr
  have hq : (readMosaicPiece x P (mosaicRequests c.key.requests) m n (.terminal a t)).request = .terminal a t :=
    P562.readMosaicPiece_request ..
  change nuisanceEntry (bare c) x P m (Nat.pair n 0) = _
  unfold nuisanceEntry
  simp only [Nat.unpair_pair, hp]
  simp [bare, hq]

variable {q : PrimaryData Unit} {m : MosaicMarks}

/-- **The entry of a stopped terminal converges.** -/
theorem read_tendsto {c : FiniteChartCode} (g : P966.Fine q () m) (hR : ∀ j, c.Realized (q.finite j ()) (q.scale j) m)
    {n : ℕ} {b t} (hr : (mosaicRequests c.key.requests)[n]? = some (.terminal b t)) (h0 : t ≠ .start) :
    ∃ y, Tendsto (fun j => read c n (q.scale j) (q.finite j (), m)) atTop (𝓝 y) := by
  have hc : P966.Adm q () m c.key.requests := P966.adm_of c hR
  have g0 := P966.base_of g.good
  have hV : ∀ j, (readMosaicPiece (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m n (.terminal b t)).Valid
      (q.scale j) (mosaicRequests c.key.requests) m := fun j => (hR j).1.2.1 _ (P1311.piece_mem hr)
  have hS : ∀ j, (mosaicState (q.finite j ()) b
      (requestStep (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m b t)).isSome := fun j => (hV j).2.1
  have hT : ∀ j, ValidTime (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m b t := fun j => (hV j).2.2.2.1
  have hL : ∀ j, 0 < requestStep (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m b t :=
    fun j => (hV j).2.2.2.2 h0
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g0 b (.of_forall fun j => P1311.state_caller (hS j))
  obtain ⟨s, hs⟩ : ∃ s, P966.StartAt q () a v
      (fun j => requestStep (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m b t) s := by
    cases t with
    | mark lo hi k =>
      obtain ⟨s, h1, h2⟩ := P966.time_flat (h := c.key.requests) (b := b) g hv _ (.inr ⟨lo, hi, k, rfl⟩) (hT 0).1
      exact ⟨s, .inl ⟨h1, h2⟩⟩
    | start => exact absurd rfl h0
    | stop => exact absurd rfl (hT 0).2.1
    | beforeJump i => exact absurd rfl (terminal_ends (hR 0).1 hr i)
    | afterJump i =>
      obtain ⟨I, τ, -, h1, h2, h3⟩ := P1374.designated_limit g0 hv hf (P966.positive_of hc)
        (.of_forall fun j => (hT j).2.2 i (.inr rfl))
      refine ⟨τ, .inr ⟨h1, P966.At.congr h2 ?_, ?_⟩⟩ <;> filter_upwards [h3] with j hj <;> simp [requestStep, hj]
  -- a later time without a jump
  obtain ⟨t', ht, hst⟩ : ∃ t' : ℝ≥0, G (path v) t' = 0 ∧ s ≤ t' := by
    have hS : ((fun t : ℝ≥0 => (t : ℝ)) '' {t | G (path v) t ≠ 0}).Countable := (P1291.jump_times (path v)).image _
    obtain ⟨r, hr1, hr2⟩ := (hS.dense_compl ℝ).exists_mem_open isOpen_Ioi ⟨(s : ℝ) + 1, lt_add_one (s : ℝ)⟩
    have hr0 : 0 ≤ r := s.coe_nonneg.trans (le_of_lt hr2)
    exact ⟨⟨r, hr0⟩, not_not.1 fun hn => hr1 ⟨⟨r, hr0⟩, hn, rfl⟩, le_of_lt hr2⟩
  let z : ℕ → S12.SidePath := fun j =>
    ((finiteCaller (q.finite j ()) a).map fun d => callerPath (q.finite j ()).2.1 d (q.scale j)).getD (path v)
  have hcall := call_ev g0 hv
  refine ⟨_, tail_tendsto (z := z) (x := path v) (s := s)
    (A := fun j => requestStep (q.finite j ()) (q.scale j) (mosaicRequests c.key.requests) m b t * P163.clockMesh (q.scale j))
    (fun ε hε K => ?_) ?_⟩
  · filter_upwards [P966.pinned g0 hv hs (.inl ⟨ht, fun j => rfl⟩) hst hε K, hcall] with j h1 ⟨d, hd⟩
    obtain ⟨l, l1, l2, l3, -⟩ := h1 d hd
    exact ⟨l, l1, fun u hu => by simpa [z, hd] using l2 u hu, l3⟩
  · filter_upwards [hcall, hf, g0.scale.eventually_gt_atTop 1] with j ⟨d, hd⟩ h2 hP u
    obtain ⟨e, h3, h4⟩ := terminal_path (i := n) hP (h2.trans hd) (hL j) (hS j)
    rw [read_eq hr, h3, entryPath_some, h4]
    simp [z, hd]

/-- **`P967.Gap6`: the roots of the stopped terminals are tight.** -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P967.Gap6 := by
  intro Ω _ p hp c bound o i η hη
  set L := (mosaicRequests c.key.requests).length
  have hθ : 0 < η / (L + 1) := ENNReal.div_pos hη.ne' (by finiteness)
  have key : ∀ n, ∃ K : Set S12.SidePath, IsCompact K ∧
      ∀ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) → t ≠ .start →
        ∀ j, finiteChartMeasure p c bound j {z | read c n (p.scale j) (p.finite j z.1, z.2) ∉ K} ≤ η / (L + 1) := by
    intro n
    by_cases h : ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
    · obtain ⟨b, t, hr, ht⟩ := h
      obtain ⟨K, hK, hj⟩ := P966.ot_limit h1 h3 hp c bound (read c n) (read_measurable c n)
        (fun q m g hR => read_tendsto g hR hr ht) _ hθ
      exact ⟨K, hK, fun _ _ _ _ => hj⟩
    · exact ⟨∅, isCompact_empty, fun b t hr ht => absurd ⟨b, t, hr, ht⟩ h⟩
  choose K hK hj using key
  let B : Finset ℕ := (Finset.range L).filter fun n =>
    ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
  refine ⟨{P967.restPath} ∪ ⋃ n ∈ B, K n, isCompact_singleton.union (B.isCompact_biUnion fun n _ => hK n),
    .of_forall fun j => ?_⟩
  refine (measure_mono (t := ⋃ n ∈ B, {z | read c n (p.scale j) (p.finite j z.1, z.2) ∉ K n}) fun z hz => ?_).trans
    ((measure_biUnion_finset_le B _).trans ((Finset.sum_le_sum fun n hn => ?_).trans (b := ∑ _n ∈ B, η / (L + 1)) ?_))
  · simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, not_or, mem_iUnion, not_exists] at hz
    obtain ⟨hz1, hz2⟩ := hz
    split_ifs at hz1 hz2 with hs
    · obtain ⟨w, hw, ⟨b, t, hwr⟩, hl, he⟩ := hs
      obtain ⟨⟨r, n⟩, hrn, rfl⟩ := List.mem_map.1 hw
      have hr : (mosaicRequests c.key.requests)[n]? = some r := List.mem_zipIdx_iff_getElem?.1 hrn
      rw [P562.readMosaicPiece_request] at hwr
      subst hwr
      have ht : t ≠ .start := by rintro rfl; exact hl rfl
      have hB : n ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, b, t, hr, ht⟩
      refine mem_iUnion₂.2 ⟨n, hB, ?_⟩
      have := hz2 n hB
      rw [cut_entry, he] at this
      change read c n _ _ ∉ K n
      rw [read_eq hr]
      exact this
    · exact absurd rfl hz1
  · obtain ⟨-, b, t, hr, ht⟩ := Finset.mem_filter.1 hn
    exact hj n b t hr ht j
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hB : (B.card : ℝ≥0∞) ≤ L + 1 := by
      have : B.card ≤ L := (Finset.card_filter_le _ _).trans (Finset.card_range L).le
      exact (Nat.cast_le.2 this).trans le_self_add
    exact (mul_le_mul_left hB _).trans (ENNReal.mul_div_cancel (by positivity) (by finiteness)).le

end CriticalFK.P1666
#print axioms CriticalFK.P1666.Gap6_of
