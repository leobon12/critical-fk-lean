import CriticalFK.P1785Old
import CriticalFK.P1289Readers

/-! P1785: entries of a block have positive perimeter from some size on; the root of an entry which continues a list is
`Old` for almost every limit record. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S03 S08 S48 I01 P656 P1153 P1291 P559

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {b : Fin c.blocks}

/-- A terminal has positive perimeter: clause of `PiecesDisjoint`. -/
theorem terminal_pos {x : PalmSample} {P : ℝ} (hr : c.Realized x P m) (r : Fin (compiledLayout c b).terminals.length) :
    0 < ((actualBlockAtom c b x P m).2 r).1 := by
  obtain ⟨-, h1⟩ := P1118.terminal_group hr (P1118.layout_terminal (List.getElem_mem r.isLt))
  change 0 < ((((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
    (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩).1
  unfold retainedTerminal at h1
  cases h3 : (mosaicRequests c.key.requests)[(compiledLayout c b).terminals[r.val]]? with
  | none => rw [h3] at h1; cases h1
  | some q =>
    rw [h3] at h1
    cases q <;> try cases h1
    rename_i n t
    have h5 : (finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]? = some
        (readMosaicPiece x P (mosaicRequests c.key.requests) m (compiledLayout c b).terminals[r.val] (.terminal n t)) := by
      simp [finiteMosaicPieces, List.getElem?_zipIdx, h3]
    obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := hr.1
    obtain ⟨z, hz, hpos⟩ := hdis.2.1 _ (List.mem_of_getElem? h5) n t (P873.read_request ..)
    rw [h5, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz]
    simp only [Option.map_some, Option.getD_some]
    split_ifs
    · exact hpos
    · exact (rerootAt_per z.disk _).symm ▸ hpos

theorem disk_pos (g : P1311.Good p ω) (hd : Dense p ω) (hN : Neutral p ω m)
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : ℕ) : ∀ᶠ j in atTop,
      ¬ (blockDisks (actualBlockAtom c b (p.finite j ω) (p.scale j) m)).length ≤ i →
      0 < (blockDiskAt (actualBlockAtom c b (p.finite j ω) (p.scale j) m) i).1.1 := by
  obtain ⟨η, hη, h⟩ := rank_big (b := b) g hd hN (hr.mono fun j hj => hj.1.2.1) i
  filter_upwards [h, hr, g.scale.eventually_gt_atTop 0] with j h hr hP hi
  have h := h (not_le.1 hi)
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr]; exact terminal_pos hr r
  · have := h (by rw [hrr])
    exact_mod_cast (mul_pos hη hP).trans_le this

/-- What holds at almost every sample of a stable chart. -/
structure Fine (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Prop where
  bit : ∀ j, (p.finite j z.1).2.2.2 = false
  good : P1311.Good p z.1
  dense : Dense p z.1
  neutral : Neutral p z.1 z.2
  typ : P1697.Typ p z.1
  falling : Falling p z.1
  real : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2

theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (bound : ℕ) : ∀ᵐ z ∂limitChartMeasure p c bound, Fine p c z := by
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbit : ∀ᵐ ω ∂p.law, ∀ j, (p.finite j ω).2.2.2 = false := ae_all_iff.2 fun j => by
    have h := P1311.start_bit (p.scale j)
    rw [← (hp.1.2.1 j).2.2] at h
    exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h
  have hgood := P1311.good_ae hp ((P872.mesh_of_marked hp).mono fun ω h => h.2.2.2.2) (P1311.limitCutoffs_of h1 h3 _ p hp)
  have X := P964.ext_raw h1 h3 hp
  have h : ∀ᵐ ω ∂p.law, (∀ j, (p.finite j ω).2.2.2 = false) ∧ P1311.Good p ω ∧ Dense p ω ∧ P1697.Typ p ω ∧ Falling p ω := by
    filter_upwards [hbit, hgood, limit_nodes h1 h3 hp, P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X, falling_ae h1 h3 hp]
      with ω a1 a2 a3 a4 a5 a6 a7 using ⟨a1, a2, a3.2, ⟨a4, a5, a6⟩, a7⟩
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.2.1 j).2.1
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h), ae_restrict_of_ae (neutral_ae hp),
    ae_restrict_mem (stable_measurable p hms c bound)] with z ⟨a1, a2, a3, a4, a5⟩ hN hS
  exact ⟨a1, a2, a3, hN, a4, a5, (show ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j from hS).mono fun j hj => hj.2⟩

/-- The closed conditions, on the joint record of a chart. -/
def OldC (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (ε : ℝ) (N : ℕ) : Set (BlockJoint c) :=
  {y | (y.2.2.2.1 (some b) i).1 = true} ∪
    {y | Approx (term c b i) ε N (y.2.2.2.1 (some b) i, per (y.2.1 b).2 i, y.2.2.2.2 (some b) i)}

theorem isClosed_oldC (i : ℕ) (ε : ℝ) (N : ℕ) : IsClosed (OldC c b i ε N) := by
  refine IsClosed.union ?_ ((isClosed_approx _ ε N).preimage ?_)
  · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    exact (isClosed_discrete {true}).preimage h
  · unfold per; fun_prop

theorem finite_old {z : Ω × MosaicMarks} (H : Fine p c z) (F : LocalReaders) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ᶠ j in atTop, finiteJointAt p F c j z ∈ OldC c b i ε N := by
  obtain ⟨n, hn⟩ := entries_pass (b := b) H.good (passes H.typ H.good H.falling hε) H.dense H.neutral H.bit H.real i
  refine ⟨2 * n + 1, ?_⟩
  have hsc := H.good.scale
  have e1 : ∀ᶠ j in atTop, 1 / p.scale j ≤ ε :=
    (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsc).eventually_lt_const hε).mono fun _ h => h.le
  have e2 : ∀ᶠ j in atTop, 2 ≤ ((n : ℝ) + 1)⁻¹ * F05.peelingTime (p.scale j) := by
    filter_upwards [(T_atTop hsc).eventually_ge_atTop (2 * ((n : ℝ) + 1))] with j hj
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hj
  filter_upwards [hn, e1, e2, disk_pos (b := b) H.good H.dense H.neutral H.real i, H.real, hsc.eventually_gt_atTop 1]
    with j hn e1 e2 hpos hr hP
  cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
  | true => exact .inl hmode
  | false =>
    right
    obtain ⟨d, hd, hf⟩ := P1295.mode_entry p F c b j i z hmode
    have hd' : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d := hd
    have hI := entry_inherited (H.bit j) hr hd' hf
    obtain ⟨a1, a2, a3⟩ := hn d hd' hf
    have hp : 0 < d.disk.filling.1 := by
      rw [← hI.filling]
      refine hpos fun hi => ?_
      unfold blockEntry at hd'
      rw [ite_eq_left hi] at hd'; cases hd'
    have key := finite_approx hP hd' hf hI hp e1 e2 (a1 hP) a2 a3
    have h1 : (finiteJointAt p F c j z).2.2.2.1 (some b) i =
        signedMode (cutSign c (p.finite j z.1) (p.scale j) z.2 (some b) i) (callerMode (p.finite j z.1).2.1 d) := by
      show signedMode _ (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map (callerMode (p.finite j z.1).2.1)).getD freshMode) = _
      rw [hd']; rfl
    have h2 : (finiteJointAt p F c j z).2.2.2.2 (some b) i =
        callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
      have := P1295.finite_continuation p F c b j i z
      rw [hd] at this
      exact this
    have h3 : per ((finiteJointAt p F c j z).2.1 b).2 i = (d.disk.filling.1 : ℝ) / p.scale j := by
      show ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) / p.scale j = _
      rw [hI.filling]
    show Approx _ _ _ (_, _, _)
    rw [h1, h2, h3]
    exact key

/-- **Entries which continue a list.** -/
theorem old_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (i : ℕ) :
    ∀ᵐ z ∂allChartMeasure p c, ((L.cut c z).2.1 (some b) i).1 = false →
      Old (term c b i) i (L.actual c b z).2 ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) := by
  have hpos := positivity_of c b i hp hm (firmEntries_of h1 h3 hp.1 F c b i)
  have hall : ∀ k : ℕ, ∀ᵐ z ∂allChartMeasure p c, ∃ N, limitJointAt p L c z ∈ OldC c b i (1 / ((k : ℝ) + 1)) N := fun k =>
    closed_limit hp hm (fun N => isClosed_oldC i _ N)
      (fun N N' h y hy => hy.imp_right fun hy => Approx.mono h hy)
      fun bound => (fine_ae h1 h3 hp.1 c bound).mono fun z hz => finite_old hz F i (by positivity)
  filter_upwards [ae_all_iff.2 hall, hpos, share_ae hp hm (finiteAgreement_of c b i p F hp.1) hpos] with z a1 a2 a3 hmode
  refine old_of_approx (fun ε hε => ?_) (a2 hmode) fun r h1 h2 _ h4 => a3 hmode _ r h1 h2 h4
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := a1 k
  refine ⟨N, Approx.weaken hk.le (hN.resolve_left fun h => ?_)⟩
  have h : ((L.cut c z).2.1 (some b) i).1 = true := h
  rw [hmode] at h; cases h

end CriticalFK.P1785
