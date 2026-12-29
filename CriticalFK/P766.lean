import CriticalFK.P766Read
import CriticalFK.P469Plan
import CriticalFK.P472Split

/-! P766: the boundary piece of P469 for the proposed reading of the length path, and
`S44.Q15_lengths` for this reading from `P469.Gap1` and `P469.Gap2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766
open S44 P469

/-! ## One sample -/

theorem cell_of_lens {s : Side} {x : Duo} {σ : List ℕ} (hG : CellsPresent x)
    (hσ : σ ≠ []) {p : ℝ × (ℝ × ℝ)} (hp : nestLens s x σ = some p) : (cell s x σ).isSome := by
  refine hG s σ hσ ?_
  cases hb : bead s x σ with
  | none => simp [nestLens, hσ, hb] at hp
  | some v => rfl

/-- `P469.matchedJumps_of_nest` with `CellsPresent` for `GoodNode` (this was the plan for `P469.Gap5`). -/
theorem matched {d : S05.MarkedD} {b : S07.CriticalBranch} {x : Duo}
    (hC : (∀ s σ, (cell s x σ).isSome → ∃! j, IsChildOf d b s x σ j) ∧
      ∀ j, (b.exploration.offspring j).isSome → ∃! p : Side × List ℕ, IsChildOf d b p.1 x p.2 j)
    (hN : ∀ s, S42.Fills (nestLens s x) ∧ S42.Shrinks (nestLens s x) ∧
      S42.Traces (nestLens s x) (S42.trunkPath (S07.branchPath b) (side7 s)))
    (hG : CellsPresent x)
    (hL : ∀ s σ j ch, IsChildOf d b s x σ j → b.exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * foundAt (nestLens s x) σ ∧
      ch.perimeter = (cellLens s (nestLens s x) σ).1 + (cellLens s (nestLens s x) σ).2)
    (hlife : ∀ s, (S07.branchPath b).1 = ENNReal.ofReal (2 / Real.pi * (trunkLen s x).toReal))
    (hreg : S07.CornerRegular (S07.branchPath b)) : S07.MatchedJumps b := by
  constructor
  · intro j ch hch
    obtain ⟨⟨s, σ⟩, hs, -⟩ := hC.2 j (by simp [hch])
    obtain ⟨ht, hp⟩ := hL s σ j ch hs hch
    exact ⟨side7 s, child_is_jump hs hch (hN s).1 (hN s).2.2 hreg ht hp⟩
  · rintro ⟨t, a⟩ hj
    let s := ofSide7 a
    have hs : side7 s = a := by cases a <;> rfl
    have h0 : nestLens s x [] = some (0, ((S41.len 2 s x.1).toReal, (trunkLen s x).toReal)) := by
      simp only [nestLens, ite_true]
    obtain ⟨σ, p, hσ, hp, ht⟩ := corner_jump_is_discovery h0 (hN s).1 (hN s).2.1
      (hN s).2.2 (hlife s) (hs ▸ hj)
    obtain ⟨j, hc, -⟩ := hC.1 s σ (cell_of_lens hG hσ hp)
    have hc' := hc
    obtain ⟨v, ch, hv, hch, -, -⟩ := hc'
    have htime : ch.time = t := NNReal.coe_injective ((hL s σ j ch hc hch).1.trans ht)
    have hside : ch.side = S07.toBool a := by
      rw [child_side hc hch, ← toBool_side7 s, hs]
    refine ⟨j, ⟨ch, hch, htime, hside⟩, ?_⟩
    rintro k ⟨ch', hk, hkt, hks⟩
    exact child_time_side_injective hC (fun s => (hN s).1) (fun s => (hN s).2.2)
      (fun s σ j ch hc hch => (hL s σ j ch hc hch).1) hk hch (hkt.trans htime.symm) (hks.trans hside.symm)

theorem root_lens {x : Duo} {v : S07.CornerPath} (h : FitsNests (duoNests x) v) (s : Side) :
    v.1 = ENNReal.ofReal (2 / Real.pi * (trunkLen s x).toReal) := by
  obtain ⟨a, T, h0, _, _, _, ht, _⟩ := h
  have k : ∀ s : S07.Side, (trunkLen (ofSide7 s) x).toReal = T := fun s =>
    congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Option.some.inj
      ((show duoNests x s [] = some (0, ((S41.len 2 (ofSide7 s) x.1).toReal,
        (trunkLen (ofSide7 s) x).toReal)) from rfl).symm.trans (h0 s)))
  rw [ht]
  cases s
  exacts [by rw [← k .right]; rfl, by rw [← k .left]; rfl]

theorem fits_side {x : Duo} {v : S07.CornerPath} (h : FitsNests (duoNests x) v) (s : Side) :
    S42.Fills (nestLens s x) ∧ S42.Shrinks (nestLens s x) ∧ S42.Traces (nestLens s x) (S42.trunkPath v (side7 s)) := by
  obtain ⟨_, _, _, h1, h2, h3, _, _⟩ := h
  have := And.intro (h1 (side7 s)) (And.intro (h2 (side7 s)) (h3 (side7 s)))
  simpa only [duoNests, ofSide7_side7] using this

/-- Times and perimeters of the children, from the bank clock. -/
theorem child_read {c : ℝ} {w : DiskInput} {v : S07.CornerPath} (hb : BirthData c w v)
    (hclock : ∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r = bankParameter (duoOf c w) (signedSample c w).2 r) :
    ∀ s σ j ch, IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j →
      (branchInField w.1 c w.2).exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * foundAt (nestLens s (duoOf c w)) σ ∧
      ch.perimeter = (cellLens s (nestLens s (duoOf c w)) σ).1 + (cellLens s (nestLens s (duoOf c w)) σ).2 := by
  intro s σ j ch hj hch
  obtain ⟨raw, hr, ht, hp⟩ := hb.2.2 s σ j ch hj hch
  refine ⟨?_, hp⟩
  change (S05.rawCut 2 w.1 (signedSample c w).2 j).map _ = some ch at hch
  rw [hr, Option.map_some] at hch
  have e : ch.time = (S05.quantumClock 2 w.1 (signedSample c w).2 raw.time).toNNReal :=
    congrArg S05.PinchDisk.time (Option.some.inj hch).symm
  rw [e, hclock, Real.toNNReal_coe]
  exact ht

/-- **The proposed length path is the path of the nested lengths**, on one sample. -/
theorem sample_path {c : ℝ} {w : DiskInput} {v : S07.CornerPath}
    (hC : (∀ s σ, (cell s (duoOf c w) σ).isSome → ∃! j, IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j) ∧
      ∀ j, ((branchInField w.1 c w.2).exploration.offspring j).isSome →
        ∃! p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j)
    (hG : CellsPresent (duoOf c w)) (hf : FitsNests (duoNests (duoOf c w)) v) (hreg : S07.CornerRegular v)
    (hb : BirthData c w v) (hR : P229.PathRecovery v) (h0 : v.2.val 0 = ownSplit w.1)
    (hclock : ∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r = bankParameter (duoOf c w) (signedSample c w).2 r)
    (hdur : S05.duration 2 w.1 (signedSample c w).2 = v.1) :
    jumpReadout 2 w.1 (signedSample c w).2 = v.2 :=
  jumpReadout_eq hdur h0 hreg.2.2.2.2.2.1 hR
    (matched (d := w.1) (b := withPath (branchInField w.1 c w.2) v) hC (fits_side hf) hG
      (child_read hb hclock) (root_lens hf) hreg)

/-! ## The repaired piece -/

/-- **`P469.Gap3` for the proposed reading.** The birth data of `P469.Gap1` are a premise: the reading uses the cut disks. -/
def Gap3R : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair → Q15_children →
  ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
    ∀ v : S07.CornerPath, FitsNests (duoNests (duoOf c w)) v →
      S07.CornerRegular v → BirthData c w v →
      (∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r =
        bankParameter (duoOf c w) (signedSample c w).2 r) →
      S05.duration 2 w.1 (signedSample c w).2 = v.1 →
      jumpReadout 2 w.1 (signedSample c w).2 = v.2

theorem corner_start {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, P229.PathRecovery v ∧ v.2.val 0 = z := by
  have h := P229.mix_recovery P149.L5_1_of (m := Measure.dirac ()) (z := fun _ => z) measurable_const
    (ae_of_all _ fun _ => hz)
  rw [Measure.bind_const, measure_univ, one_smul] at h
  filter_upwards [h, (P229.cornerLaw_spec hz).2.2.1] with v a b using ⟨a, b.1⟩

theorem input_split {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c, ownSplit w.1 = z :=
  Measure.quasiMeasurePreserving_fst.ae ((P472.J_split hz).mono fun _ h => h.2)

theorem Gap3R_of : Gap3R := by
  intro hL hB hF hScale h12 hC c s hs
  filter_upwards [hC c s hs, cells_present_forSplits hL hB hF h12 hScale c s hs,
    decoded_law_forSplits hL hB hF h12 hScale c s hs, ae_restrict_mem measurableSet_Ioo] with u hc hcell hd hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hp := corner_start hz
  rw [← hd.2.1] at hp
  filter_upwards [hc, hcell, hd.2.2, ae_of_ae_map hd.1 hp, input_split hz c] with w hc hcell hw hp h0
  intro v hf hreg hb hclock hdur
  rw [decodeNests_eq hf] at hp
  exact sample_path hc hcell hf hreg hb hp.1 (hp.2.trans h0.symm) hclock hdur

/-! ## `Q15_lengths` for the proposed reading, without a third piece -/

/-- The path of a sample in the proposed reading. -/
def jumpPath (c : ℝ) (w : DiskInput) : S07.CornerPath :=
  (S05.duration 2 w.1 (signedSample c w).2, jumpReadout 2 w.1 (signedSample c w).2)

/-- `S44.Q15_lengths` with `jumpReadout` for `lengthReadout`. -/
def JumpLengths : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
  let x := duoOf c w; let b := branchInField w.1 c w.2
  (jumpPath c w).1 = ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal) ∧
  (∀ s, S42.Fills (nestLens s x) ∧ S42.Shrinks (nestLens s x) ∧ S42.Traces (nestLens s x) (S42.trunkPath (jumpPath c w) (side7 s))) ∧
  ∀ s σ j ch, IsChildOf w.1 b s x σ j → b.exploration.offspring j = some ch →
    (ch.time : ℝ) = 2 / Real.pi * foundAt (nestLens s x) σ ∧
    ch.perimeter = (cellLens s (nestLens s x) σ).1 + (cellLens s (nestLens s x) σ).2

theorem JumpLengths_plan (h1 : Gap1) (h2 : Gap2) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) : JumpLengths := by
  intro c s hs
  filter_upwards [decoded_law_forSplits hL hB hF h12 hScale c s hs, h1 hL hB hF hScale h12 hC hR c s hs,
    Gap3R_of hL hB hF hScale h12 hC c s hs, ae_restrict_mem measurableSet_Ioo] with u hd hb hr hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hc := P229.corner_clock hz
  have hreg := (P149.L5_1_of.2 _ hz).2.1
  rw [← hd.2.1] at hc hreg
  filter_upwards [hd.2.2, hb, hr, ae_of_ae_map hd.1 hc, ae_of_ae_map hd.1 hreg] with w hf hb hr hc hreg
  have hbd := hb _ hf hreg
  have hclock : ∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r =
      bankParameter (duoOf c w) (signedSample c w).2 r := h2 _ _ _ _ hbd.1 hc
  have hdur : S05.duration 2 w.1 (signedSample c w).2 = (decodeNests (duoNests (duoOf c w))).1 := by
    rw [← hbd.2.1]
    exact iSup_congr fun r => by rw [hclock r, ENNReal.ofReal_coe_nnreal]
  have he : jumpPath c w = decodeNests (duoNests (duoOf c w)) := Prod.ext hdur (hr _ hf hreg hbd hclock hdur)
  dsimp only
  rw [he]
  exact ⟨root_lens hf .left, fits_side hf, child_read hbd hclock⟩

/-- After the change of the definition the only equation which is needed. (An auxiliary theorem: the equation is no named step.) -/
theorem Q15_lengths_of_reading (lengthReadout_two : ∀ (d : S05.MarkedD) (g : S05.Geometry), S05.lengthReadout 2 d g = jumpReadout 2 d g)
    (h : JumpLengths) : Q15_lengths := by
  intro c s hs
  filter_upwards [h c s hs] with u hu
  filter_upwards [hu] with w hw
  have he : S07.branchPath (branchInField w.1 c w.2) = jumpPath c w := Prod.ext rfl (lengthReadout_two _ _)
  dsimp only at hw ⊢
  rw [he]
  exact hw

end CriticalFK.P766

#print axioms CriticalFK.P766.Gap3R_of
#print axioms CriticalFK.P766.JumpLengths_plan
#print axioms CriticalFK.P766.Q15_lengths_of_reading
