import CriticalFK.P2145Child
import CriticalFK.P1548Plan

/-! P2145: `P1548.Gap11`, one Borel set of the good and nice charts. `Good` is read by `P1548.shared_reading`; `Airy` and `Round` are countable conditions on the places of closed sets (`airy_iff`, `sub_iff`),
which are Borel functions of input and marks (`P2145Child.lean`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2145
open I01
open P591 (placesOf)
open P598 (Marked Good)
open P1548 (Tidy Airy Round Nice behind)

/-! ### Closed sets and their places -/

theorem places_true {A : Set ST1.Sphere} {l : ℕ} : placesOf A l = true ↔ (A ∩ ballUnion l).Nonempty := by simp [placesOf]

/-- A point outside of a closed set has a union of balls which misses the set. -/
theorem ball_off {B : Set ST1.Sphere} (hB : IsClosed B) {z : ST1.Sphere} (hz : z ∉ B) : ∃ l, z ∈ ballUnion l ∧ ¬ (B ∩ ballUnion l).Nonempty := by
  obtain ⟨l, h1, h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hB.isOpen_compl (singleton_subset_iff.2 hz)
  exact ⟨l, h1 rfl, fun ⟨w, hw, hl⟩ => h2 hl hw⟩

/-- Inclusion in a closed set, read from the places. -/
theorem sub_iff {A B : Set ST1.Sphere} (hB : IsClosed B) : A ⊆ B ↔ ∀ l, placesOf A l = true → placesOf B l = true := by
  simp only [places_true]
  refine ⟨fun h l hl => hl.mono (inter_subset_inter_left _ h), fun h z hz => by_contra fun hn => ?_⟩
  obtain ⟨l, h1, h2⟩ := ball_off hB hn
  exact h2 (h l ⟨z, hz, h1⟩)

/-- A has a point which the sets P k, for the k in J with Q k, leave free. -/
theorem free_iff {A : Set ST1.Sphere} {P : ℕ → Set ST1.Sphere} (hP : ∀ k, IsClosed (P k)) (J : List ℕ) (Q : ℕ → Prop) :
    (∃ y ∈ A, ∀ k ∈ J, Q k → y ∉ P k) ↔ ∃ l, placesOf A l = true ∧ ∀ k ∈ J, Q k → ¬ placesOf (P k) l = true := by
  simp only [places_true]
  constructor
  · rintro ⟨y, hy, h⟩
    have hc : IsClosed (⋃ k ∈ {k | k ∈ J ∧ Q k}, P k) := ((List.finite_toSet J).subset fun k hk => hk.1).isClosed_biUnion fun k _ => hP k
    obtain ⟨l, h1, h2⟩ := ball_off hc (z := y) (by simp only [mem_iUnion, not_exists]; exact fun k hk => h k hk.1 hk.2)
    exact ⟨l, ⟨y, hy, h1⟩, fun k hk hq hn => h2 (hn.mono (inter_subset_inter_left _ (subset_biUnion_of_mem (u := P) (show k ∈ {k | k ∈ J ∧ Q k} from ⟨hk, hq⟩))))⟩
  · rintro ⟨l, ⟨y, hy, h1⟩, h⟩
    exact ⟨y, hy, fun k hk hq hn => h k hk hq ⟨y, hn, h1⟩⟩

/-! ### Nice, read from places -/

/-- `Airy`, from the places w of the pieces and b of the disks behind the rings. -/
def AiryRead (h : ℕ) (J : List ℕ) (w b : ℕ → ℕ → Bool) : Prop :=
  ∀ i, (∃ q, (mosaicRequests h)[i]? = some q ∧ q.isChunk = true ∧ i ∉ J) → ∃ l, w i l = true ∧ ∀ k, k ∈ J → (∀ l, w k l = true → b i l = true) → ¬ w k l = true

/-- `Round`, from the places of the pieces. -/
def RoundRead (K : Set ℂ) (h : ℕ) (J : List ℕ) (w : ℕ → ℕ → Bool) : Prop :=
  ∃ n, pt '' K ⊆ ballUnion n ∧ ∀ i, i ∈ J ↔ i < (mosaicRequests h).length ∧ w i n = true

theorem bit_measurable {V : Type*} [MeasurableSpace V] {w : V → ℕ → ℕ → Bool} (hw : Measurable w) (i l : ℕ) : Measurable fun v => w v i l = true :=
  measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hw)) measurable_const)

theorem airyRead_measurable {V : Type*} [MeasurableSpace V] {w b : V → ℕ → ℕ → Bool} (hw : Measurable w) (hb : Measurable b) (h : ℕ) (J : List ℕ) :
    Measurable fun v => AiryRead h J (w v) (b v) :=
  .forall fun i => measurable_const.imp <| .exists fun l => (bit_measurable hw i l).and <| .forall fun k => measurable_const.imp <|
    (Measurable.forall fun l => (bit_measurable hw k l).imp (bit_measurable hb i l)).imp (bit_measurable hw k l).not

theorem roundRead_measurable {V : Type*} [MeasurableSpace V] {w : V → ℕ → ℕ → Bool} (hw : Measurable w) (K : Set ℂ) (h : ℕ) (J : List ℕ) :
    Measurable fun v => RoundRead K h J (w v) :=
  .exists fun n => measurable_const.and <| .forall fun i => measurable_const.iff (measurable_const.and (bit_measurable hw i n))

section Surface
variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω)

theorem piece_closed (h : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : IsClosed (P1995.pieceAt y h z i) := P591.upperLimit_closed _

theorem behind_closed (h : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : IsClosed (behind y h z i) := by
  unfold P1548.behind
  split <;> exact P591.upperLimit_closed _

theorem airy_iff (h : ℕ) (J : List ℕ) (z : Ω × MosaicMarks) {w b : ℕ → ℕ → Bool} (hw : ∀ i, placesOf (P1995.pieceAt y h z i) = w i)
    (hb : ∀ i q, (mosaicRequests h)[i]? = some q → q.isChunk = true → placesOf (behind y h z i) = b i) : Airy y h J z ↔ AiryRead h J w b := by
  unfold P1548.Airy AiryRead
  refine forall_congr' fun i => ?_
  have key : ∀ q, (mosaicRequests h)[i]? = some q → q.isChunk = true →
      ((∃ y' ∈ P1995.pieceAt y h z i, ∀ k ∈ J, P1995.pieceAt y h z k ⊆ behind y h z i → y' ∉ P1995.pieceAt y h z k) ↔
        ∃ l, w i l = true ∧ ∀ k, k ∈ J → (∀ l, w k l = true → b i l = true) → ¬ w k l = true) := fun q h1 h2 => by
    rw [free_iff (piece_closed y h z) J fun k => P1995.pieceAt y h z k ⊆ behind y h z i]
    simp only [sub_iff (behind_closed y h z i), hw, hb i q h1 h2]
  exact ⟨fun H ⟨q, h1, h2, h3⟩ => (key q h1 h2).1 (H q h1 h2 h3), fun H q h1 h2 h3 => (key q h1 h2).2 (H ⟨q, h1, h2, h3⟩)⟩

theorem round_iff (K : Set ℂ) (h : ℕ) (J : List ℕ) (z : Ω × MosaicMarks) {w : ℕ → ℕ → Bool} (hw : ∀ i, placesOf (P1995.pieceAt y h z i) = w i) :
    Round y K h J z ↔ RoundRead K h J w := by
  simp only [P1548.Round, RoundRead, ← hw, places_true]

variable (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.S02.T1_1)
  (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)

include hT hF in
/-- Places of the disk behind a slice. -/
theorem behind_told {κ : SurfaceKind} (hy : IsSurface κ y) (c : FiniteChartCode) (i : ℕ) :
    ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧ ∀ q, (mosaicRequests c.key.requests)[i]? = some q → q.isChunk = true →
      ∀ᵐ z ∂allChartMeasure y.primary c, placesOf (behind y c.key.requests z i) = W (markedInput y z) := by
  by_cases hq : ∃ q, (mosaicRequests c.key.requests)[i]? = some q ∧ q.isChunk = true
  swap
  · exact ⟨fun _ _ => false, measurable_const, fun q h1 h2 => absurd ⟨q, h1, h2⟩ hq⟩
  obtain ⟨q, hi, hq⟩ := hq
  have H : Told y c fun z => behind y c.key.requests z i := by
    cases q <;> simp only [MosaicRequest.isChunk, reduceCtorEq] at hq
    case central t u =>
      have e : (fun z => behind y c.key.requests z i) = fun z => P1995.callerAt y z.1 [0] := by funext z; simp only [P1548.behind, hi]
      rw [e]; exact root_told hT hF hy c
    case face n ε =>
      have e : (fun z => behind y c.key.requests z i) = fun z => P1995.jumpAt y c.key.requests z i := by funext z; simp only [P1548.behind, hi]
      rw [e]; exact jump_told hT hF hy c hi (.inl rfl)
    case chunk n ε t u =>
      have e : (fun z => behind y c.key.requests z i) = fun z => P1995.jumpAt y c.key.requests z i := by funext z; simp only [P1548.behind, hi]
      rw [e]; exact jump_told hT hF hy c hi (.inr ⟨t, u, rfl⟩)
  obtain ⟨W, mW, hW⟩ := H
  exact ⟨W, mW, fun _ _ _ => hW⟩

include hT hF h1 hC h9 in
/-- **The nice charts with one code are read by one Borel set**, on the stable samples. -/
theorem nice_told {κ : SurfaceKind} (hy : IsSurface κ y) (K : Set ℂ) (e : LocalChartType) :
    ∃ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S ∧ ∀ᵐ z ∂allChartMeasure y.primary e.1, (Nice y K e z ↔ markedInput y z ∈ S) := by
  choose w mw hw using fun i => piece_told hT hF h1 hC h9 hy e.1 i
  choose b mb hb using fun i => behind_told y hT hF hy e.1 i
  have Mw : Measurable fun v i => w i v := measurable_pi_iff.2 mw
  have Mb : Measurable fun v i => b i v := measurable_pi_iff.2 mb
  refine ⟨{v | ∃ J, Tidy e.1 J ∧ AiryRead e.1.key.requests J (fun i => w i v) (fun i => b i v) ∧ RoundRead K e.1.key.requests J fun i => w i v}, ?_, ?_⟩
  · exact measurableSet_setOfPred.2 (.exists fun J => measurable_const.and ((airyRead_measurable Mw Mb _ J).and (roundRead_measurable Mw K _ J)))
  · have hb' : ∀ᵐ z ∂allChartMeasure y.primary e.1, ∀ i q, (mosaicRequests e.1.key.requests)[i]? = some q → q.isChunk = true →
        placesOf (behind y e.1.key.requests z i) = b i (markedInput y z) := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hq : ∃ q, (mosaicRequests e.1.key.requests)[i]? = some q ∧ q.isChunk = true
      · obtain ⟨q, h1, h2⟩ := hq
        exact (hb i q h1 h2).mono fun z hz _ _ _ => hz
      · exact .of_forall fun z q h1 h2 => absurd ⟨q, h1, h2⟩ hq
    filter_upwards [ae_all_iff.2 hw, hb'] with z e1 e2
    exact exists_congr fun J => and_congr_right fun _ => and_congr (airy_iff y _ J z e1 e2) (round_iff y K _ J z e1)

end Surface

/-- **`P1548.Gap11`.** -/
theorem Gap11_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) :
    CriticalFK.P1548.Gap11 := by
  intro Ω _ _ y hy K W hK _
  obtain ⟨G₀, f₀, mG, -, hR⟩ := P1548.shared_reading (P1468.Gap1_of hT hF) (P1469.Gap2_of hT hF) (P1470.Gap3_of hT hF) (P1471.Gap4_of hT hF) (P1472.Gap5_of hT hF h1 hC h9) (P1473.Gap6_of hT hF h1 h9)
    (K14.P599Gap8 hT hF h1 hC h9) P551.ChartCutBorel_of P551.BlockReadoutBorel_of hK (points W)
  choose S mS hS using fun e => nice_told y hT hF h1 hC h9 hy K e
  have mH : MeasurableSet {v : Marked | (v.1,v.2.2) ∈ S v.2.1} := by
    have h : MeasurableSet {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ S t.1} := by
      have e : {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ S t.1} = ⋃ q, {q} ×ˢ S q := by ext ⟨q,t⟩; simp
      rw [e]
      exact .iUnion fun q => (measurableSet_singleton q).prod (mS q)
    have hswap : Measurable fun v : Marked => (v.2.1,(v.1,v.2.2)) := by fun_prop
    exact hswap h
  refine ⟨G₀ ∩ {v | (v.1,v.2.2) ∈ S v.2.1}, mG.inter mH, fun e => ?_⟩
  filter_upwards [(hR Ω y hy e).1, ae_imp_of_ae_restrict (hS e)] with z e1 e2
  have e3 : Good .marks y K (points W) e z → (Nice y K e z ↔ markedInput y z ∈ S e) := fun hg => e2 (mem_iUnion.2 hg.1.2.1)
  constructor
  · rintro ⟨a1, a2⟩
    have hg := e1.1.2 a1
    exact ⟨hg, (e3 hg).2 a2⟩
  · rintro ⟨hg, hn⟩
    exact ⟨e1.1.1 hg, (e3 hg).1 hn⟩

end CriticalFK.P2145
#print axioms CriticalFK.P2145.Gap11_of
