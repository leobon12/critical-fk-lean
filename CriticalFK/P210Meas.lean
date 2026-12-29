import CriticalFK.P210Mean
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N5_3FinCore
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N1_1LiftMeas

/-! P210 (Lemma 6.5): the charts of the nodes, the mean at depth `n` and the part covered by the
nodes which are not yet cells are measurable, jointly in the curves and the point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
open N42_1RecordOperations (compCode measurable_compCode compCode_eq)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- The images of an open set under maps depending on a parameter. -/
theorem img_meas {X : Type} [MeasurableSpace X] {Q : X → ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : ∀ q ∈ O, Measurable fun x => Q x q) {S : Set X} (hS : MeasurableSet S)
    (hc : ∀ x ∈ S, ContinuousOn (Q x) O) : MeasurableSet {p : X × ℂ | p.1 ∈ S ∧ p.2 ∈ Q p.1 '' O} := by
  let D := TopologicalSpace.denseSeq ℂ
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq ℂ
  let B : ℕ × ℕ → Set ℂ := fun e => Metric.closedBall (D e.1) (1 / ((e.2 : ℝ) + 1))
  have e1 : {p : X × ℂ | p.1 ∈ S ∧ p.2 ∈ Q p.1 '' O} = ⋃ e, ⋃ (_ : B e ⊆ O), ({p : X × ℂ | p.1 ∈ S} ∩
      ⋂ j : ℕ, ⋃ q, ⋃ (_ : D q ∈ B e), {p : X × ℂ | ‖p.2 - Q p.1 (D q)‖ < 1 / ((j : ℝ) + 1)}) := by
    ext ⟨x, w⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    constructor
    · rintro ⟨hx, v, hv, rfl⟩
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO v hv
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨a, ha⟩ := hD.exists_dist_lt v hk0
      have hsub : B (a, k) ⊆ O := fun y hy => hb (by
        have h1 : dist y (D a) ≤ 1 / ((k : ℝ) + 1) := hy
        have := dist_triangle y (D a) v
        rw [dist_comm] at ha
        exact Metric.mem_ball.2 (by linarith))
      refine ⟨(a, k), hsub, hx, fun j => ?_⟩
      have hvb : v ∈ Metric.ball (D a) (1 / ((k : ℝ) + 1)) := ha
      have h2 := ((hc x hx).continuousAt (hO.mem_nhds hv)).eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity))
      obtain ⟨q, hq1, hq2⟩ := hD.exists_mem_open (isOpen_interior (s := {y | Q x y ∈ Metric.ball (Q x v) (1 / ((j : ℝ) + 1))} ∩ Metric.ball (D a) (1 / ((k : ℝ) + 1))))
        ⟨v, mem_interior_iff_mem_nhds.2 (inter_mem h2 (Metric.isOpen_ball.mem_nhds hvb))⟩ |>.imp fun _ h => interior_subset h
      exact ⟨q, Metric.ball_subset_closedBall hq2, by rw [← dist_eq_norm, dist_comm]; exact hq1⟩
    · rintro ⟨e, he, hx, h⟩
      refine ⟨hx, image_mono he ?_⟩
      have hK : IsClosed (Q x '' B e) := ((isCompact_closedBall _ _).image_of_continuousOn ((hc x hx).mono he)).isClosed
      rw [← hK.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hq'⟩ := h j
      exact ⟨_, ⟨D q, hq, rfl⟩, by rw [dist_eq_norm]; exact hq'.trans hj⟩
  rw [e1]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun he => (measurable_fst hS).inter (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun hq => ?_)
  exact measurableSet_lt (measurable_snd.sub ((hQ _ (he hq)).comp measurable_fst)).norm measurable_const

def iCode : BankMap := ⟨Subtype.val, continuous_subtype_val⟩

/-- The chart code of a step. -/
def scd (τ : Ty) (m : ℕ) (c : Curve) : BankMap := if τ.live then compCode (markChart m c, N8_2From73.exCode) else iCode

theorem measurable_scd (τ : Ty) (m : ℕ) : Measurable (scd τ m) := by
  unfold scd
  split_ifs
  · exact measurable_compCode.comp ((measurable_markChart m).prodMk measurable_const)
  · exact measurable_const

theorem scd_eq {τ : Ty} {c : Curve} (hc : τ.live → Good c) {m : ℕ} (h : val τ c m) {x : Sph} (hx : x ∈ closure half) :
    scd τ m c ⟨x, hx⟩ = sch τ c m x := by
  unfold scd sch val at *
  split_ifs at * with hl
  · have h1 := compCode_eq (F := markChart m c) (G := N8_2From73.exCode) (fun w => N7_3Pocket.exchange_mem_closure_half w.2) ⟨x, hx⟩
    refine h1.trans ?_
    have h2 := markChart_spec (hc hl) h.1 (N7_3Pocket.exchange_mem_closure_half hx)
    rw [N3_2.fill_at _ (N7_3Pocket.exchange_mem_closure_half hx)] at h2
    exact h2
  · rfl

/-- The chart code of a node. -/
def chc (z : Cvs) : (n : ℕ) → Idx n → BankMap
  | 0, _ => iCode
  | n + 1, i => compCode (chc z n i.1, scd (ty n i.1) i.2 (z n i.1))

theorem measurable_chc : ∀ n i, Measurable fun z : Cvs => chc z n i
  | 0, _ => measurable_const
  | n + 1, i => measurable_compCode.comp ((measurable_chc n i.1).prodMk ((measurable_scd _ _).comp
      ((measurable_pi_apply i.1).comp (measurable_pi_apply n))))

theorem chc_eq {z : Cvs} : ∀ {n : ℕ}, Fine z n → ∀ {i : Idx n}, ok z n i → ∀ {x : Sph} (hx : x ∈ closure half), chc z n i ⟨x, hx⟩ = cht z n i x
  | 0, _, _, _, _, _ => rfl
  | n + 1, h, i, hi, x, hx => by
    have hg : ∀ hl : (ty n i.1).live, Good (z n i.1) := fun hl => (h n (by omega) _ hl).1
    have h1 : ∀ w : N42_1ChartRead.K, scd (ty n i.1) i.2 (z n i.1) w ∈ closure half := fun w => by
      rw [show w = ⟨w.1, w.2⟩ from rfl, scd_eq hg hi.2]; exact (sch_ok h hi).maps_cl w.2
    refine (compCode_eq h1 ⟨x, hx⟩).trans ?_
    rw [chc_eq (h.mono (by omega)) hi.1]
    exact congrArg _ (scd_eq hg hi.2 hx)

/-- The chart in coordinates, measurable in the curves. -/
def crd (z : Cvs) (n : ℕ) (i : Idx n) (v : ℂ) : ℂ := if h : v ∈ H then value (chc z n i ⟨pt v, subset_closure (pt_half.2 h)⟩) else 0

theorem measurable_crd (n : ℕ) (i : Idx n) (v : ℂ) : Measurable fun z : Cvs => crd z n i v := by
  unfold crd
  by_cases h : v ∈ H
  · simp only [h, dite_true]
    exact N1_1.measurable_value.comp ((continuous_eval_const (F := BankMap) _).measurable.comp (measurable_chc n i))
  · simp only [h, dite_false]; exact measurable_const

theorem crd_eq {z : Cvs} {n : ℕ} (h : Fine z n) {i : Idx n} (hi : ok z n i) {v : ℂ} (hv : v ∈ H) : crd z n i v = localCoord (cht z n i) v := by
  unfold crd
  rw [dite_eq_left hv, chc_eq h hi]; rfl

theorem measurable_ok : ∀ n i, MeasurableSet {z : Cvs | ok z n i}
  | 0, _ => MeasurableSet.univ
  | n + 1, i => by
    refine (measurable_ok n i.1).inter ?_
    have h1 : Measurable fun z : Cvs => z n i.1 := (measurable_pi_apply i.1).comp (measurable_pi_apply n)
    show MeasurableSet {z : Cvs | val (ty n i.1) (z n i.1) i.2}
    unfold val
    split_ifs
    · exact (measurable_markFirst i.2).preimage h1
    · exact MeasurableSet.const _

/-- A measurable set of curves of full measure with the sure properties. -/
def fitS (τ : Ty) : Set Curve := if h : τ.live then (N5_3Fin.ae_measurable_set (ae_fit h)).choose else univ

theorem fitS_meas (τ : Ty) : MeasurableSet (fitS τ) := by
  unfold fitS; split_ifs with h
  · exact (N5_3Fin.ae_measurable_set (ae_fit h)).choose_spec.1
  · exact MeasurableSet.univ

theorem fitS_fit {τ : Ty} (h : τ.live) {c : Curve} (hc : c ∈ fitS τ) : Fit c := by
  unfold fitS at hc; rw [dite_eq_left h] at hc
  exact (N5_3Fin.ae_measurable_set (ae_fit h)).choose_spec.2.1 c hc

theorem fitS_ae (τ : Ty) : ∀ᵐ c ∂clw τ, c ∈ fitS τ := by
  unfold fitS; split_ifs with h
  · exact (N5_3Fin.ae_measurable_set (ae_fit h)).choose_spec.2.2
  · exact ae_of_all _ fun _ => mem_univ _

/-- The measurable set of good families of curves. -/
def Sm (n : ℕ) : Set Cvs := {z | ∀ j < n, ∀ i, z j i ∈ fitS (ty j i)}

theorem Sm_meas (n : ℕ) : MeasurableSet (Sm n) := by
  have : Sm n = ⋂ j, ⋂ (_ : j < n), ⋂ i, {z : Cvs | z j i ∈ fitS (ty j i)} := by ext z; simp [Sm]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i).comp (measurable_pi_apply j)) (fitS_meas _)

theorem Sm_fine {z : Cvs} {n : ℕ} (h : z ∈ Sm n) : Fine z n := fun j hj i hl => fitS_fit hl (h j hj i)

theorem Sm_past {ω : Smp} {n : ℕ} : past n ω ∈ Sm n ↔ cv ω ∈ Sm n :=
  forall₂_congr fun j hj => by rw [past_at' ω hj]
where past_at' (ω : Smp) {n j : ℕ} (h : j < n) : past n ω j = cv ω j := by unfold past; rw [ite_eq_left h]

theorem ae_Sm : ∀ᵐ ω ∂smp, ∀ n, cv ω ∈ Sm n := by
  have h' : ∀ᵐ ω ∂smp, ∀ n i, cv ω n i ∈ fitS (ty n i) := ae_all_iff.2 fun n => ae_all_iff.2 fun i => by
    refine ae_of_ae_map ((measurable_pi_apply i).comp (measurable_cv n)).aemeasurable ?_
    show ∀ᵐ c ∂smp.map (fun ω => cv ω n i), c ∈ fitS (ty n i)
    rw [cv_law]; exact fitS_ae _
  exact h'.mono fun ω hω n j _ i => hω j i

/-- The image of an open part of a node. -/
theorem node_meas (n : ℕ) (i : Idx n) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) :
    MeasurableSet {p : Cvs × ℂ | (p.1 ∈ Sm n ∧ ok p.1 n i) ∧ p.2 ∈ localCoord (cht p.1 n i) '' O} := by
  have h1 := img_meas (Q := fun z => crd z n i) hO (fun q _ => measurable_crd n i q) (S := Sm n ∩ {z | ok z n i}) ((Sm_meas n).inter (measurable_ok n i))
    fun z hz => ((cht_ok (Sm_fine hz.1) hz.2).hol.continuousOn.mono hOH).congr fun v hv => crd_eq (Sm_fine hz.1) hz.2 (hOH hv)
  convert h1 using 1
  ext ⟨z, w⟩
  refine and_congr_right fun hz => ?_
  rw [show (crd z n i '' O) = localCoord (cht z n i) '' O from image_congr fun v hv => crd_eq (Sm_fine hz.1) hz.2 (hOH hv)]

/-- The mean on the good set. -/
def mnS (n : ℕ) (p : Cvs × ℂ) : ℝ := if p.1 ∈ Sm n then mn p.1 n p.2 else 0

theorem measurable_mnS (n : ℕ) : Measurable (mnS n) := by
  refine measurable_of_Ioi fun t => ?_
  let A : Idx n → Set ℂ → Set (Cvs × ℂ) := fun i O => {p | (p.1 ∈ Sm n ∧ ok p.1 n i) ∧ p.2 ∈ localCoord (cht p.1 n i) '' O}
  have hO : ∀ i, IsOpen (H ∩ {v | t < (ty n i).mean v}) := fun i => (ty n i).mean_cont.isOpen_inter_preimage hWin.isOpen isOpen_Ioi
  have e : mnS n ⁻¹' Ioi t = (⋃ i, A i (H ∩ {v | t < (ty n i).mean v})) ∪ ((⋃ i, A i H)ᶜ ∩ {_p | t < 0}) := by
    ext ⟨z, w⟩
    show t < mnS n (z, w) ↔ _
    by_cases hz : z ∈ Sm n
    · have hf := Sm_fine hz
      by_cases hw : w ∈ out z n
      · obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hw
        have h1 : (z, localCoord (cht z n i) v) ∈ ⋃ i, A i H := mem_iUnion.2 ⟨i, ⟨hz, hi⟩, v, hv, rfl⟩
        have h2 : mnS n (z, localCoord (cht z n i) v) = (ty n i).mean v := (ite_eq_left hz).trans (mn_at hf hi hv)
        rw [h2]
        constructor
        · intro h; exact Or.inl (mem_iUnion.2 ⟨i, ⟨hz, hi⟩, v, ⟨hv, h⟩, rfl⟩)
        · rintro (h | h)
          · obtain ⟨j, ⟨-, hj⟩, u, ⟨hu, hut⟩, huv⟩ := mem_iUnion.1 h
            rw [← h2, ← show localCoord (cht z n j) u = localCoord (cht z n i) v from huv]
            exact lt_of_lt_of_eq hut ((ite_eq_left hz).trans (mn_at hf hj hu)).symm
          · exact absurd h1 h.1
      · have h2 : mnS n (z, w) = 0 := (ite_eq_left hz).trans (mn_off hw)
        rw [h2]
        have h3 : ∀ O ⊆ H, (z, w) ∉ ⋃ i, A i O := fun O hO h => by
          obtain ⟨j, ⟨-, hj⟩, u, hu, huv⟩ := mem_iUnion.1 h
          exact hw (mem_iUnion₂.2 ⟨j, hj, u, hO hu, huv⟩)
        refine ⟨fun h => Or.inr ⟨h3 H Subset.rfl, h⟩, ?_⟩
        rintro (h | h)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          exact absurd (show (z, w) ∈ ⋃ i, A i H from mem_iUnion.2 ⟨j, hj.1, image_mono inter_subset_left hj.2⟩) (h3 H Subset.rfl)
        · exact h.2
    · have h2 : mnS n (z, w) = 0 := ite_eq_right hz
      rw [h2]
      have h3 : ∀ O : Idx n → Set ℂ, (z, w) ∉ ⋃ i, A i (O i) := fun O h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hz hj.1.1
      exact ⟨fun h => Or.inr ⟨h3 _, h⟩, fun h => h.elim (fun h => absurd h (h3 _)) fun h => h.2⟩
  rw [e]
  exact (MeasurableSet.iUnion fun i => node_meas n i (hO i) inter_subset_left).union
    ((MeasurableSet.iUnion fun i => node_meas n i hWin.isOpen Subset.rfl).compl.inter (MeasurableSet.const _))

/-- The part of the nodes which are not cells. -/
def alv (z : Cvs) (n : ℕ) : Set ℂ := ⋃ i, ⋃ (_ : ok z n i ∧ (ty n i).live), pc z n i

theorem measurable_alv (n : ℕ) : MeasurableSet {p : Cvs × ℂ | p.1 ∈ Sm n ∧ p.2 ∈ alv p.1 n} := by
  have e : {p : Cvs × ℂ | p.1 ∈ Sm n ∧ p.2 ∈ alv p.1 n} =
      ⋃ i, ⋃ (_ : (ty n i).live), {p : Cvs × ℂ | (p.1 ∈ Sm n ∧ ok p.1 n i) ∧ p.2 ∈ localCoord (cht p.1 n i) '' H} := by
    ext ⟨z, w⟩
    simp only [alv, mem_ofPred_eq, mem_iUnion, exists_prop, pc, reg]
    tauto
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => node_meas n i hWin.isOpen Subset.rfl

end CriticalFK.P210
