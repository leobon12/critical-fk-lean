import CriticalFK.P456Can
import CriticalFK.P456Basic

/-! # P456. A measurable list of the jumps below the running infimum -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456

/-- The first time after `q` at which the path is below its infimum on `[0,q)`. -/
def nx (q : ℝ≥0) (x : SP) : ℝ≥0∞ := ⨅ n, if q < dq n ∧ x.val (dq n) < mn q x then (dq n : ℝ≥0∞) else ⊤

lemma At.mn_eq {d g q : ℝ≥0} {x : SP} (h : At d x g) (h1 : g < q) (h2 : q ≤ d) : mn q x = mn d x :=
  le_antisymm ((mn_le h1 x).trans_eq h.val) (mn_anti (h.pos.trans h1) h2 x)

lemma At.nx_eq {d g q : ℝ≥0} {x : SP} (h : At d x g) (hd : d ∈ D x) (h1 : g < q) (h2 : q < d) : nx q x = d := by
  have e := h.mn_eq h1 h2.le
  refine le_antisymm ?_ (le_iInf fun n => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have h3 : ∀ᶠ v in 𝓝[>] d, x.val v < mn d x := (x.2.isRightContinuous d).tendsto.eventually (gt_mem_nhds hd.2)
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one d)).1 h3
    obtain ⟨c', hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨n, hn⟩ := exists_dq (lt_min hb (ENNReal.coe_lt_coe.1 hc1))
    refine (iInf_le _ n).trans ?_
    rw [ite_eq_left ⟨h2.trans hn.1, by rw [e]; exact hsub ⟨hn.1, hn.2.trans_le (min_le_left _ _)⟩⟩]
    exact (ENNReal.coe_le_coe.2 (hn.2.le.trans (min_le_right _ _))).trans hc2.le
  · split_ifs with hn
    · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
      rw [e] at hn
      exact absurd (mn_le hlt x) (not_le.2 hn.2)
    · exact le_top

lemma meas_nx (q : ℝ≥0) : Measurable (nx q) := by
  unfold nx
  exact .iInf fun n => .ite ((MeasurableSet.const _).inter (measurableSet_lt (meas_at _) (meas_mn' measurable_const measurable_id)))
    measurable_const measurable_const

/-- `dq n` lies between the start and the end of the excursion which ends at `d`. -/
def ins (x : SP) (n : ℕ) (d : ℝ≥0) : Prop := gm d x < dq n ∧ dq n < d

/-- The list: `d` stands at the first `n` with `dq n` inside the excursion. -/
def en (x : SP) (n : ℕ) : Option ℝ≥0 :=
  if (nx (dq n) x).toNNReal ∈ D x ∧ ins x n (nx (dq n) x).toNNReal ∧ ∀ m < n, ¬ ins x m (nx (dq n) x).toNNReal
  then some (nx (dq n) x).toNNReal else none

lemma measSet_D {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    MeasurableSet {a | t a ∈ D (x a)} :=
  (measurableSet_lt measurable_const ht).inter (measurableSet_lt (meas_val' ht hx) (meas_mn' ht hx))

lemma meas_en : Measurable en := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun x : SP => (nx (dq n) x).toNNReal := (meas_nx _).ennreal_toNNReal
  have h1 : Measurable fun x : SP => (nx (dq n) x).toNNReal := h1
  have h2 : ∀ m, MeasurableSet {x : SP | ins x m (nx (dq n) x).toNNReal} := fun m => by
    have a1 : MeasurableSet {x : SP | gm (nx (dq n) x).toNNReal x < dq m} := measurableSet_lt (meas_gm' h1 measurable_id) measurable_const
    have a2 : MeasurableSet {x : SP | dq m < (nx (dq n) x).toNNReal} := measurableSet_lt measurable_const h1
    exact a1.inter a2
  refine Measurable.ite ((measSet_D h1 measurable_id).inter ((h2 n).inter ?_)) (MoT.S06P1B.measurable_some'.comp h1) measurable_const
  have e : {x : SP | ∀ m < n, ¬ ins x m (nx (dq n) x).toNNReal} = ⋂ m, ⋂ (_ : m < n), {x : SP | ins x m (nx (dq n) x).toNNReal}ᶜ := by
    ext x; simp
  change MeasurableSet {x : SP | ∀ m < n, ¬ ins x m (nx (dq n) x).toNNReal}
  rw [e]
  exact .iInter fun m => .iInter fun _ => (h2 m).compl

variable {x : SP}

/-- All excursions have a start. -/
def AD (x : SP) : Prop := ∀ d ∈ D x, ∃ g, At d x g

lemma Good.ad (h : Good x) : AD x := fun _ hd => h.at_D hd

lemma en_D {n : ℕ} {d : ℝ≥0} (h : en x n = some d) : d ∈ D x ∧ ins x n d ∧ ∀ m < n, ¬ ins x m d := by
  unfold en at h
  split_ifs at h with h1
  cases h
  exact h1

lemma en_ex (hx : AD x) {d : ℝ≥0} (hd : d ∈ D x) : ∃ n, en x n = some d := by
  obtain ⟨g, hg⟩ := hx d hd
  have he : ∃ n, ins x n d := by
    unfold ins; rw [hg.gm_eq]; exact exists_dq hg.lt
  refine ⟨Nat.find he, ?_⟩
  have h1 := Nat.find_spec he
  have h2 : (nx (dq (Nat.find he)) x).toNNReal = d := by
    rw [hg.nx_eq hd (hg.gm_eq ▸ h1.1) h1.2]; rfl
  unfold en
  rw [h2]
  exact ite_eq_left ⟨hd, h1, fun m hm => Nat.find_min he hm⟩

lemma en_inj {m n : ℕ} {d : ℝ≥0} (h : en x m = some d) (h' : en x n = some d) : m = n := by
  have h1 := en_D h
  have h2 := en_D h'
  rcases lt_trichotomy m n with hl | hl | hl
  · exact absurd h1.2.1 (h2.2.2 m hl)
  · exact hl
  · exact absurd h2.2.1 (h1.2.2 n hl)

/-- Sums over the list. -/
lemma sum_en (hx : AD x) (F : ℝ≥0 → ℝ≥0∞) : ∑' n, (en x n).elim 0 F = ∑' d : D x, F d := by
  choose f hf using fun d : D x => en_ex hx d.2
  have hi : Function.Injective f := fun a b hab => Subtype.ext (Option.some_injective _ ((hf a).symm.trans (hab ▸ hf b)))
  rw [← hi.tsum_eq (f := fun n => (en x n).elim 0 F)]
  · exact tsum_congr fun d => by rw [hf]; rfl
  · intro n hn
    rw [Function.mem_support] at hn
    cases h : en x n with
    | none => rw [h] at hn; exact absurd rfl hn
    | some d => exact ⟨⟨d, (en_D h).1⟩, en_inj (hf _) h⟩

end CriticalFK.P456
