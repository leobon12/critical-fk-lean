import CriticalFK.P210Mark
import CriticalFK.P210Limit
import CriticalFK.P210Meas
import CriticalFK.P201Cells

/-! P210 (Lemma 6.5): the layer which a tree draws in the domain, for each pair of ends; it is measurable,
jointly in the pair and the tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10

/-- The trees with measurable properties at all depths. -/
def SA : Set Cvs := {z | ∀ n, z ∈ Sm n}

theorem SA_meas : MeasurableSet SA := by
  rw [show SA = ⋂ n, Sm n by ext z; simp [SA]]
  exact MeasurableSet.iInter Sm_meas

theorem SA_fine {z : Cvs} (h : z ∈ SA) (n : ℕ) : Fine z n := Sm_fine (h n)

theorem meas_ded (n : ℕ) : MeasurableSet {p : Cvs × ℂ | p.1 ∈ SA ∧ p.2 ∈ ded p.1 n} := by
  have e : {p : Cvs × ℂ | p.1 ∈ SA ∧ p.2 ∈ ded p.1 n} = {p : Cvs × ℂ | p.1 ∈ SA} ∩
      ⋃ i, ⋃ (_ : ¬ (ty n i).live), {p : Cvs × ℂ | (p.1 ∈ Sm n ∧ ok p.1 n i) ∧ p.2 ∈ localCoord (cht p.1 n i) '' H} := by
    ext ⟨z, w⟩
    simp only [ded, mem_ofPred_eq, mem_iUnion, exists_prop, pc, reg, mem_inter_iff]
    constructor
    · rintro ⟨h, i, ⟨h1, h2⟩, h3⟩; exact ⟨h, i, h2, ⟨h n, h1⟩, h3⟩
    · rintro ⟨h, i, h2, ⟨-, h1⟩, h3⟩; exact ⟨h, i, ⟨h1, h2⟩, h3⟩
  rw [e]
  exact (measurable_fst SA_meas).inter (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => node_meas n i hWin.isOpen Subset.rfl)

/-- The mean of the cells, zero off the good trees. -/
def mlS (p : Cvs × ℂ) : ℝ := if p.1 ∈ SA then mlim p.1 p.2 else 0

theorem measurable_mlS : Measurable mlS := by
  intro s hs
  let D : ℕ → Set (Cvs × ℂ) := fun n => {p | p.1 ∈ SA ∧ p.2 ∈ ded p.1 n}
  have key : ∀ {n p}, p ∈ D n → mlS p = mnS n p := fun {n p} hp => by
    unfold mlS mnS
    rw [ite_eq_left hp.1, ite_eq_left (hp.1 n), mlim_at (SA_fine hp.1) hp.2]
  have key2 : ∀ {p}, (∀ n, p ∉ D n) → mlS p = 0 := fun {p} hp => by
    unfold mlS
    split_ifs with h
    · refine mlim_off fun h1 => ?_
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact hp n ⟨h, hn⟩
    · rfl
  have e : mlS ⁻¹' s = (⋃ n, D n ∩ mnS n ⁻¹' s) ∪ ((⋃ n, D n)ᶜ ∩ {_p | (0 : ℝ) ∈ s}) := by
    ext p
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, not_exists, mem_ofPred_eq]
    by_cases h : ∃ n, p ∈ D n
    · obtain ⟨n, hn⟩ := h
      constructor
      · exact fun h1 => Or.inl ⟨n, hn, key hn ▸ h1⟩
      · rintro (⟨m, h1, h2⟩ | ⟨h1, -⟩)
        · rw [key h1]; exact h2
        · exact absurd hn (h1 n)
    · push Not at h
      rw [key2 h]
      constructor
      · exact fun h1 => Or.inr ⟨h, h1⟩
      · rintro (⟨m, h1, -⟩ | ⟨-, h2⟩)
        · exact absurd h1 (h m)
        · exact h2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (meas_ded n).inter (measurable_mnS n hs)).union ((MeasurableSet.iUnion meas_ded).compl.inter (MeasurableSet.const _))

section
variable {U : Window} (hU : IsJordanWindow U)

/-- The inverse of the chart in the coordinate. -/
def Ge {U : Window} (e : Ends U) (q : ℂ) : ℂ := Function.invFunOn (localCoord (Fe e)) (points hWin) q

/-- The cells of the tree in the domain. -/
def wn {U : Window} (e : Ends U) (z : Cvs) : Set ℂ := localCoord (Fe e) '' cls z

include hU

theorem meas_ge (q : ℂ) : Measurable fun e : Ends U => Ge e q :=
  N29_2.measurable_invFunOn_chart (V := hWin) (fun e => (fe_conf hU e).1.continuousOn) (fun e => (fe_conf hU e).2.injOn) (fun _ hz => meas_fe hU hz) q

theorem ge_mem (e : Ends U) {q : ℂ} (hq : q ∈ points U) : Ge e q ∈ H := Function.invFunOn_mem ((fe_conf hU e).2.surjOn hq)

theorem fe_ge (e : Ends U) {q : ℂ} (hq : q ∈ points U) : localCoord (Fe e) (Ge e q) = q := Function.invFunOn_eq ((fe_conf hU e).2.surjOn hq)

theorem ge_fe (e : Ends U) {v : ℂ} (hv : v ∈ H) : Ge e (localCoord (Fe e) v) = v := (fe_conf hU e).2.injOn.leftInvOn_invFunOn hv

theorem fe_open (e : Ends U) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ H) : IsOpen (localCoord (Fe e) '' O) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hO ((fe_conf hU e).1.mono hs) ((fe_conf hU e).2.injOn.mono hs)

theorem wn_open (e : Ends U) {z : Cvs} (hz : ∀ n, Fine z n) : IsOpen (wn e z) := fe_open hU e (isOpen_cls hz) (cls_sub hz)

theorem wn_sub (e : Ends U) {z : Cvs} (hz : ∀ n, Fine z n) : wn e z ⊆ points U :=
  (image_mono (cls_sub hz)).trans (fe_conf hU e).2.mapsTo.image_subset

/-- A compact set lies in the cells: an event. -/
theorem meas_cover {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) : MeasurableSet {p : Ends U × Cvs | p.2 ∈ SA ∧ K ⊆ wn p.1 p.2} := by
  obtain ⟨Q, hQK, hQc, hQd⟩ := hK.isSeparable.exists_countable_dense_subset
  let J : Type := Σ n, Idx n × ℕ
  let good : J → Prop := fun j => ¬ (ty j.1 j.2.1).live ∧ closure (P201.bl j.2.2 : Set ℂ) ⊆ H ∧ IsCompact (closure (P201.bl j.2.2 : Set ℂ))
  let A : J → ℂ → Set (Ends U × Cvs) := fun j q => {p | (p.2 ∈ Sm j.1 ∧ ok p.2 j.1 j.2.1) ∧ Ge p.1 q ∈ localCoord (cht p.2 j.1 j.2.1) '' (P201.bl j.2.2 ∩ H)}
  have hA : ∀ j q, MeasurableSet (A j q) := fun j q =>
    (measurable_snd.prodMk ((meas_ge hU q).comp measurable_fst)) (node_meas j.1 j.2.1 ((P201.bl j.2.2).isOpen.inter hWin.isOpen) inter_subset_right)
  have hJc : Countable J := by have := instCountableIdx; infer_instance
  have e : {p : Ends U × Cvs | p.2 ∈ SA ∧ K ⊆ wn p.1 p.2} = {p | p.2 ∈ SA} ∩
      ⋃ s : Finset {j // good j}, ⋂ q ∈ Q, ⋃ j ∈ s, A j.1 q := by
    ext ⟨e, z⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hz => ?_
    have hF := SA_fine hz
    let T : {j // good j} → Set ℂ := fun j => if ok z j.1.1 j.1.2.1 then
      localCoord (Fe e) '' (localCoord (cht z j.1.1 j.1.2.1) '' (P201.bl j.1.2.2 ∩ H)) else ∅
    constructor
    · intro h
      have h1 : ∀ j, IsOpen (T j) := fun j => by
        show IsOpen (if _ then _ else _)
        split_ifs with hj
        · have hc := cht_ok (hF _) hj
          have h2 : IsOpen (localCoord (cht z j.1.1 j.1.2.1) '' (P201.bl j.1.2.2 ∩ H)) :=
            SmallGammaGeodesics.CC.isOpen_image_conf ((P201.bl j.1.2.2).isOpen.inter hWin.isOpen) (hc.hol.mono inter_subset_right) (hc.coord_inj.mono inter_subset_right)
          exact fe_open hU e h2 (by rintro _ ⟨v, hv, rfl⟩; exact hc.coord_maps hv.2)
        · exact isOpen_empty
      have h2 : K ⊆ ⋃ j, T j := fun x hx => by
        obtain ⟨w, hw, rfl⟩ := h hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 hw
        obtain ⟨i, ⟨hi, hl⟩, v, hv, rfl⟩ := mem_iUnion₂.1 hn
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hWin.isOpen v hv
        obtain ⟨m, h3, h4⟩ := P201.exists_bl (Metric.isOpen_ball (x := v) (ε := ε / 2)) (Metric.mem_ball_self (half_pos hε))
        have h5 : closure (P201.bl m : Set ℂ) ⊆ Metric.closedBall v (ε / 2) := closure_minimal (h4.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
        refine mem_iUnion.2 ⟨⟨⟨n, i, m⟩, hl, h5.trans ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hb),
          (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h5⟩, ?_⟩
        show _ ∈ (if ok z n i then _ else _)
        rw [ite_eq_left hi]
        exact ⟨_, ⟨v, ⟨h3, hv⟩, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover T h1 h2
      refine ⟨s, fun q hq => ?_⟩
      obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 (hs (hQK hq))
      refine ⟨j, hj, ?_⟩
      have hqj' : q ∈ (if ok z j.1.1 j.1.2.1 then localCoord (Fe e) '' (localCoord (cht z j.1.1 j.1.2.1) '' (P201.bl j.1.2.2 ∩ H)) else ∅) := hqj
      split_ifs at hqj' with hok
      · obtain ⟨w, hw, rfl⟩ := hqj'
        refine ⟨⟨hz _, hok⟩, ?_⟩
        show Ge e _ ∈ _
        have hwH : w ∈ H := by obtain ⟨v, hv, rfl⟩ := hw; exact (cht_ok (hF _) hok).coord_maps hv.2
        rw [ge_fe hU e hwH]; exact hw
      · exact absurd hqj' (notMem_empty _)
    · rintro ⟨s, hs⟩
      let C : {j // good j} → Set ℂ := fun j => if ok z j.1.1 j.1.2.1 then
        localCoord (Fe e) '' (localCoord (cht z j.1.1 j.1.2.1) '' closure (P201.bl j.1.2.2 : Set ℂ)) else ∅
      have h1 : ∀ j, IsCompact (C j) := fun j => by
        show IsCompact (if _ then _ else _)
        split_ifs with hj
        · have hc := cht_ok (hF _) hj
          refine (j.2.2.2.image_of_continuousOn (hc.hol.continuousOn.mono j.2.2.1)).image_of_continuousOn ((fe_conf hU e).1.continuousOn.mono ?_)
          rintro _ ⟨v, hv, rfl⟩; exact hc.coord_maps (j.2.2.1 hv)
        · exact isCompact_empty
      have h2 : ∀ j, C j ⊆ wn e z := fun j => by
        show (if ok z j.1.1 j.1.2.1 then localCoord (Fe e) '' (localCoord (cht z j.1.1 j.1.2.1) '' closure (P201.bl j.1.2.2 : Set ℂ)) else ∅) ⊆ _
        split_ifs with hj
        · refine image_mono ?_
          refine (image_mono j.2.2.1).trans fun w hw => ?_
          exact mem_iUnion.2 ⟨j.1.1, mem_iUnion₂.2 ⟨j.1.2.1, ⟨hj, j.2.1⟩, hw⟩⟩
        · exact empty_subset _
      have h3 : Q ⊆ ⋃ j ∈ s, C j := fun q hq => by
        obtain ⟨j, hj, ⟨-, hok⟩, h4⟩ := hs q hq
        refine mem_iUnion₂.2 ⟨j, hj, ?_⟩
        show q ∈ (if _ then _ else _)
        rw [ite_eq_left hok]
        exact ⟨_, image_mono (inter_subset_left.trans subset_closure) h4, fe_ge hU e (hKU (hQK hq))⟩
      have h4 : IsClosed (⋃ j ∈ s, C j) := (s.isCompact_biUnion fun j _ => h1 j).isClosed
      exact (hQd.trans (closure_minimal h3 h4)).trans (iUnion₂_subset fun j _ => h2 j)
  rw [e]
  exact (measurable_snd SA_meas).inter (MeasurableSet.iUnion fun s => MeasurableSet.biInter hQc fun q _ => s.measurableSet_biUnion fun j _ => hA j.1 q)

/-- An open set lies in the cells: an event. -/
theorem meas_inside {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {p : Ends U × Cvs | p.2 ∈ SA ∧ O ⊆ wn p.1 p.2} := by
  by_cases hOU : O ⊆ points U
  · let V : Window := ⟨O, hO⟩
    have e : {p : Ends U × Cvs | p.2 ∈ SA ∧ O ⊆ wn p.1 p.2} = ⋂ n, {p | p.2 ∈ SA ∧ (LQGMetric.exhaustK V n : Set ℂ) ⊆ wn p.1 p.2} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h n => ⟨h.1, (LQGMetric.exhaustK_subset V n).trans h.2⟩, fun h => ⟨(h 0).1, fun x hx => ?_⟩⟩
      obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset V (isCompact_singleton (x := x)) (singleton_subset_iff.2 hx)
      exact (h n).2 (hn (mem_singleton x))
    rw [e]
    exact MeasurableSet.iInter fun n => meas_cover hU (LQGMetric.exhaustK V n).isCompact ((LQGMetric.exhaustK_subset V n).trans hOU)
  · convert MeasurableSet.empty using 1
    refine eq_empty_of_forall_notMem fun p hp => hOU (hp.2.trans (wn_sub hU p.1 (SA_fine hp.1)))

end
end CriticalFK.P210
