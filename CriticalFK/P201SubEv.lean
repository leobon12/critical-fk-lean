import CriticalFK.P201EvMeas
import CriticalFK.P201Typed

/-! P201: the touching events seen below a node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

variable {T : Tr} {B : ℝ}

/-- The cut below a node. -/
def cut (N : Set Nd) (μ : Nd) : Set Nd := {κ | κ ++ μ ∈ N}

theorem cut_tl {N : Set Nd} {μ : Nd} : ∀ {κ : Nd}, Tr.tl N (κ ++ μ) → Tr.tl (cut N μ) κ
  | [], _ => trivial
  | _ :: _, h => ⟨cut_tl h.1, h.2⟩

theorem cut_bd {N : Set Nd} {μ κ : Nd} {ω : Om} (h : T.bd N ω (κ ++ μ)) :
    (sub T μ).bd (cut N μ) (sb μ ω) κ := ⟨⟨cut_tl h.1.1, h.1.2⟩, ((sub_ex T μ ω κ).1 h.2).2⟩

theorem cut_nf {p : Ps} {τ : Nd → Ty} {m : ℕ} {μ : Nd} (hm : m ≤ μ.length) :
    cut (Typed.Nf p τ m) μ = Typed.Nf p (fun κ => τ (κ ++ μ)) 0 := by
  ext κ
  have : m ≤ (κ ++ μ).length := by rw [List.length_append]; omega
  show ¬ (m ≤ (κ ++ μ).length ∧ _) ↔ ¬ (0 ≤ κ.length ∧ _)
  simp only [this, Nat.zero_le, true_and]

/-- The subtree is typed. -/
theorem Typed.sub {p : Ps} {τ : Nd → Ty} {m : ℕ} (hT : Typed T p τ m) {μ : Nd} (hm : m ≤ μ.length) :
    Typed (sub T μ) p (fun κ => τ (κ ++ μ)) 0 := by
  have hl : ∀ κ : Nd, m ≤ (κ ++ μ).length := fun κ => by rw [List.length_append]; omega
  exact ⟨fun κ _ => hT.S _ (hl κ), fun κ _ => hT.vt _ (hl κ), fun κ _ i => hT.nx _ (hl κ) i,
    fun κ _ => (sub_vl T μ κ).trans (hT.vl _ (hl κ))⟩

theorem on_sub (h : T.Ok B) {w : ℂ} {μ : Nd} {ω : Om} : ∀ {κ : Nd}, T.on w (κ ++ μ) ω → T.on w μ ω
  | [], hw => hw
  | _ :: _, hw => on_sub h (h.on_cons.1 hw).1

/-- The point in the chart of a node belongs to the cell of the subtree. -/
theorem V_sub (h : T.Ok B) {w : ℂ} {μ κ : Nd} {ω : Om} (hw : T.on w (κ ++ μ) ω) :
    iv (T.ch μ ω) w ∈ V ((sub T μ).ch κ (sb μ ω)) := by
  obtain ⟨-, z, hz, e⟩ := hw
  have hG := (sub_ok h μ).gd κ (sb μ ω)
  have h2 : (sub T μ).ch κ (sb μ ω) (IGBlueprint.pt z) = IGBlueprint.pt (localCoord ((sub T μ).ch κ (sb μ ω)) z) :=
    (hG.coe hz).2
  have e2 : w = localCoord (T.ch μ ω) (localCoord ((sub T μ).ch κ (sb μ ω)) z) := by
    rw [← e, sub_ch T μ ω κ]
    exact comp_coord hG hz
  rw [e2, (h.gd μ ω).iv_coord (hG.coe hz).1]
  exact ⟨z, hz, rfl⟩

theorem maps_cl {f : SphereMap} (hf : Gd f) : MapsTo f (closure half) (closure half) := fun _ hz =>
  closure_mono hf.maps.image_subset (hf.cont.image_closure (mem_image_of_mem _ hz))

/-- **A touching cell below a node**: it touches in the chart of the node. -/
theorem Ev_down (h : T.Ok B) {N : Set Nd} {μ κ : Nd} {ω : Om} {w : ℂ} {v : ℝ} {K K' : Set Sph}
    (hb : T.bd N ω (κ ++ μ)) (hw : w ∈ V (T.ch (κ ++ μ) ω)) (hv : (T.vl (κ ++ μ)).1 = v)
    (hK : (T.ch (κ ++ μ) ω '' closure half ∩ K).Nonempty)
    (hKK : ∀ z ∈ closure half, T.ch μ ω z ∈ K → z ∈ K') :
    T.on w μ ω ∧ Ev ((sub T μ).rg (cut N μ) (sb μ ω)) ((sub T μ).vf (cut N μ) (sb μ ω))
      (iv (T.ch μ ω) w) v K' := by
  refine ⟨on_sub h ⟨hb.2, hw⟩, (Ev_iff (sub_ok h μ)).2 ⟨κ, cut_bd hb, V_sub h ⟨hb.2, hw⟩, ?_, ?_⟩⟩
  · rw [sub_vl]; exact hv
  · obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hK
    refine ⟨(sub T μ).ch κ (sb μ ω) z, mem_image_of_mem _ hz, hKK _ (maps_cl ((sub_ok h μ).gd κ _) hz) ?_⟩
    have := congrFun (sub_ch T μ ω κ) z
    rw [this] at hz'; exact hz'

theorem rs_ex (T : Tr) (ω : Om) : ∀ (ν : Nd) (n : ℕ), ν.length ≤ n → (rs n ω ∈ T.ex ν ↔ ω ∈ T.ex ν)
  | [], _, _ => Iff.rfl
  | i :: ν, n, hn => by
    have h1 : ν.length < n := by simpa using hn
    show (rs n ω ∈ T.ex ν ∧ rs n ω ν ∈ _) ↔ (ω ∈ T.ex ν ∧ ω ν ∈ _)
    rw [rs_ex T ω ν n h1.le, show rs n ω ν = ω ν from ite_eq_left h1]

theorem rs_ch (T : Tr) (ω : Om) : ∀ (ν : Nd) (n : ℕ), ν.length ≤ n → T.ch ν (rs n ω) = T.ch ν ω
  | [], _, _ => rfl
  | i :: ν, n, hn => by
    have h1 : ν.length < n := by simpa using hn
    show T.ch ν (rs n ω) ∘ (T.S ν).kid i (rs n ω ν) = T.ch ν ω ∘ (T.S ν).kid i (ω ν)
    rw [rs_ch T ω ν n h1.le, show rs n ω ν = ω ν from ite_eq_left h1]

/-- **The conditional probability below a node.** -/
theorem sub_le (h : T.Ok B) (N : Set Nd) (μ : Nd) (w : ℂ) (v : ℝ) {K : Set Sph} (hK : IsClosed K)
    (hne : K.Nonempty) {A : Set Om} (hA : MeasurableSet A) (hA' : ∀ ω, rs μ.length ω ∈ A ↔ ω ∈ A)
    {q : ℝ≥0∞}
    (hq : ∀ ω, T.on w μ ω → ω ∈ A → (sub T μ).P {ω' | Ev ((sub T μ).rg N ω') ((sub T μ).vf N ω')
      (iv (T.ch μ ω) w) v K} ≤ q) :
    T.P {ω | (T.on w μ ω ∧ ω ∈ A) ∧ Ev ((sub T μ).rg N (sb μ ω)) ((sub T μ).vf N (sb μ ω))
      (iv (T.ch μ ω) w) v K} ≤ q * T.P {ω | T.on w μ ω ∧ ω ∈ A} := by
  have hon : ∀ ω, T.on w μ (rs μ.length ω) ↔ T.on w μ ω := fun ω => by
    unfold Tr.on; rw [rs_ex T ω μ _ le_rfl, rs_ch T ω μ _ le_rfl]
  set E : Set (Om × Om) := {x | (T.on w μ x.1 ∧ x.1 ∈ A) ∧
    Ev ((sub T μ).rg N x.2) ((sub T μ).vf N x.2) (iw T μ w x.1) v K} with hE
  have hmA : MeasurableSet {ω | T.on w μ ω ∧ ω ∈ A} := (h.mon w μ).inter hA
  have hmE : MeasurableSet E := (measurable_fst hmA).inter
    ((measurable_snd.prodMk ((meas_iw h μ w).comp measurable_fst)) (meas_Ev (sub_ok h μ) N v hK hne))
  have hiw : ∀ ω, T.on w μ ω → iw T μ w (rs μ.length ω) = iv (T.ch μ ω) w := fun ω hω => by
    rw [iw_eq (by rw [rs_ch T ω μ _ le_rfl]; exact hω.2), rs_ch T ω μ _ le_rfl]
  have e1 : {ω | (T.on w μ ω ∧ ω ∈ A) ∧ Ev ((sub T μ).rg N (sb μ ω)) ((sub T μ).vf N (sb μ ω))
      (iv (T.ch μ ω) w) v K} = {ω | (rs μ.length ω, sb μ ω) ∈ E} := by
    ext ω
    show (_ ∧ _) ↔ ((T.on w μ (rs μ.length ω) ∧ rs μ.length ω ∈ A) ∧ _)
    rw [hon, hA']
    refine and_congr_right fun hω => ?_
    show _ ↔ Ev _ _ (iw T μ w (rs μ.length ω)) v K
    rw [hiw ω hω.1]
  rw [e1, sub_int h μ hmE, ← lintegral_indicator_const hmA]
  refine lintegral_mono fun ω => ?_
  by_cases hω : T.on w μ ω ∧ ω ∈ A
  · rw [indicator_of_mem (show ω ∈ {ω | T.on w μ ω ∧ ω ∈ A} from hω)]
    refine (measure_mono fun ω' hω' => ?_).trans (hq ω hω.1 hω.2)
    have h2 : Ev _ _ (iw T μ w (rs μ.length ω)) v K := hω'.2
    rw [hiw ω hω.1] at h2; exact h2
  · refine le_of_eq_of_le ?_ zero_le
    refine measure_mono_null (t := ∅) (fun ω' hω' => hω ?_) measure_empty
    have h2 : T.on w μ (rs μ.length ω) ∧ rs μ.length ω ∈ A := hω'.1
    rwa [hon, hA'] at h2

end CriticalFK.P201
