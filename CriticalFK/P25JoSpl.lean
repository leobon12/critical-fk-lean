import CriticalFK.P25JoTouch
import CriticalFK.P25Mart

/-! P25, Jordan cells: the subtree under a node of the tree can be replaced by an independent tree with
the same splittings. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The curves of the nodes under `κ` are taken from the second sample. -/
def spl (κ : Nd) (q : Om × Om) : Om := fun ν =>
  if κ <:+ ν then q.2 (ν.take (ν.length - κ.length)) else q.1 ν

theorem spl_app (κ : Nd) (q : Om × Om) (l : Nd) : spl κ q (l ++ κ) = q.2 l := by
  unfold spl
  rw [ite_eq_left (List.suffix_append l κ)]
  have e : (l ++ κ).take ((l ++ κ).length - κ.length) = l := by
    rw [List.length_append, Nat.add_sub_cancel]; simp
  rw [e]

theorem spl_not {κ ν : Nd} (h : ¬ κ <:+ ν) (q : Om × Om) : spl κ q ν = q.1 ν := ite_eq_right h

theorem meas_spl (κ : Nd) : Measurable (spl κ) := measurable_pi_iff.2 fun ν => by
  unfold spl
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

theorem spl_law (μ : Nd → Measure Curve) [∀ ν, IsProbabilityMeasure (μ ν)] (κ : Nd) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi fun l => μ (l ++ κ))).map (spl κ) =
      Measure.infinitePi μ := by
  have hinj : Function.Injective fun l : Nd => l ++ κ := List.append_left_injective κ
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  have e : spl κ ⁻¹' (Set.pi (s : Set Nd) t) =
      (Set.pi ((s.filter fun ν => ¬ ν ∈ range fun l : Nd => l ++ κ : Finset Nd) : Set Nd) t) ×ˢ
        (Set.pi ((s.preimage (fun l => l ++ κ) hinj.injOn : Finset Nd) : Set Nd) fun l => t (l ++ κ)) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.coe_filter, mem_ofPred_eq, Finset.coe_preimage,
      Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun ν hν => ?_, fun l hl => ?_⟩
      · have := h ν hν.1
        rwa [spl_not (fun ⟨l, hl⟩ => hν.2 ⟨l, hl⟩)] at this
      · have := h _ hl
        rwa [spl_app] at this
    · rintro ⟨h1, h2⟩ ν hν
      by_cases hr : κ <:+ ν
      · obtain ⟨l, rfl⟩ := hr
        rw [spl_app]; exact h2 l hν
      · rw [spl_not hr]
        exact h1 ν ⟨hν, fun ⟨l, hl⟩ => hr ⟨l, hl⟩⟩
  rw [Measure.map_apply (meas_spl κ) (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i), e,
    Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht _,
    Finset.prod_preimage' (fun l : Nd => l ++ κ) s hinj.injOn (fun ν => μ ν (t ν)), mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s _ _

/-- A final cell of a point is below every unfinished cell of the point. -/
theorem below {T : Tr} {B : ℝ} (h : T.Ok B) {A : Set Nd} {κ ν : Nd} {ω : Om} {w : ℂ} (hκ : Tr.tl A κ)
    (hw : T.on w κ ω) (h1 : T.bd A ω ν) (h2 : w ∈ V (T.ch ν ω)) : ∃ l, l ++ κ = ν := by
  obtain ⟨hk1, hk2⟩ := hw
  rcases list_branch κ ν with a | ⟨l, a⟩ | ⟨l, l', μ, i, j, hij, a, b⟩
  · exact a
  · rcases eq_or_ne l [] with rfl | hl
    · exact ⟨[], a.symm⟩
    · subst a; exact absurd (Tr.tl_mem hl hκ) h1.1.2
  · exfalso
    rw [a] at hk1 hk2
    rw [b] at h1 h2
    have a1 : IGBlueprint.pt w ∈ T.cs (i :: μ) ω :=
      h.cs_append l (by rw [h.cs_eq]; exact ⟨w, hk2, rfl⟩)
    have a2 : IGBlueprint.pt w ∈ T.cs (j :: μ) ω :=
      h.cs_append l' (by rw [h.cs_eq]; exact ⟨w, h2, rfl⟩)
    exact disjoint_left.1 (h.cs_disj hij (Tr.ex_append hk1) (Tr.ex_append h1.2)) a1 a2

section
variable {T T' : Tr} {B B' : ℝ} (h : T.Ok B) (h' : T'.Ok B') {κ : Nd} (hS : ∀ l, T.S (l ++ κ) = T'.S l)

theorem short_not {κ ν : Nd} (h : ν.length < κ.length) : ¬ κ <:+ ν := fun hs => by
  have := hs.length_le; omega

theorem ch_nil (q : Om × Om) : T.ch κ (spl κ q) = T.ch κ q.1 ∧ (spl κ q ∈ T.ex κ ↔ q.1 ∈ T.ex κ) :=
  Tr.agree fun _ hν => spl_not (short_not hν) q

include hS

theorem ch_spl (q : Om × Om) : ∀ l, T.ch (l ++ κ) (spl κ q) = T.ch κ q.1 ∘ T'.ch l q.2
  | [] => (ch_nil q).1
  | i :: l => by
    show T.ch (l ++ κ) (spl κ q) ∘ (T.S (l ++ κ)).kid i (spl κ q (l ++ κ)) = _
    rw [ch_spl q l, spl_app, hS]; rfl

theorem ex_spl (q : Om × Om) : ∀ l, spl κ q ∈ T.ex (l ++ κ) ↔ q.1 ∈ T.ex κ ∧ q.2 ∈ T'.ex l
  | [] => (ch_nil q).2.trans ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | i :: l => by
    show (spl κ q ∈ T.ex (l ++ κ) ∧ spl κ q (l ++ κ) ∈ (T.S (l ++ κ)).ok i) ↔ _
    rw [ex_spl q l, spl_app, hS]; exact and_assoc

include h in
theorem law_spl : (T.P.prod T'.P).map (spl κ) = T.P := by
  have i1 := fun ν => (h ν).prob
  have e : T'.P = Measure.infinitePi fun l => (T.S (l ++ κ)).law := by
    unfold Tr.P; simp only [hS]
  rw [e]
  exact spl_law (fun ν => (T.S ν).law) κ

variable {A A' : Set Nd} (hA : ∀ l, l ++ κ ∈ A → l ∈ A') (hA' : ∀ l, l ++ κ ∉ A → l ∉ A') (hκ : Tr.tl A κ)
include hA hA' hκ

omit hA' hκ in
theorem tl_spl : ∀ l : Nd, Tr.tl A (l ++ κ) → Tr.tl A' l
  | [], _ => trivial
  | _ :: l, h => ⟨tl_spl l h.1, hA l h.2⟩

include h h'

/-- The final cell of a point in the cell of `κ` comes from the subtree. -/
theorem ts_spl {q : Om × Om} {J J' : Set Sph} {w : ℂ} (hw : T.on w κ q.1)
    (hJ : ∀ z ∈ closure half, T.ch κ q.1 z ∈ J → z ∈ J') (ht : spl κ q ∈ T.ts A J w) :
    q.2 ∈ T'.ts A' J' (iv (T.ch κ q.1) w) := by
  obtain ⟨ν, h1, h2, h3⟩ := ht
  have hk1 : spl κ q ∈ T.ex κ := (ch_nil q).2.2 hw.1
  have hk2 : w ∈ V (T.ch κ (spl κ q)) := by rw [(ch_nil q).1]; exact hw.2
  obtain ⟨l, rfl⟩ := below h hκ ⟨hk1, hk2⟩ h1 h2
  have hg := h.gd κ q.1
  have hg' := h'.gd l q.2
  refine ⟨l, ⟨⟨tl_spl hS hA l h1.1.1, hA' l h1.1.2⟩, ((ex_spl hS q l).1 h1.2).2⟩, ?_, ?_⟩
  · rw [ch_spl hS, V_comp hg'] at h2
    obtain ⟨y, hy, e⟩ := h2
    rw [← e, hg.iv_coord (hg'.V_sub hy)]; exact hy
  · obtain ⟨y, hy, hyJ⟩ := h3
    have hsub : T'.cs l q.2 ⊆ closure half := by
      rintro _ ⟨x, hx, rfl⟩; exact subset_closure (hg'.maps hx)
    have e : T.cs (l ++ κ) (spl κ q) = T.ch κ q.1 '' T'.cs l q.2 := by
      unfold Tr.cs; rw [ch_spl hS, image_comp]
    rw [e, hg.closure_image hsub] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, hJ z (closure_minimal hsub isClosed_closure hz) hyJ⟩

/-- **The recursion.** If the subtree of `κ` is, for the touching of `J`, not worse than `P`, then the
probability of touching gets the factor `P`. -/
theorem sub_rec {J : Set Sph} (hJ : IsClosed J) (w : ℂ) {G : Set Om} (hGm : MeasurableSet G)
    (hG : ∀ q, spl κ q ∈ G ↔ q.1 ∈ G) {P : ℝ≥0∞}
    (hb : ∀ᵐ ω ∂T.P, ω ∈ G → T.on w κ ω → (∀ z ∈ closure half, T.ch κ ω z ∉ J) ∨
      ∃ J' : Set Sph, (∀ z ∈ closure half, T.ch κ ω z ∈ J → z ∈ J') ∧
        T'.P (T'.ts A' J' (iv (T.ch κ ω) w)) ≤ P) :
    T.P (G ∩ {ω | T.on w κ ω} ∩ T.ts A J w) ≤ T.P (G ∩ {ω | T.on w κ ω}) * P := by
  have hP := h.prob
  have hP' := h'.prob
  have m1 : MeasurableSet (G ∩ {ω | T.on w κ ω}) := hGm.inter (h.mon w κ)
  have m2 := m1.inter (h.meas_ts A hJ w)
  conv_lhs => rw [← law_spl h hS]
  rw [Measure.map_apply (meas_spl κ) m2, Measure.prod_apply (meas_spl κ m2)]
  calc _ ≤ ∫⁻ ω, (G ∩ {ω | T.on w κ ω}).indicator (fun _ => P) ω ∂T.P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb] with ω hω
        by_cases hm : ω ∈ G ∩ {ω | T.on w κ ω}
        · rw [indicator_of_mem hm]
          rcases hω hm.1 hm.2 with a | ⟨J', a, b⟩
          · refine (measure_mono_null (t := T'.ts A' (∅ : Set Sph) (iv (T.ch κ ω) w)) (fun ω' hω' => ?_) ?_).le.trans
              zero_le
            · exact ts_spl h h' hS hA hA' hκ (q := (ω, ω')) hm.2 (fun z hz hz' => (a z hz hz').elim) hω'.2
            · refine measure_mono_null (t := ∅) ?_ measure_empty
              rintro ω' ⟨_, _, _, y, _, hy⟩; exact hy
          · exact (measure_mono fun ω' hω' => ts_spl h h' hS hA hA' hκ (q := (ω, ω')) hm.2 a hω'.2).trans b
        · rw [indicator_of_notMem hm]
          refine (measure_mono_null (t := ∅) (fun ω' hω' => hm ?_) measure_empty).le
          have a1 := hω'.1
          refine ⟨(hG _).1 a1.1, (ch_nil (T := T) (ω, ω')).2.1 a1.2.1, ?_⟩
          have := a1.2.2
          rwa [(ch_nil (T := T) (ω, ω')).1] at this
    _ = _ := by rw [lintegral_indicator m1, setLIntegral_const, mul_comm]

end
end CriticalFK.P25
