import CriticalFK.P1990Plan
import CriticalFK.P1945Event
import CriticalFK.P2056Sets
import CriticalFK.P1992

/-! P2086: **`P1990.Gap4`** (measurability of the mates and of "caller k lies in O"). Presence and domain of a caller agree almost surely with Borel readings of the lifted model (`readers`, from
`P223.meas_prs`, `P223.meas_dom`); equality of two regions, which are images of the disk under charts, is a "for all points" over a Borel relation, so null measurable for every finite measure
(`same_null`, no geometry is used). `Names` is a countable combination of these. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2086
open I01 P701 P1622 P598 P1998 K13 P1990

/-! ### Regions -/

/-- "The point p lies in the image of the disk" is Borel in chart and point (`P1945.shows_measurable` on the sphere). -/
theorem image_measurable : MeasurableSet {p : S11.QuantumChart × Sph | p.2 ∈ p.1.embed '' IGBlueprint.D} := by
  have e : {p : S11.QuantumChart × Sph | p.2 ∈ p.1.embed '' IGBlueprint.D} = ⋃ k : ℕ, ⋂ U ∈ TopologicalSpace.countableBasis Sph,
      ({p | p.2 ∈ U}ᶜ ∪ ⋃ i, {p | p.1.embed (P1945.rad k • (P650.dpt i : ℂ)) ∈ U}) := by
    ext p
    rw [mem_ofPred_eq, P1945.disk_union, mem_iUnion, mem_iUnion]
    refine exists_congr fun k => (P1945.range_iff p.1 k _).trans ?_
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, imp_iff_not_or]
  rw [e]
  refine .iUnion fun k => .biInter (TopologicalSpace.countable_countableBasis Sph) fun U hU => ?_
  have oU := TopologicalSpace.isOpen_of_mem_countableBasis hU
  refine .union (MeasurableSet.compl (measurable_snd oU.measurableSet)) (.iUnion fun i => ?_)
  exact (P227.measurable_chart_embed.comp (measurable_fst.prodMk measurable_const)) oU.measurableSet

/-- The region of caller k, read from the base. -/
def reg (e : Base) (k : ℕ) : Set Sph := (quantum (withBase e) k).embed '' IGBlueprint.D

section Pair
variable {A : Type} [MeasurableSpace A] {Θ : Measure A}

theorem reg_measurable {β : A → Base} (hβ : Measurable β) (k : ℕ) : MeasurableSet {p : A × Sph | p.2 ∈ reg (β p.1) k} :=
  (((quantum_measurable k).comp (hβ.comp measurable_fst)).prodMk measurable_snd) image_measurable

/-- Equality of two random sets with Borel graphs is an event up to a null set. -/
theorem same_null [StandardBorelSpace A] [SFinite Θ] {R R' : A → Set Sph} (h : MeasurableSet {p : A × Sph | p.2 ∈ R p.1}) (h' : MeasurableSet {p : A × Sph | p.2 ∈ R' p.1}) :
    NullMeasurableSet {u | R u = R' u} Θ := by
  have h1 := InteractingSLE.nullMeasurableSet_setOf_forall (h.iff h') Θ
  have e : {u | R u = R' u} = {u | ∀ p : Sph, (u,p) ∈ {p : A × Sph | p ∈ {p : A × Sph | p.2 ∈ R p.1} ↔ p ∈ {p : A × Sph | p.2 ∈ R' p.1}}} := by
    ext u; exact Set.ext_iff
  rw [e]; exact h1

/-- Names of a random region. -/
theorem names_null [StandardBorelSpace A] [SFinite Θ] {β : A → Base} (hβ : Measurable β) (hM : ∀ n, NullMeasurableSet {u | Met (withBase (β u)) n} Θ)
    {R : A → Set Sph} (hR : MeasurableSet {p : A × Sph | p.2 ∈ R p.1}) (b : Bool) (n : ℕ) : NullMeasurableSet {u | Names (withBase (β u)) (R u) b n} Θ := by
  have hk : ∀ m, NullMeasurableSet {u | (K13.caller (withBase (β u)) m).kind = 0 ↔ b = true} Θ := fun m =>
    (MeasurableSet.const ((P223.kd (0,m) = 0) ↔ b = true)).nullMeasurableSet
  have hI : ∀ m, NullMeasurableSet {u | Met (withBase (β u)) m ∧ ((K13.caller (withBase (β u)) m).kind = 0 ↔ b = true) ∧ reg (β u) m = R u} Θ := fun m =>
    (hM m).inter ((hk m).inter (same_null (reg_measurable hβ m) hR))
  have e : {u | Names (withBase (β u)) (R u) b n} = {u | Met (withBase (β u)) n ∧ ((K13.caller (withBase (β u)) n).kind = 0 ↔ b = true) ∧ reg (β u) n = R u} ∩
      ⋂ m, ⋂ (_ : m < n), {u | Met (withBase (β u)) m ∧ ((K13.caller (withBase (β u)) m).kind = 0 ↔ b = true) ∧ reg (β u) m = R u}ᶜ := by
    ext u
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    exact Iff.rfl
  rw [e]
  exact (hI n).inter (.iInter fun m => .iInter fun _ => (hI m).compl)

end Pair

/-! ### Presence and domain -/

section One
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

/-- What holds for almost every added field holds for J' under `standLaw`. -/
theorem signs_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) {R : S10.AuxiliaryField → Prop} (hR : ∀ᵐ J ∂S10.auxiliaryLaw, R J) :
    ∀ᵐ e ∂standLaw x q, R e.2.1 := by
  have := K13.surface_finite hx
  have hF := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨N,hN,mN,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h1 : ∀ᵐ J ∂S10.auxiliaryLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 := P1992.lower hF hx hq (P1853.field_ae hC h6 h1 (K13.surface_onSphere hx) hq)
  have m : MeasurableSet {e : Stand | e.2.1 ∉ N} := (measurable_snd.fst mN).compl
  have h3 : ∀ᵐ e ∂standLaw x q, e.2.1 ∉ N := (ae_map_iff stand_measurable.aemeasurable m).2 h2
  exact h3.mono fun e he => by_contra fun h => he (hN h)

/-- **Borel readings** of presence and domain of all callers. -/
theorem readers (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : ∃ (M : ℕ → Set Base) (D : ℕ → Base → Window), (∀ n, MeasurableSet (M n)) ∧ (∀ n, Measurable (D n)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}, IsSurface κ x → IsExploration q (inputLaw x) →
      ∀ᵐ e ∂standLaw x q, ∀ n, (Met (withBase e.2) n ↔ e.2 ∈ M n) ∧ (Met (withBase e.2) n → (P598.caller (withBase e.2) n).node.domain = D n e.2) := by
  have h1 := P201.U6_1a_new
  have hs : P223.CallerFamilyMeasurable := h1.1.2
  obtain ⟨L,hL,aL⟩ := P223.exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  let bb : Base → S11.ComparisonBase := fun d => (K13.alone (withBase d)).1
  have mb : Measurable bb := K13.alone_measurable.comp (f := fun d : Base => ((withBase d,pole) : Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  refine ⟨fun n => {d | P223.Prs K13.depth L (bb d) (0,n) ∧ P223.kd (0,n) ≠ 1},fun n d => (P223.rd K13.depth L (bb d) (0,n)).node.domain,
    fun n => (mb (P223.meas_prs hs h6.2.1 hL (0,n))).inter (.const _),fun n => (P223.meas_dom hs h6.2.1 hL (0,n)).comp mb,?_⟩
  intro Ω _ κ x q hx hq
  filter_upwards [signs_ae hC h6 hx hq (P223.ae_goodJ h1 h6.1 h6.2.1),signs_ae hC h6 hx hq aL] with e a b n
  have g : P223.GoodB L (bb e.2) := ⟨fun _ => a,fun _ => b⟩
  have e1 : S11.Present K13.depth (bb e.2) 0 n ↔ P223.Prs K13.depth L (bb e.2) (0,n) := P223.present_iff g (0,n)
  have e4 : Met (withBase e.2) n ↔ S11.Present K13.depth (bb e.2) 0 n ∧ P223.kd (0,n) ≠ 1 := Iff.rfl
  refine ⟨by rw [e4, e1],fun hn => ?_⟩
  have e2 : S11.slotCaller K13.depth (bb e.2) 0 n = P223.rd K13.depth L (bb e.2) (0,n) := P223.slot_eq (i := (0,n)) g (e1.1 (e4.1 hn).1).1
  exact congrArg (fun C : S11.UnroutedCaller => C.node.domain) e2

end One

/-- **Measurability** of the mates, and of lying inside O. -/
theorem measurable_of (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : MatesMeasurable := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U ρ hρ hS Θ cΘ hf hP
  have iΘ := cΘ.finite
  obtain ⟨M,D,mM,mD,spec⟩ := readers hC h6
  have s1 := cΘ.fst_ae (spec hx.1 hq)
  have s2 := cΘ.snd_ae (spec hy.1 hq')
  have b1 : Measurable fun u : Stand × Stand => u.1.2 := measurable_fst.snd
  have b2 : Measurable fun u : Stand × Stand => u.2.2 := measurable_snd.snd
  have m1 : ∀ n, NullMeasurableSet {u : Stand × Stand | Met (withBase u.1.2) n} Θ := fun n =>
    (b1 (mM n)).nullMeasurableSet.congr (s1.mono fun u h => propext (h n).1.symm)
  have m2 : ∀ n, NullMeasurableSet {u : Stand × Stand | Met (withBase u.2.2) n} Θ := fun n =>
    (b2 (mM n)).nullMeasurableSet.congr (s2.mono fun u h => propext (h n).1.symm)
  refine ⟨fun k k' => (m1 k).inter ?_,fun O k hO => ?_⟩
  · by_cases h : z = 0 ∧ a = 1
    · have e : {u : Stand × Stand | Partner z a (bare u.1.2) (bare u.2.2) k k'} = {_u | k' = k} := by ext u; simp only [Partner, ite_eq_left h, mem_ofPred_eq]
      have h1 : NullMeasurableSet {_u : Stand × Stand | k' = k} Θ := (MeasurableSet.const _).nullMeasurableSet
      rw [← e] at h1; exact h1
    · have r1 : MeasurableSet {p : (Stand × Stand) × Sph | p.2 ∈ reg p.1.1.2 k} := reg_measurable b1 k
      have r2 : MeasurableSet {p : (Stand × Stand) × Sph | p.2 ∈ affineSphere z a ⁻¹' reg p.1.1.2 k} :=
        (measurable_fst.prodMk ((aff_measurable ha).comp measurable_snd)) r1
      have e : {u : Stand × Stand | Partner z a (bare u.1.2) (bare u.2.2) k k'} =
          ⋃ b, {u | Names (withBase u.1.2) (reg u.1.2 k) b k} ∩ {u | Names (withBase u.2.2) (affineSphere z a ⁻¹' reg u.1.2 k) b k'} := by
        ext u; simp only [Partner, ite_eq_right h, mem_iUnion]; exact Iff.rfl
      have h1 := NullMeasurableSet.iUnion fun b => (names_null (R := fun u => reg u.1.2 k) b1 m1 r1 b k).inter (names_null (R := fun u => affineSphere z a ⁻¹' reg u.1.2 k) b2 m2 r2 b k')
      rw [← e] at h1; exact h1
  · refine ((b1 (mM k)).inter (((mD k).comp b1) (P223.measurable_closure_sub O))).nullMeasurableSet.congr (s1.mono fun u h => propext ?_)
    constructor
    · rintro ⟨h1,h2⟩
      have h3 := (h k).1.2 h1
      refine ⟨h3,?_⟩
      unfold S11.InternalCaller; rw [(h k).2 h3]; exact h2
    · rintro ⟨h3,h4⟩
      refine ⟨(h k).1.1 h3,?_⟩
      unfold S11.InternalCaller at h4; rw [(h k).2 h3] at h4; exact h4

/-- **`P1990.Gap4`.** -/
theorem Gap4_of (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : CriticalFK.P1990.Gap4 := measurable_of hC h6

end CriticalFK.P2086
#print axioms CriticalFK.P2086.Gap4_of
