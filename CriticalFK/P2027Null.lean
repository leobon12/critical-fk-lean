import CriticalFK.P2027Std
import CriticalFK.P2086

/-! P2027, part 6: the relations of a pair (`Twin`, `Inn`, `InnRoot`) are null measurable (`twin_null`, `inn_null`, `innRoot_null`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P1897 (bk af)

/-- "Caller k has no length in A" is Borel. -/
theorem null_measurable (k : ℕ) {A : Set Sph} (hA : MeasurableSet A) : MeasurableSet {d : Base | lengthOn d k A = 0} := by
  have m1 : MeasurableSet {d : Base | rim (withBase d) k univ = 0} := ((Measure.measurable_coe .univ).comp (rim_measurable k)) (measurableSet_singleton 0)
  have m2 : MeasurableSet {d : Base | pointLaw d k A = 0} := ((Measure.measurable_coe hA).comp (point_measurable k)) (measurableSet_singleton 0)
  have e : {d : Base | lengthOn d k A = 0} = {d | rim (withBase d) k univ = 0} ∪ {d | pointLaw d k A = 0} := by
    ext d
    have h1 : lengthOn d k univ = rim (withBase d) k univ := by unfold lengthOn; rw [Measure.map_apply (embed_meas d k) .univ, preimage_univ]
    show lengthOn d k A = 0 ↔ rim (withBase d) k univ = 0 ∨ pointLaw d k A = 0
    by_cases h : lengthOn d k = 0
    · rw [← h1, h]; simp
    · rw [point_share h, share_zero, ← h1]
      exact (or_iff_right (Measure.measure_univ_ne_zero.2 h)).symm
  rw [e]; exact m1.union m2

section Pair
variable {z a : ℂ} {S : Finset ℂ} {ρ : ℝ} {Θ : Measure (Keep × Keep)} [IsFiniteMeasure Θ]

/-- The regions, off the pole. -/
theorem domain_iff (ha : a ≠ 0) {e e' : Keep} (h : Fine e) (h' : Fine e') {k b : ℕ} (m : Met (withBase e.2) k) (m' : Met (withBase e'.2) b) :
    (K13.caller (withBase e'.2) b).node.domain = bk z a (K13.caller (withBase e.2) k).node.domain ↔ P2086.reg e'.2 b \ {pole} = affineSphere z a ⁻¹' P2086.reg e.2 k \ {pole} := by
  have i1 := fun w => (h'.fits m').mem_iff (z := w)
  have i2 := fun w => (h.fits m).mem_iff (z := af z a w)
  constructor
  · intro hD
    ext p
    by_cases hp : p = pole
    · subst hp; simp
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    refine and_congr_left fun _ => (i1 w).trans ?_
    rw [hD]; exact (i2 w).symm
  · intro hR
    refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
    have h1 := Set.ext_iff.1 hR (pt w)
    have hp : pt w ∉ ({pole} : Set Sph) := OnePoint.coe_ne_infty w
    have h2 : pt w ∈ P2086.reg e'.2 b ↔ pt w ∈ affineSphere z a ⁻¹' P2086.reg e.2 k := ⟨fun h => (h1.1 ⟨h,hp⟩).1,fun h => (h1.2 ⟨h,hp⟩).1⟩
    exact (i1 w).symm.trans (h2.trans (i2 w))

theorem twin_null (ha : a ≠ 0) (hf : ∀ᵐ u ∂Θ, Fine u.1 ∧ Fine u.2) (h1 : ∀ n, NullMeasurableSet {u : Keep × Keep | Met (withBase u.1.2) n} Θ)
    (h2 : ∀ n, NullMeasurableSet {u : Keep × Keep | Met (withBase u.2.2) n} Θ) (k b : ℕ) : NullMeasurableSet {u : Keep × Keep | Twin z a u.1.2 u.2.2 k b} Θ := by
  have b1 : Measurable fun u : Keep × Keep => u.1.2 := measurable_fst.snd
  have b2 : Measurable fun u : Keep × Keep => u.2.2 := measurable_snd.snd
  have mp : MeasurableSet {p : (Keep × Keep) × Sph | p.2 ∈ ({pole} : Set Sph)} := measurable_snd (measurableSet_singleton _)
  have r1 : MeasurableSet {p : (Keep × Keep) × Sph | p.2 ∈ affineSphere z a ⁻¹' P2086.reg p.1.1.2 k \ {pole}} :=
    ((measurable_fst.prodMk ((aff_measurable ha).comp measurable_snd)) (P2086.reg_measurable b1 k)).diff mp
  have r2 : MeasurableSet {p : (Keep × Keep) × Sph | p.2 ∈ P2086.reg p.1.2.2 b \ {pole}} := (P2086.reg_measurable b2 b).diff mp
  have hs := P2086.same_null (Θ := Θ) (R := fun u : Keep × Keep => P2086.reg u.2.2 b \ {pole}) (R' := fun u : Keep × Keep => affineSphere z a ⁻¹' P2086.reg u.1.2 k \ {pole}) r2 r1
  have hk : NullMeasurableSet {_u : Keep × Keep | P223.kd (0,k) = P223.kd (0,b)} Θ := (MeasurableSet.const _).nullMeasurableSet
  refine ((h1 k).inter ((h2 b).inter (hs.inter hk))).congr (hf.mono fun u hu => propext ?_)
  constructor
  · rintro ⟨m,m',h3,h4⟩; exact ⟨m,m',(domain_iff ha hu.1 hu.2 m m').2 h3,h4⟩
  · rintro ⟨m,m',h3,h4⟩; exact ⟨m,m',(domain_iff ha hu.1 hu.2 m m').1 h3,h4⟩

omit [IsFiniteMeasure Θ] in
theorem inn_null (hT : ∀ k b, NullMeasurableSet {u : Keep × Keep | Twin z a u.1.2 u.2.2 k b} Θ) (k : ℕ) : NullMeasurableSet {u : Keep × Keep | Inn z a S ρ u.1.2 u.2.2 k} Θ := by
  have b1 : Measurable fun u : Keep × Keep => u.1.2 := measurable_fst.snd
  have b2 : Measurable fun u : Keep × Keep => u.2.2 := measurable_snd.snd
  have e : {u : Keep × Keep | Inn z a S ρ u.1.2 u.2.2 k} = {u | lengthOn u.1.2 k (onSphere (seen z a (offBall S ρ)))ᶜ = 0} ∩
      ⋂ b, ({u | Twin z a u.1.2 u.2.2 k b}ᶜ ∪ {u | lengthOn u.2.2 b (onSphere (offBall S ρ))ᶜ = 0}) := by
    ext u; simp only [Inn, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (b1 (null_measurable k (meas_onSphere _).compl)).nullMeasurableSet.inter
    (.iInter fun b => (hT k b).compl.union (b2 (null_measurable b (meas_onSphere _).compl)).nullMeasurableSet)

omit [IsFiniteMeasure Θ] in
theorem innRoot_null (r1 : AEMeasurable (fun u : Keep × Keep => rootOf u.1.2) Θ) (r2 : AEMeasurable (fun u : Keep × Keep => rootOf u.2.2) Θ) :
    NullMeasurableSet {u : Keep × Keep | InnRoot z a S ρ u.1.2 u.2.2} Θ := by
  have b1 : Measurable fun u : Keep × Keep => u.1.2 := measurable_fst.snd
  have b2 : Measurable fun u : Keep × Keep => u.2.2 := measurable_snd.snd
  have g : ∀ {f : Keep × Keep → Base} (hf : Measurable f) (hr : AEMeasurable (fun u => rootOf (f u)) Θ) {A : Set Sph}, MeasurableSet A →
      NullMeasurableSet {u | lengthOn (f u) (rootOf (f u)) A = 0} Θ := fun {f} hf hr {A} hA => by
    have e : {u | lengthOn (f u) (rootOf (f u)) A = 0} = ⋃ n, (fun u => rootOf (f u)) ⁻¹' {n} ∩ {u | lengthOn (f u) n A = 0} := by
      ext u; simp
    rw [e]
    exact .iUnion fun n => (hr.nullMeasurable (measurableSet_singleton n)).inter (hf (null_measurable n hA)).nullMeasurableSet
  exact (g b1 r1 (meas_onSphere _).compl).inter (g b2 r2 (meas_onSphere _).compl)

end Pair

end CriticalFK.P2027
