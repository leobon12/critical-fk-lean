import CriticalFK.P610TreeChart
import CriticalFK.P610Off

/-! P610: the measurability clauses of HE2. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem measurable_level (s : Side) (n : ℕ) : Measurable (S49.Reader.level s n) :=
  measurable_fst.prodMk ((measurable_aff true (-cellValue s n)).comp measurable_snd)

def cellDuo (s : Side) (σ : List ℕ) (x : Duo) : Duo := ((mc s σ x).getD (0, 0)).2
theorem measurable_cellDuo (s : Side) (σ : List ℕ) : Measurable (cellDuo s σ) :=
  ((S13C2.meas_getD (0, (0 : Duo))).comp (measurable_mc s σ)).snd

theorem cellDuo_eq {x : Duo}
    (ht : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2)
    {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) : cellDuo s σ x = v.duo := by
  have h := cell_mc ht s (P468.cell_entry hv).1
  rw [hv] at h
  simp only [cellDuo, ← h, Option.map_some, Option.getD_some, nd]

/-- A Borel region and a Borel readout agreeing with the actual cell on a full set of surfaces. -/
theorem cell_borel (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    ∃ B : Set Duo, MeasurableSet B ∧ (∀ᵐ x ∂duoLaw, x ∈ B) ∧
      ∃ V : Set S49.MDuo, MeasurableSet V ∧ ∃ f : S49.MDuo → S49.MDuo, Measurable f ∧
        (∀ x ∈ B, ∀ u, (x, u) ∈ S49.At s σ ↔ (x, u) ∈ V) ∧
        (∀ x ∈ B, ∀ u, (x, u) ∈ S49.At s σ → f (x, u) = S49.content s σ (x, u)) := by
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 (tree_ok c1 c2))
  let B := Nᶜ
  have mB : MeasurableSet B := mN.compl
  have aB : ∀ᵐ x ∂duoLaw, x ∈ B := compl_mem_ae_iff.2 zN
  have hb : ∀ x ∈ B, ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2 := by
    intro x hx
    by_contra hn
    exact hx (hN hn)
  let A : Set Duo := B ∩ {x | mc s σ x ≠ none}
  have mA : MeasurableSet A := mB.inter ((measurableSet_eq_fun (measurable_mc s σ) measurable_const).compl)
  have ex : ∀ x : A, ∃ v, cell s x σ = some v := by
    intro x
    have e := cell_mc (hb x x.2.1) s hσ
    cases h : cell s x σ with
    | none => exact False.elim (x.2.2 (by rw [← e, h]; rfl))
    | some v => exact ⟨v, rfl⟩
  letI : StandardBorelSpace A := mA.standardBorel
  letI : StandardBorelSpace H := QuantumZipper.isOpen_H.measurableSet.standardBorel
  let T : A × H → S49.MDuo := fun p => (p.1, cellMap s σ (p.1, p.2))
  have mT : Measurable T := (measurable_subtype_coe.comp measurable_fst).prodMk
    ((measurable_cellMap s σ).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)))
  have iT : Function.Injective T := by
    rintro ⟨x, z⟩ ⟨y, w⟩ h
    have h1 : x = y := Subtype.ext (congrArg Prod.fst h)
    subst y
    obtain ⟨v, hv⟩ := ex x
    have h2 := congrArg Prod.snd h
    change cellMap s σ (x, z) = cellMap s σ (x, w) at h2
    rw [cellMap_eq (hb x x.2.1) hv z.2, cellMap_eq (hb x x.2.1) hv w.2] at h2
    exact Prod.ext rfl (Subtype.ext ((P468.cell_charted hv).conf.inj z.2 w.2 h2))
  have emb := mT.measurableEmbedding iT
  let d : A × H → S49.MDuo := fun p => (S49.Reader.level s σ.length (cellDuo s σ p.1), p.2)
  have md : Measurable d := ((measurable_level s σ.length).comp
    ((measurable_cellDuo s σ).comp (measurable_subtype_coe.comp measurable_fst))).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  obtain ⟨f, mf, ef⟩ := emb.exists_measurable_extend md (fun _ => ⟨((0 : Duo), (0 : ℂ))⟩)
  refine ⟨B, mB, aB, range T, emb.measurableSet_range, f, mf, ?_, ?_⟩
  · intro x hx u
    constructor
    · rintro ⟨v, hv, z, hz, hzu⟩
      have ha : x ∈ A := ⟨hx, by change mc s σ x ≠ none; rw [← cell_mc (hb x hx) s hσ, hv]; simp⟩
      refine ⟨(⟨x, ha⟩, ⟨z, hz⟩), Prod.ext rfl ?_⟩
      exact (cellMap_eq (hb x hx) hv hz).trans hzu
    · rintro ⟨⟨y, z⟩, he⟩
      have ey : (y : Duo) = x := congrArg Prod.fst he
      obtain ⟨v, hv⟩ := ex y
      refine ⟨v, ey ▸ hv, z, z.2, ?_⟩
      exact (cellMap_eq (hb y y.2.1) hv z.2).symm.trans (congrArg Prod.snd he)
  · intro x hx u hu
    obtain ⟨v, hv, z, hz, hzu⟩ := hu
    have ha : x ∈ A := ⟨hx, by change mc s σ x ≠ none; rw [← cell_mc (hb x hx) s hσ, hv]; simp⟩
    have ee : T (⟨x, ha⟩, ⟨z, hz⟩) = (x, u) :=
      Prod.ext rfl ((cellMap_eq (hb x hx) hv hz).trans hzu)
    have e := congrFun ef (⟨x, ha⟩, ⟨z, hz⟩)
    change f (T _) = d _ at e
    rw [ee] at e
    rw [e, content_fiber hv]
    dsimp only [d]
    dsimp only [Prod.snd] at hzu
    rw [cellDuo_eq (hb x hx) hv, ← hzu]
    exact Prod.ext rfl ((P468.cell_charted hv).conf.inj.leftInvOn_invFunOn hz).symm

attribute [local irreducible] S49.At S49.content S49.markedLaw S49.offPath

theorem free_measurable (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    NullMeasurableSet (S49.At s σ) S49.markedLaw ∧
      AEMeasurable (S49.content s σ) (S49.markedLaw.restrict (S49.At s σ)) ∧
      ∀ i, AEMeasurable (fun p : S49.MDuo => S49.offPath s σ p.1 i) S49.markedLaw := by
  obtain ⟨B, mB, aB, V, mV, f, mf, hV, hf⟩ := cell_borel c1 c2 s hσ
  have aB' := marked_fst_ae aB
  have eV : S49.At s σ =ᵐ[S49.markedLaw] V := aB'.mono fun p hp => propext (hV p.1 hp p.2)
  have hAt : NullMeasurableSet (S49.At s σ) S49.markedLaw := mV.nullMeasurableSet.congr eV.symm
  refine ⟨hAt, ?_, fun i => marked_fst_aemeasurable (off_aemeasurable c1 c2 s σ i)⟩
  refine mf.aemeasurable.congr ?_
  filter_upwards [ae_restrict_of_ae aB', ae_restrict_mem₀ hAt] with p hp hA
  exact hf p.1 hp p.2 hA

end CriticalFK.P610

#print axioms CriticalFK.P610.free_measurable
