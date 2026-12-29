import CriticalFK.P1096Geometry
import CriticalFK.P1096Interfaces
import CriticalFK.P1150ArcMeas
import CriticalFK.P1150Push

/-! The marked parent, built from an admissible pair which already lives on
the standard Borel code space. All samplewise statements are supplied by
BoundaryComparison on that space itself. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801 P1096

variable {U V : Window}

/-- The success event: active contained cells, a gap of the chosen sign, a
proper arc, and no containment. Every clause is Borel. -/
def good (O : Window) (c d : ℝ) (S : Set (ℕ → Bool)) (s t : Address) (j : ℤ) (b : Bool) :
    Set (Code U V) :=
  {x | x ∈ cellEvent O {x : Code U V | x.2.2 ∈ S} (fun x => diskHierarchy U c x.1)
      (fun x => diskHierarchy V d x.2.1) s t ∧
    (nodeWindow (diskHierarchy U c x.1) s, nodeWindow (diskHierarchy V d x.2.1) t) ∈ ArcBorel ∧
    ¬ nodeWindow (diskHierarchy V d x.2.1) t ≤ nodeWindow (diskHierarchy U c x.1) s ∧
    2 * heightGap ≤ orientation b *
      (nodeHeight (diskHierarchy V d x.2.1) t - (j : ℝ) * commonPeriod -
        nodeHeight (diskHierarchy U c x.1) s)}

theorem prod_meas {A B C : Type*} (m : MeasurableSpace A) [MeasurableSpace B] [MeasurableSpace C]
    {f : A → B} {g : A → C} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (f a, g a) := hf.prodMk hg

theorem meas_le_window : MeasurableSet {p : Window × Window | p.1 ≤ p.2} := by
  have := P223.window_standardBorel
  have he : {p : Window × Window | p.1 ≤ p.2} = {p | p.1 ⊓ p.2 = p.1} := by
    ext p; exact (inf_eq_left (a := p.1) (b := p.2)).symm
  rw [he]
  exact measurableSet_eq_fun (f := fun p : Window × Window => p.1 ⊓ p.2) (g := Prod.fst)
    Lib.N2_3.measurable_inf_window measurable_fst

/-- The two addressed cells with their heights and activity. -/
def cells (c d : ℝ) (s t : Address) (x : Code U V) : ParentCode × ParentCode :=
  (nodeCode U c s x.1, nodeCode V d t x.2.1)

/-- The full joint record of the two cells on the code space. -/
@[reducible] def joint (c d : ℝ) (s t : Address) : MeasurableSpace (Code U V) :=
  jointCellRecord (codeFlags U V) U V (fun x => x.1) (fun x => x.2.1)
    (fun x => diskHierarchy U c x.1) (fun x => diskHierarchy V d x.2.1) s t

theorem measurable_cells (c d : ℝ) (s t : Address) :
    Measurable[joint c d s t] (cells (U := U) (V := V) c d s t) := by
  have h1 : Measurable[joint c d s t] fun x : Code U V => nodeCode U c s x.1 := by
    rw [measurable_iff_comap_le]
    exact ((le_sup_left.trans le_sup_left).trans le_sup_right).trans le_sup_left
  have h2 : Measurable[joint c d s t] fun x : Code U V => nodeCode V d t x.2.1 := by
    rw [measurable_iff_comap_le]
    exact (le_sup_left.trans le_sup_left).trans le_sup_right
  exact prod_meas (joint c d s t) h1 h2

/-- The geometric part of the success event, on the cells. -/
def geo (O : Window) (j : ℤ) (b : Bool) : Set (ParentCode × ParentCode) :=
  {p | p.1.2 = true ∧ p.2.2 = true ∧ p.1.1.1 ≤ O ∧ p.2.1.1 ≤ O ∧ (p.1.1.1, p.2.1.1) ∈ ArcBorel ∧
    ¬ p.2.1.1 ≤ p.1.1.1 ∧
    2 * heightGap ≤ orientation b * (p.2.1.2 - (j : ℝ) * commonPeriod - p.1.1.2)}

theorem meas_geo (O : Window) (j : ℤ) (b : Bool) : MeasurableSet (geo O j b) := by
  have a1 : Measurable fun p : ParentCode × ParentCode => p.1.1.1 := by fun_prop
  have a2 : Measurable fun p : ParentCode × ParentCode => p.2.1.1 := by fun_prop
  have a3 : Measurable fun p : ParentCode × ParentCode => p.1.1.2 := by fun_prop
  have a4 : Measurable fun p : ParentCode × ParentCode => p.2.1.2 := by fun_prop
  have a5 : Measurable fun p : ParentCode × ParentCode => p.1.2 := by fun_prop
  have a6 : Measurable fun p : ParentCode × ParentCode => p.2.2 := by fun_prop
  refine (measurableSet_eq_fun a5 measurable_const).inter
    ((measurableSet_eq_fun a6 measurable_const).inter
    (((a1.prodMk measurable_const) meas_le_window).inter
    (((a2.prodMk measurable_const) meas_le_window).inter
    (((a1.prodMk a2) measurableSet_arcBorel).inter
    (((a2.prodMk a1) meas_le_window).compl.inter ?_)))))
  exact measurableSet_le measurable_const
    (measurable_const.mul ((a4.sub measurable_const).sub a3))

theorem good_eq (O : Window) (c d : ℝ) (S : Set (ℕ → Bool)) (s t : Address) (j : ℤ) (b : Bool) :
    good (U := U) (V := V) O c d S s t j b =
      {x | x.2.2 ∈ S} ∩ cells c d s t ⁻¹' geo O j b := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩

/-- Everything which the output record retains. -/
abbrev Readout (U : Window) : Type := (ParentCode × ParentCode) × Fld U × Bool

theorem exists_sample {O : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hOU : O ≤ U) (hOV : O ≤ V) (hb : BoundaryComparison) {c d : ℝ}
    (P : Measure (Code U V)) (S : Set (ℕ → Bool)) (hS : MeasurableSet S)
    (hp : AdmissiblePair
      (MeasurableSpace.comap (fun x : Code U V => diskHierarchy U c x.1) inferInstance)
      (MeasurableSpace.comap (fun x : Code U V => diskHierarchy V d x.2.1) inferInstance)
      (codeFlags U V) P U V O c d (fun x => x.1) (fun x => x.2.1)
      (fun x => diskHierarchy U c x.1) (fun x => diskHierarchy V d x.2.1) {x | x.2.2 ∈ S})
    (hlaw : P.map (fun x => x.1) = gffLaw U (fun _ => c)) (s t : Address) (j : ℤ) (b : Bool)
    (hal : ∀ᵐ x ∂P, x.2.2 ∈ S → restrictField O x.2.1 =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O x.1))
    (hJ : ∀ᵐ x ∂P, (diskHierarchy V d x.2.1).active t →
      Bornology.IsBounded (points (nodeWindow (diskHierarchy V d x.2.1) t)) ∧
      JordanDisk (onSphere (nodeWindow (diskHierarchy V d x.2.1) t)))
    (hpos : 0 < P (good O c d S s t j b)) : ∃ X : ParentSample, 0 < X.P X.G := by
  have hw := P223.window_standardBorel
  have hsU : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hsV : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hpr := hp.probability
  obtain ⟨g, v, ⟨hrec, hmean⟩, hcomp⟩ := (hb.2 _ _ _ _ P U V O hU hV c d _ _ _ _ _ hp).2 s t
  let ρ : Code U V → Readout U := fun x =>
    (cells c d s t x, g x, decide (x ∈ good O c d S s t j b))
  have hgoodm : MeasurableSet[joint c d s t] (good (U := U) (V := V) O c d S s t j b) := by
    rw [good_eq]
    refine MeasurableSet.inter ?_ (measurable_cells c d s t (meas_geo O j b))
    exact (le_sup_left.trans le_sup_left : codeFlags U V ≤ joint c d s t) _ ⟨S, hS, rfl⟩
  have hρ : MeasurableSpace.comap ρ inferInstance ≤ joint c d s t := by
    rw [← measurable_iff_comap_le]
    have h3 : Measurable[joint c d s t]
        fun x : Code U V => decide (x ∈ good O c d S s t j b) := by
      refine @measurable_to_bool _ (joint c d s t) _ ?_
      have he : (fun x : Code U V => decide (x ∈ good O c d S s t j b)) ⁻¹' {true} =
          good O c d S s t j b := by ext x; simp
      rw [he]; exact hgoodm
    exact prod_meas (joint c d s t) (measurable_cells c d s t)
      (prod_meas (joint c d s t) hrec.gm h3)
  have hread : ∀ {Z : Type} [MeasurableSpace Z] {f : Readout U → Z}, Measurable f →
      Measurable[MeasurableSpace.comap ρ inferInstance] fun x => f (ρ x) := fun hf =>
    hf.comp (comap_measurable ρ)
  have hQE : Measurable fun r : Readout U => r.1.1.1.1 ⊓ r.1.2.1.1 :=
    Lib.N2_3.measurable_inf_window.comp
      ((show Measurable fun r : Readout U => r.1.1.1.1 by fun_prop).prodMk
        (show Measurable fun r : Readout U => r.1.2.1.1 by fun_prop))
  have hsub : good O c d S s t j b ⊆ cellEvent O {x : Code U V | x.2.2 ∈ S}
      (fun x => diskHierarchy U c x.1) (fun x => diskHierarchy V d x.2.1) s t := fun x hx => hx.1
  have hfull : FullRecordOn (MeasurableSpace.comap ρ inferInstance) P U (good O c d S s t j b)
      (fun x => x.1) g (fun x => (nodeCode U c s x.1).1.1 ⊓
        nodeWindow (diskHierarchy V d x.2.1) t) := by
    refine ⟨hρ.trans hrec.le, measurable_fst,
      hread (f := fun r => r.2.1) (by fun_prop), hread hQE, ?_, ?_, ?_⟩
    · refine ⟨{r | r.2.2 = true}, measurableSet_eq_fun (by fun_prop) measurable_const, ?_⟩
      ext x
      simp [ρ]
    · exact ae_of_all _ fun x hx => (inf_le_left.trans (hsub hx).2.2.2.1).trans hOU
    · exact fun E hE hEG φ => hrec.cond E (hρ _ hE) (hEG.trans hsub) φ
  refine ⟨{
    Ω := Code U V, P := P, U := U, bounded := hU, c := c, s := s, h := fun x => x.1,
    measurable_h := measurable_fst, law_h := hlaw,
    record := MeasurableSpace.comap ρ inferInstance,
    countable_record := MeasurableSpace.CountablyGenerated.comap ρ,
    parent := fun x => nodeCode U c s x.1,
    measurable_parent := hread (f := fun r => r.1.1) (by fun_prop),
    parent_spec := ae_of_all _ fun _ => rfl,
    G := good O c d S s t j b,
    E := fun x => nodeWindow (diskHierarchy V d x.2.1) t,
    e := fun x => nodeHeight (diskHierarchy V d x.2.1) t - (j : ℝ) * commonPeriod,
    g := g, v := v, σ := orientation b, sign := orientation_sign b,
    measurable_E := hread (f := fun r => r.1.2.1.1) (by fun_prop),
    measurable_e := hread (f := fun r => r.1.2.1.2 - (j : ℝ) * commonPeriod) (by fun_prop),
    full := hfull,
    active := ae_of_all _ fun x hx => (hsub hx).2.1,
    mean := ?_, bounds := ?_, trace := ?_, arc := ?_,
    not_contained := ae_of_all _ fun x hx => hx.2.2.1 }, hpos⟩
  · filter_upwards [hmean] with x hx hG
    exact hx (hsub hG)
  · filter_upwards [hcomp, hal] with x hx hxa hG
    have h1 := (hx (hsub hG) ⟨hOU, hOV, j, hxa (hsub hG).1⟩).1
    exact ⟨hG.2.2.2, fun z hz => signed_bounds (orientation_sign b) hG.2.2.2 (h1 z hz)⟩
  · filter_upwards [hcomp, hal] with x hx hxa hG
    exact (hx (hsub hG) ⟨hOU, hOV, j, hxa (hsub hG).1⟩).2
  · filter_upwards [hJ] with x hx hG
    obtain ⟨h1, h2⟩ := hx (hsub hG).2.2.1
    exact (arcBorel_iff h1 h2).1 hG.2.1

#print axioms exists_sample

end CriticalFK.P1150
