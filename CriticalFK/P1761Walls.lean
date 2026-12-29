import CriticalFK.P1761Germ
import CriticalFK.P545Walls

/-! P1761: `SmallDisks` and `WallRule` from two facts about the auxiliary field alone (`SmallWalls`, `WallCode`) and one about the
surface (`DisksAreWalls`: near z the positive disks are the whole walls). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1586

/-- The side of a wall which `S16.WholeWallAround` speaks of. -/
def wallSide (W : S10.Wall) (side : Bool) : Set ST1.Sphere := W.side (if side then .left else .right)

/-- Code of a closed set: which ball unions it meets. -/
def codeOf (C : Set ST1.Sphere) : Code := fun i => decide (C ∩ ballUnion i).Nonempty

/-- Every point has arbitrarily small whole walls around it. -/
def SmallWalls : Prop := ∀ z : ℂ, ∀ᵐ J ∂S10.auxiliaryLaw, ∀ n, P545.Walled {z} (win z n) J

/-- The place of the outermost whole wall around z in a small ball is a Borel function of the field in this ball. -/
def WallCode : Prop :=
  ∀ (z : ℂ) (n : ℕ), ∃ ω : S10.LocalAuxiliaryField (win z n) → Code, Measurable ω ∧ ∀ᵐ J ∂S10.auxiliaryLaw, ∀ W side,
    S16.WholeWallAround (0,J) {z} (win z n) W side →
    (∀ W' side', S16.WholeWallAround (0,J) {z} (win z n) W' side' → closure (wallSide W' side') ⊆ closure (wallSide W side)) →
      codeOf (closure (wallSide W side)) = ω (S10.localField (win z n) J)

/-- In small balls around z the positive disks around z are the closed sides of the whole walls around z. -/
def DisksAreWalls : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ z : ℂ,
    ∀ᵐ t ∂surfaceLaw .marks x, ∀ᶠ n in atTop,
      (∀ W side, S16.WholeWallAround (inputFields .marks (fieldInput x t)) {z} (win z n) W side →
        ∃ a, DiskAt z (win z n) (surfaceInput x t.1) a ∧ P598.core .marks (surfaceInput x t.1) a = closure (wallSide W side)) ∧
      ∀ a, DiskAt z (win z n) (surfaceInput x t.1) a →
        ∃ W side, S16.WholeWallAround (inputFields .marks (fieldInput x t)) {z} (win z n) W side ∧
          P598.core .marks (surfaceInput x t.1) a = closure (wallSide W side)

/-- Cores decrease along the tree. -/
theorem core_mono {v : SurfaceInput} {a b : S12.Address} (ha : a ≠ []) (h : a <+: b) :
    P598.core .marks v b ⊆ P598.core .marks v a := by
  obtain ⟨r, rfl⟩ := h
  have hb : a ++ r ≠ [] := by simp [ha]
  refine image_mono (subset_iInter fun n => ?_)
  have hfin : {e : S12.Address | Encodable.encode (r ++ e) < n}.Finite := by
    refine ((finite_lt_nat n).preimage (f := fun e : S12.Address => Encodable.encode (r ++ e)) ?_).subset fun e he => he
    exact fun e _ e' _ h => List.append_cancel_left (Encodable.encode_injective h)
  obtain ⟨m, hm⟩ := (hfin.image Encodable.encode).bddAbove
  refine (iInter_subset _ (m + 1)).trans (closure_mono (iUnion₂_subset fun e he => ?_))
  have he1 : n ≤ Encodable.encode (r ++ e) := by
    by_contra hlt
    have := hm ⟨e, not_le.1 hlt, rfl⟩
    exact absurd he.1 (by omega)
  have e1 : P598.below' (a ++ r) e = P598.below' a (r ++ e) := by rw [below_ne hb, below_ne ha, List.append_assoc]
  rw [e1]
  exact subset_biUnion_of_mem (u := fun e => P598.placed v (P598.below' a e)) (show r ++ e ∈ _ from ⟨he1, e1 ▸ he.2⟩)

section law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- What holds for almost every auxiliary field holds for that of a surface. -/
theorem painted_aux (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {p : S10.AuxiliaryField → Prop}
    (h : ∀ᵐ J ∂S10.auxiliaryLaw, p J) : ∀ᵐ s ∂painted (inputLaw x), p (inputFields .marks s).2 := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6)
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have h1 : ∀ᵐ F ∂P701.fieldsLaw x, p F.2 :=
    (P701.fieldsLaw_ac hC h6 hi hx).ae_le (Measure.quasiMeasurePreserving_snd.ae h)
  rw [P701.fieldsLaw, painted_eq hC h6 hx] at h1
  exact ae_of_ae_map fields_measurable.aemeasurable h1

theorem fieldInput_aem (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) :
    AEMeasurable (fieldInput x) (surfaceLaw .marks x) :=
  (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6) .free Ω x hx .marks (by decide)).2.2.1

theorem lower_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {p : FieldInput → Prop}
    (h : ∀ᵐ s ∂painted (inputLaw x), p s) : ∀ᵐ t ∂surfaceLaw .marks x, p (fieldInput x t) := by
  rw [← painted_eq hC h6 hx] at h
  exact ae_of_ae_map (fieldInput_aem hC h6 hx) h

theorem lift_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {p : FieldInput → Prop}
    (hm : MeasurableSet {s | p s}) (h : ∀ᵐ t ∂surfaceLaw .marks x, p (fieldInput x t)) : ∀ᵐ s ∂painted (inputLaw x), p s := by
  rw [← painted_eq hC h6 hx]
  exact (ae_map_iff (fieldInput_aem hC h6 hx) hm).2 h

end law

theorem smallDisks_of (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (h1 : SmallWalls) (h2 : DisksAreWalls) : SmallDisks := by
  intro Ω _ x hx
  refine .of_forall fun z => ?_
  have hm : MeasurableSet {v : SurfaceInput | ∀ n, ∃ a, DiskAt z (win z n) v a} := by
    simp only [ofPred_forall, ofPred_exists]
    exact .iInter fun n => .iUnion fun a => disk_meas z _ a
  have key : ∀ᵐ s ∂painted (inputLaw x), ∀ n, ∃ a, DiskAt z (win z n) s.1 a := by
    refine lift_ae hC h6 hx (measurable_fst hm) ?_
    filter_upwards [h2 Ω x hx z, lower_ae hC h6 hx (painted_aux hC h6 hx (h1 z))] with t hs hw n
    obtain ⟨m, hm, hnm⟩ := (hs.and (eventually_ge_atTop n)).exists
    obtain ⟨W, side, hW⟩ := hw m
    obtain ⟨a, ha, -⟩ := hm.1 W side hW
    exact ⟨a, disk_mono (Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hnm))) ha⟩
  have h3 := (ae_map_iff measurable_fst.aemeasurable hm).2 key
  rwa [show (painted (inputLaw x)).map Prod.fst = inputLaw x from painted_marginal hC h6 hx] at h3

theorem top_set (z : ℂ) (U : Window) (a : S12.Address) : MeasurableSet {v : SurfaceInput | IsTop z U v a} := by
  have e : {v : SurfaceInput | IsTop z U v a} =
      {v | DiskAt z U v a} ∩ ⋂ b, ⋂ (_ : b <+: a), ⋂ (_ : b ≠ a), {v | DiskAt z U v b}ᶜ := by
    ext v; simp [IsTop]
  rw [e]
  exact (disk_meas z U a).inter (.iInter fun b => .iInter fun _ => .iInter fun _ => (disk_meas z U b).compl)

theorem wallRule_of (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (h1 : WallCode) (h2 : DisksAreWalls) (h3 : Nested) : WallRule := by
  intro Ω _ x hx
  filter_upwards [h3 Ω x hx] with z hn
  choose ω hω hcode using h1 z
  have hωm : ∀ n, Measurable fun l : S15.LocalPair (win z n) => ω n l.2 := fun n => (hω n).comp measurable_snd
  refine ⟨fun n l => ω n l.2, hωm, ?_⟩
  refine lift_ae hC h6 hx ?_ ?_
  · have hloc (n : ℕ) : Measurable (loc (win z n)) := (P589.localFields_measurable _).comp fields_measurable
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    refine .iUnion fun N => .iInter fun n => .iInter fun _ => .iInter fun a => ?_
    have h4 : MeasurableSet {s : FieldInput | coreCode s.1 a = ω n (loc (win z n) s).2} :=
      measurableSet_eq_fun ((measurable_pi_apply a).comp (coreCode_measurable.comp measurable_fst)) ((hωm n).comp (hloc n))
    have h5 : MeasurableSet {s : FieldInput | IsTop z (win z n) s.1 a} := measurable_fst (top_set z _ a)
    convert h5.compl.union h4 using 1
    ext s
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or]
  filter_upwards [h2 Ω x hx z, lower_ae hC h6 hx (painted_fst hC h6 hx hn),
    lower_ae hC h6 hx (painted_aux hC h6 hx (ae_all_iff.2 hcode))] with t hs hn hc
  refine hs.mono fun n hs a ha => ?_
  obtain ⟨W, side, hW, hcore⟩ := hs.2 a ha.1
  have h4 := hc n W side hW fun W' side' hW' => by
    obtain ⟨b, hb, hb'⟩ := hs.1 W' side' hW'
    rw [← hb', ← hcore]
    have hT {c} (h : DiskAt z (win z n) (surfaceInput x t.1) c) : DiskAt z ⊤ (surfaceInput x t.1) c := disk_mono (subset_univ _) h
    rcases hn a b (hT ha.1) (hT hb) with h | h
    · exact core_mono ha.1.1 h
    · by_cases e : b = a
      · rw [e]
      · exact absurd hb (ha.2 b h e)
  have h5 : coreCode (fieldInput x t).1 a = codeOf (P598.core .marks (surfaceInput x t.1) a) := rfl
  rw [h5, hcore, h4]
  rfl

end CriticalFK.P1761
#print axioms CriticalFK.P1761.smallDisks_of
#print axioms CriticalFK.P1761.wallRule_of
