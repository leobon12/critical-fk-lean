import CriticalFK.P231LineGood
import CriticalFK.P231Clause

/-! P231: at every node of the tree the pair (marks, field) is good: the exploration is regular and scales correctly. This is one measurable
set of quadruples (constant, marks, field) to which the second clause of `JumpNodes` applies. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S44 (IsTour crit chordField GoodMarks zeroLaw)
open P100 (Fine2)

/-- An exploration is regular in the sense of P100. -/
theorem tour_fine {h : HField} {g : Geometry} (H : IsTour h g) (h0 : S44.trunkAt h 0 = 0) : Fine2 g := by
  refine ⟨⟨⟨H.full.1, H.full.2⟩, ?_, H.driver.1, H.driver.2, H.trace⟩, fun n n' a a' s h1 h2 => ?_⟩
  · rw [(H.off 0 fun ⟨j, a, b, _, hm⟩ => absurd hm.1 not_lt_bot).1, H.clock.2.2.1, H.trunk, h0]
  · obtain ⟨m, -, T⟩ := H.tours n a s h1
    obtain ⟨m', -, T'⟩ := H.tours n' a' s h2
    exact (exc_clock H h1 h2 ⟨T.lt.le, le_rfl⟩ ⟨T'.lt.le, le_rfl⟩ rfl).1

theorem tour_proper {h : HField} {g : Geometry} (H : IsTour h g) : Proper g := fun n a b hn => by
  obtain ⟨m, -, T⟩ := H.tours n a b hn
  exact T.lt

/-- A good field of the half-plane. -/
structure GoodField (h : HField) : Prop where
  scale : AllScale h
  fine : Fine2 (crit h)
  proper : Proper (crit h)

theorem ae_goodField (h1 : S10.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) :
    ∀ᵐ h ∂zeroLaw, GoodField h := by
  filter_upwards [ae_allScale h1 ht he hu, (S44.crit_spec he).2.2, ht.2.2.2] with h a b c
  exact ⟨a, tour_fine b c.2.2.2.2.1, tour_proper b⟩

/-! ## The chord fields for all marks together -/

abbrev Quad : Type := ℝ × ℂ × ℂ × Fld dWin

theorem measurableSet_marks : MeasurableSet {p : ℝ × ℂ × ℂ | GoodMarks p.2.1 p.2.2} :=
  (P91.measurableSet_circle.preimage measurable_snd.fst).inter ((P91.measurableSet_circle.preimage measurable_snd.snd).inter
    (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)

/-- Constant and marks. -/
abbrev MarkSp : Type := {p : ℝ × ℂ × ℂ // GoodMarks p.2.1 p.2.2}

def mkMap (p : MarkSp) (z : ℂ) : ℂ := P110.Mo p.1.2.1 (P101.mid p.1.2.1 p.1.2.2) z

theorem mkMap_conf (p : MarkSp) : MoT.Conf (mkMap p) hWin dWin := mo_conf p.2

theorem measurable_mkMap (z : ℂ) : Measurable fun p : MarkSp => mkMap p z := by
  have hx : Measurable fun p : MarkSp => p.1.2.1 := measurable_subtype_coe.snd.fst
  have hy : Measurable fun p : MarkSp => p.1.2.2 := measurable_subtype_coe.snd.snd
  have hm : Measurable fun p : MarkSp => P101.mid p.1.2.1 p.1.2.2 := P101.measurable_mid.comp (hx.prodMk hy)
  unfold mkMap P110.Mo
  exact ((hx.mul hm).mul ((hm.mul_const z).add_const 1)).div (hm.const_add z)

theorem measurable_chordFam : Measurable fun q : Fld dWin × MarkSp => chordField q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.1 := by
  have h : Measurable fun q : Fld dWin × MarkSp => pullAdd hWin (mkMap q.2) (fun _ => -q.2.1.1) q.1 :=
    N29_2.measurable_pullAdd_chartFamily mkMap (fun p _ => -p.1.1) (fun p => (mkMap_conf p).diff) (fun p => (mkMap_conf p).inj)
      (fun p => (mkMap_conf p).maps) (fun z _ => measurable_mkMap z) (fun _ => continuousOn_const)
      (fun _ _ => measurable_subtype_coe.fst.neg)
  have e : (fun q : Fld dWin × MarkSp => chordField q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.1) =
      fun q => pullAdd hWin (mkMap q.2) (fun _ => -q.2.1.1) q.1 := funext fun q => chord_eq _ q.2.2 _
  rw [e]; exact h

/-- **The good quadruples** contain a measurable set which every pair of fixed marks fills. -/
theorem exists_goodQuad (h1 : S10.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport) :
    ∃ R : Set Quad, MeasurableSet R ∧ (∀ b x y, GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) ∧
      ∀ b x y J, GoodMarks x y → (b, x, y, J) ∈ R → GoodField (chordField b x y J) := by
  have h0 := ae_goodField h1 ht he hu
  let N := toMeasurable zeroLaw {h | ¬ GoodField h}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : zeroLaw N = 0 := by rw [measure_toMeasurable]; exact h0
  let S : Set Quad := {p | GoodMarks p.2.1 p.2.2.1}
  have hS : MeasurableSet S :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst) : Measurable fun p : Quad => (p.1, p.2.1, p.2.2.1))
      measurableSet_marks
  let r : S → Fld dWin × MarkSp := fun p => (p.1.2.2.2, ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.snd.snd.prodMk (Measurable.subtype_mk
    (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.fst.prodMk measurable_subtype_coe.snd.snd.fst)))
  let B : Set S := (fun p : S => chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) ⁻¹' N
  have hB : MeasurableSet B := (measurable_chordFam.comp hr) hN
  refine ⟨(Subtype.val '' B)ᶜ, (hS.subtype_image hB).compl, fun b x y hg => ?_, fun b x y J hg hR => ?_⟩
  · have h3 : ∀ᵐ h ∂zeroLaw, h ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    obtain ⟨m, e⟩ := hq.2.1 b x y hg
    have e' : Measure.map (chordField b x y) (S44.levelLaw b) = zeroLaw := e
    rw [← e'] at h3
    refine (ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_
    rintro ⟨p, hp, e2⟩
    refine hJ ?_
    have h4 : chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∈ N := hp
    rw [e2] at h4; exact h4
  · by_contra hn
    exact hR ⟨⟨(b, x, y, J), hg⟩, subset_toMeasurable _ _ hn, rfl⟩

end CriticalFK.P231
