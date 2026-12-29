import CriticalFK.P475Test
import CriticalFK.P463Inc
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsField
import CriticalFK.S44StatementsMap

/-! P475, part 6: **one child is a Borel function of the marked disk and the exploration**, up to null sets, for every law of the marked disk
with good marks: whether it exists, its sign, its rooted disk, and the scalar field in its chart. The tools are the measurable families of
regions `P463.Rgn`, `P463.Smp`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05 P463

abbrev Cs := MarkedD × Geometry

/-! ## Functions on measurable parts -/

theorem ext_ae {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {M : Measure X} {S : Set X} (mS : MeasurableSet S) (z0 : Z) {F : S → Z}
    (h : AEMeasurable F (M.comap ((↑) : S → X))) :
    ∃ f : X → Z, Measurable f ∧ ∀ᵐ x ∂M, ∀ hx : x ∈ S, f x = F ⟨x, hx⟩ := by
  let G : X → Z := fun x => if hx : x ∈ S then F ⟨x, hx⟩ else z0
  have e : (fun x : S => G x) = F := funext fun x => by simp only [G, dite_eq_left x.2]
  have h1 : AEMeasurable G (M.restrict S) := by
    rw [← map_comap_subtype_coe mS]
    exact (MeasurableEmbedding.subtype_coe mS).aemeasurable_map_iff.2 (by show AEMeasurable (fun x : S => G x) _; rw [e]; exact h)
  refine ⟨h1.mk G, h1.measurable_mk, ?_⟩
  have h2 := (ae_restrict_iff' mS).1 h1.ae_eq_mk
  filter_upwards [h2] with x hx hS
  rw [← hx hS]; simp only [G, dite_eq_left hS]

theorem ext_two {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {M : Measure X} {S : Set X} (mS : MeasurableSet S) (z0 : Z) {Q : S → Prop}
    (mQ : MeasurableSet {x | Q x}) {F : {x // Q x} → Z} (h : AEMeasurable F ((M.comap ((↑) : S → X)).comap ((↑) : {x // Q x} → S))) :
    ∃ f : X → Z, Measurable f ∧ ∀ᵐ x ∂M, ∀ (hx : x ∈ S) (hq : Q ⟨x, hx⟩), f x = F ⟨⟨x, hx⟩, hq⟩ := by
  obtain ⟨f1, m1, h1⟩ := ext_ae (S := {x | Q x}) mQ z0 h
  obtain ⟨f2, m2, h2⟩ := ext_ae mS z0 (M := M) (F := f1) m1.aemeasurable
  refine ⟨f2, m2, ?_⟩
  have h3 : ∀ᵐ x ∂M.restrict S, ∀ (hx : x ∈ S) (hq : Q ⟨x, hx⟩), f1 ⟨x, hx⟩ = F ⟨⟨x, hx⟩, hq⟩ := by
    rw [← map_comap_subtype_coe mS]
    refine (MeasurableEmbedding.subtype_coe mS).ae_map_iff.2 (h1.mono fun x hx _ hq => hx hq)
  filter_upwards [(ae_restrict_iff' mS).1 h3, h2] with x a b hx hq
  rw [b hx, a hx hx hq]

/-! ## The child -/

/-- The number `n` is a child of the sample. -/
def Has (n : ℕ) (p : Cs) : Prop := (rawCut 2 p.1 p.2 n).isSome

/-- Borel data of the child number `n`: existence, change of the constant, disk, field. -/
structure Data (n : ℕ) (M : Measure Cs) where
  V : Set Cs
  k : Cs → ℝ
  h : Cs → S05.D
  T : Fld dWin × Cs → Fld dWin
  mV : MeasurableSet V
  mc : Measurable k
  mh : Measurable h
  mT : Measurable T
  spec : ∀ᵐ p ∂M, (Has n p ↔ p ∈ V) ∧ ∀ x, rawCut 2 p.1 p.2 n = some x → (∀ b, S44.cutConst b x = b + k p) ∧
    (pinchChild 2 p.1 p.2 x).disk = h p ∧ ∀ J, T (J, p) = pullAdd dWin x.chart (fun _ => 0) J
  C : Cs → ℂ → ℂ
  conf : ∀ p, MoT.Conf (C p) dWin dWin
  mch : ∀ z ∈ points dWin, Measurable fun p => C p z
  chart : ∀ᵐ p ∂M, ∀ x, rawCut 2 p.1 p.2 n = some x → x.chart = C p

theorem measurableSet_marks : MeasurableSet {d : MarkedD | P112.Marks d} := by
  have h1 : Measurable fun d : MarkedD => d.1.2 := measurable_snd.comp measurable_fst
  have e : {d : MarkedD | P112.Marks d} = {d | ‖d.1.2‖ = 1} ∩ ({d | ‖d.2‖ = 1} ∩ {d | d.1.2 = d.2}ᶜ) := by
    ext d; exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact (measurableSet_eq_fun h1.norm measurable_const).inter ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
    (measurableSet_eq_fun h1 measurable_snd).compl)

theorem chart_id : MoT.Conf (fun z : ℂ => z) dWin dWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩

theorem const_add (b : ℝ) (x : PinchDisk S05.D) : S44.cutConst b x = b + S44.cutConst 0 x := by
  unfold S44.cutConst; split_ifs <;> ring

theorem exists_data (H : S44.CritMap_exists) {κ : Measure MarkedD} [IsFiniteMeasure κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) (n : ℕ) :
    Nonempty (Data n (κ.prod S44.critLaw)) := by
  have := S44.critLaw_prob
  set M := κ.prod S44.critLaw with hM
  have hae : ∀ᵐ p ∂M, P112.Marks p.1 ∧ P106.Gen p.2 ∧ Continuous p.2.force ∧ P106.Uq p.2 := by
    have a1 := (Measure.quasiMeasurePreserving_fst (μ := κ) (ν := S44.critLaw)).ae hκ
    have a2 := (Measure.quasiMeasurePreserving_snd (μ := κ) (ν := S44.critLaw)).ae ((S44.critLaw_fine H).and S44.critLaw_steady)
    filter_upwards [a1, a2] with p h1 h2
    refine ⟨h1, h2.1.gen, h2.2.2, fun n m hn hm _ he => ?_⟩
    exact h2.1.uniq n m _ _ _ (P106.exc_iff.2 ⟨hn, rfl, rfl⟩) (P106.exc_iff.2 ⟨hm, rfl, he.symm⟩)
  obtain ⟨S, h0, mS, hS⟩ := hae.exists_measurable_mem
  have := finite_sub (μ := M) mS
  let R : Smp S := ⟨fun p => p.1.1, fun p => p.1.2, measurable_fst.comp measurable_subtype_coe, measurable_snd.comp measurable_subtype_coe,
    fun p => (hS p p.2).1, fun p => (hS p p.2).2.1⟩
  have emb := MeasurableEmbedding.subtype_coe mS
  have mv := R.Vd_meas n
  have fin2 := finite_sub (μ := M.comap ((↑) : S → Cs)) mv
  -- the disk
  obtain ⟨h, mh, hh⟩ := ext_two (M := M) mS ((S04.diskState 2 0, 0) : S05.D) mv
    (F := fun x : {x // R.Vd n x} => (R.dk 2 n x, R.PN 2 n x)) ((R.dk_meas 2 n).aemeasurable.prodMk (R.PN_meas 2 n _))
  -- the constant
  have hs : NullMeasurableSet {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} (M.comap ((↑) : S → Cs)) := by
    by_cases hq : rationalPoint n ∈ IGBlueprint.D
    · have e : {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} = {x | R.Vd n x} ∩ R.SL n := by
        ext x; exact and_congr_right fun hv => R.side_iff (hS x x.2).2.2.1 (hS x x.2).2.2.2 (R.ct_pos hv)
      rw [e]; exact mv.nullMeasurableSet.inter (R.SL_null hq _)
    · have e : {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} = ∅ := eq_empty_of_forall_notMem fun x h => hq h.1.1
      rw [e]; exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨A, mA, eA⟩ := hs
  obtain ⟨k, mk, hk⟩ := ext_ae (M := M) mS (0 : ℝ) (F := fun x : S => if x ∈ {x | R.Pos n x} then
      (if x ∈ A then - 2 * S10.heightGap else 2 * S10.heightGap) else 0)
    (Measurable.ite (R.Pos_meas n) (Measurable.ite mA measurable_const measurable_const) measurable_const).aemeasurable
  have hA : ∀ᵐ p ∂M, ∀ hx : p ∈ S, ((⟨p, hx⟩ : S) ∈ A ↔ R.Vd n ⟨p, hx⟩ ∧ birthSide p.1 p.2 (rationalPoint n) = true) := by
    have h3 : ∀ᵐ p ∂M.restrict S, ∀ hx : p ∈ S, ((⟨p, hx⟩ : S) ∈ A ↔ R.Vd n ⟨p, hx⟩ ∧ birthSide p.1 p.2 (rationalPoint n) = true) := by
      rw [← map_comap_subtype_coe mS]
      exact emb.ae_map_iff.2 (eA.mono fun x hx _ => iff_of_eq hx.symm)
    filter_upwards [(ae_restrict_iff' mS).1 h3] with p hp hx using hp hx hx
  -- the chart
  let V : Set Cs := ((↑) : S → Cs) '' {x | R.Vd n x}
  have mV : MeasurableSet V := emb.measurableSet_image.2 mv
  let C : Cs → ℂ → ℂ := fun p => if hp : ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ then componentChart (R.U n ⟨p, hp.1⟩) else fun z => z
  have hC : ∀ p, MoT.Conf (C p) dWin dWin := by
    intro p
    by_cases hp : ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩
    · have k := (R.rgnU n).cht ⟨⟨p, hp.1⟩, hp.2⟩
      simp only [C, dite_eq_left hp]
      exact P100.Cht.conf k ((R.rgnU n).sub ⟨⟨p, hp.1⟩, hp.2⟩)
    · simp only [C, dite_eq_right hp]; exact chart_id
  have mC : ∀ z ∈ points dWin, Measurable fun p => C p z := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := (P88.mem_disk.1 hz).le
    have k1 : Measurable fun x : {x // R.Vd n x} => componentChart (R.U n x) z := (R.rgnU n).chart_meas measurable_const fun _ => hz1
    have k2 : Measurable fun x : S => if hv : x ∈ {x | R.Vd n x} then componentChart (R.U n x) z else z :=
      Measurable.dite (f := fun x : {x | R.Vd n x} => componentChart (R.U n x) z) (g := fun _ => z) k1 measurable_const mv
    have k3 := Measurable.dite (s := S) (f := fun x : S => if hv : x ∈ {x | R.Vd n x} then componentChart (R.U n x) z else z)
      (g := fun _ => z) k2 measurable_const mS
    convert k3 using 2 with p
    by_cases hx : p ∈ S
    · by_cases hv : R.Vd n ⟨p, hx⟩
      · simp only [C, dite_eq_left (show ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ from ⟨hx, hv⟩), dite_eq_left hx, dite_eq_left (show (⟨p, hx⟩ : S) ∈ {x | R.Vd n x} from hv)]
      · simp only [C, dite_eq_right (show ¬ ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ from fun h => hv h.2), dite_eq_left hx,
          dite_eq_right (show ¬ (⟨p, hx⟩ : S) ∈ {x | R.Vd n x} from hv)]
    · simp only [C, dite_eq_right (show ¬ ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ from fun h => hx h.1), dite_eq_right hx]
  have mT := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin) C (fun _ _ => 0) (fun p => (hC p).diff)
    (fun p => (hC p).inj) (fun p => (hC p).maps) mC (fun _ => continuousOn_const) fun _ _ => measurable_const
  refine ⟨⟨V, k, h, _, mV, mk, mh, mT, ?_, C, hC, mC, ?_⟩⟩
  swap
  · filter_upwards [mem_ae_iff.2 h0] with p hp x hx
    rw [show rawCut 2 p.1 p.2 n = if R.Vd n ⟨p, hp⟩ then some (R.cutOf 2 n ⟨p, hp⟩) else none from R.raw_eq 2 n ⟨p, hp⟩] at hx
    by_cases hv : R.Vd n ⟨p, hp⟩
    · rw [ite_eq_left hv] at hx
      obtain rfl := Option.some.inj hx
      show componentChart (R.U n ⟨p, hp⟩) = C p
      simp only [C, dite_eq_left (show ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ from ⟨hp, hv⟩)]
    · rw [ite_eq_right hv] at hx; exact absurd hx (by simp)
  filter_upwards [hh, mem_ae_iff.2 h0, hk, hA] with p a hp c1 c2
  have er : rawCut 2 p.1 p.2 n = if R.Vd n ⟨p, hp⟩ then some (R.cutOf 2 n ⟨p, hp⟩) else none := R.raw_eq 2 n ⟨p, hp⟩
  have iV : p ∈ V ↔ R.Vd n ⟨p, hp⟩ := by
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hx; exact ⟨⟨p, hp⟩, hx, rfl⟩
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Has
    rw [er, iV]; split_ifs with hv <;> simp [hv]
  · rw [er] at hx
    by_cases hv : R.Vd n ⟨p, hp⟩
    · rw [ite_eq_left hv] at hx
      obtain rfl := Option.some.inj hx
      refine ⟨fun b => ?_, (a hp hv).symm, fun J => ?_⟩
      · rw [const_add, c1 hp]
        congr 1
        have c3 : (⟨p, hp⟩ : S) ∈ A ↔ birthSide p.1 p.2 (rationalPoint n) = true := (c2 hp).trans (and_iff_right hv)
        show (if decide (R.Pos n ⟨p, hp⟩) = true then (if birthSide p.1 p.2 (rationalPoint n) = true then 0 - 2 * S10.heightGap
          else 0 + 2 * S10.heightGap) else 0) = if R.Pos n ⟨p, hp⟩ then (if (⟨p, hp⟩ : S) ∈ A then - 2 * S10.heightGap else 2 * S10.heightGap) else 0
        simp only [c3, decide_eq_true_eq, zero_sub, zero_add, neg_mul]
      · show pullAdd dWin (C p) (fun _ => 0) J = pullAdd dWin (componentChart (R.U n ⟨p, hp⟩)) (fun _ => 0) J
        simp only [C, dite_eq_left (show ∃ hx : p ∈ S, R.Vd n ⟨p, hx⟩ from ⟨hp, hv⟩)]
    · rw [ite_eq_right hv] at hx; exact absurd hx (by simp)

end CriticalFK.P475
