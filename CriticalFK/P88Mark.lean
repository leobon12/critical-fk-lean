import CriticalFK.P88Class
import CriticalFK.P88Moved
import CriticalFK.S04Statements2

/-! P88, part H: the two marks are samples of the boundary measure, so a random
automorphism brings them outside of a bounded interval with positive probability,
given the unmarked surface. Hence restricting to such automorphisms loses nothing. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

/-! ### Translation of null sets -/

theorem null_left (a : DiskAut) (A : Set DiskAut) :
    automorphismLaw ((fun g => autM a g) ⁻¹' A) = 0 ↔ automorphismLaw A = 0 := by
  constructor
  · intro h
    have h1 := (qmp_left (autI a)).preimage_null h
    have e : (fun g => autM (autI a) g) ⁻¹' ((fun g => autM a g) ⁻¹' A) = A := by
      ext g; simp only [mem_preimage, autM_cancel]
    rwa [e] at h1
  · exact fun h => (qmp_left a).preimage_null h

/-- No point of `J` is moved to `p` or `q`. -/
def NoPt (p q : ℂ) (J : Set ℝ) : Set DiskAut := {g | ∀ x ∈ J, autMap g (S04.cayley x) ≠ p ∧ autMap g (S04.cayley x) ≠ q}

theorem aut_inj (h : DiskAut) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (e : autMap h z = autMap h w) : z = w := by
  rw [← autI_autMap h hz, e, autI_autMap h hw]

theorem noMark_iff (h g : DiskAut) (J : Set ℝ) : g ∈ NoMark J ↔ autM h g ∈ NoPt (autMap h 1) (autMap h (-1)) J := by
  have key : ∀ x : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → (autMap (autM h g) (S04.cayley x) = autMap h w ↔ autMap g (S04.cayley x) = w) := by
    intro x w hw
    rw [autM_map h g (cayley_real x).le]
    exact ⟨fun e => aut_inj h (autMap_le g (cayley_real x).le) hw e, fun e => by rw [e]⟩
  exact forall₂_congr fun x _ => and_congr (not_congr (key x 1 (by simp)).symm) (not_congr (key x (-1) (by simp)).symm)

theorem measurable_noPt {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet {q : (ℝ × ℝ) × DiskAut | q.2 ∈ NoPt (S04.cayley q.1.1) (S04.cayley q.1.2) J} := by
  have hC : MeasurableSet ((fun x : ℝ => S04.cayley x) '' J) :=
    hJ.image_of_measurable_injOn measurable_circleMap fun x _ y _ h => cayley_inj h
  have hp : ∀ i : (ℝ × ℝ) → ℝ, Measurable i →
      Measurable fun q : (ℝ × ℝ) × DiskAut => autMap (autI q.2) (S04.cayley (i q.1)) := fun i hi =>
    Measurable.comp (g := fun r : DiskAut × ℂ => autMap r.1 r.2)
      (f := fun q : (ℝ × ℝ) × DiskAut => (autI q.2, S04.cayley (i q.1))) measurable_autMap2
      ((measurable_autI.comp measurable_snd).prodMk (measurable_circleMap.comp (hi.comp measurable_fst)))
  have key : ∀ (g : DiskAut) (y x : ℝ), autMap g (S04.cayley x) = S04.cayley y ↔ S04.cayley x = autMap (autI g) (S04.cayley y) :=
    fun g y x => ⟨fun h => by rw [← h, autI_autMap g (cayley_real x).le], fun h => by rw [h, autMap_autI g (cayley_real y).le]⟩
  have e : {q : (ℝ × ℝ) × DiskAut | q.2 ∈ NoPt (S04.cayley q.1.1) (S04.cayley q.1.2) J} =
      {q | autMap (autI q.2) (S04.cayley q.1.1) ∉ (fun x : ℝ => S04.cayley x) '' J} ∩
        {q | autMap (autI q.2) (S04.cayley q.1.2) ∉ (fun x : ℝ => S04.cayley x) '' J} := by
    ext q
    simp only [NoPt, mem_ofPred_eq, mem_inter_iff, mem_image, not_exists, not_and]
    constructor
    · exact fun h => ⟨fun x hx e => (h x hx).1 ((key _ _ x).2 e), fun x hx e => (h x hx).2 ((key _ _ x).2 e)⟩
    · exact fun h x hx => ⟨fun e => h.1 x hx ((key _ _ x).1 e), fun e => h.2 x hx ((key _ _ x).1 e)⟩
  rw [e]
  exact ((hp Prod.fst measurable_fst) hC.compl).inter ((hp Prod.snd measurable_snd) hC.compl)

/-- The points of the line which are not hit by a moved bounded interval contain an open set. -/
theorem exists_free_open (g : DiskAut) {J : Set ℝ} {u v : ℝ} (hJ : J ⊆ Icc u v) :
    ∃ O : Set ℝ, IsOpen O ∧ O.Nonempty ∧ ∀ y ∈ O, ∀ x ∈ J, autMap g (S04.cayley x) ≠ S04.cayley y := by
  have hc : Continuous fun x : ℝ => S04.cayley x := by
    unfold S04.cayley
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    exact QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have hg : Continuous fun x : ℝ => autMap g (S04.cayley x) :=
    (autMap_cont g).comp_continuous hc fun x => mem_closedBall_zero_iff.2 (cayley_real x).le
  have hK : IsCompact ((fun x : ℝ => autMap g (S04.cayley x)) '' Icc u v) := isCompact_Icc.image hg
  refine ⟨{y | S04.cayley y ∉ (fun x : ℝ => autMap g (S04.cayley x)) '' Icc u v}, hK.isClosed.isOpen_compl.preimage hc, ?_,
    fun y hy x hx e => hy ⟨x, hJ hx, e⟩⟩
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_mat g
  have h1 : ∃ x : ℝ, v < x ∧ c * x + d ≠ 0 := by
    by_cases h : c * (v + 1) + d = 0
    · refine ⟨v + 2, by linarith, fun h2 => ?_⟩
      have hc0 : c = 0 := by linear_combination h2 - h
      have hd0 : d = 0 := by rw [hc0] at h; linarith
      rw [hc0, hd0] at hdet; simp at hdet
    · exact ⟨v + 1, by linarith, h⟩
  obtain ⟨x, hx, hx0⟩ := h1
  refine ⟨(a * x + b) / (c * x + d), ?_⟩
  rintro ⟨x', hx', e⟩
  have e' : autMap (ofMat hdet) (S04.cayley x') = autMap (ofMat hdet) (S04.cayley x) := e.trans (ofMat_edge hdet hx0).symm
  have := cayley_inj (aut_inj _ (cayley_real x').le (cayley_real x).le e')
  rw [this] at hx'
  exact absurd hx'.2 (not_le.2 hx)

/-! ### The resampling -/

theorem chg_mark (γ a b : ℝ) (k : HField) : chg γ hWin (S33P1.markChart a b) k = moved γ (markAut a b) k :=
  S03S2.chg_congr' γ (act_mark a b).symm k

theorem dl_moved (γ : ℝ) {t : ℝ} (ht : 0 < t) (k : HField) : S13P2.dl γ t k = moved γ (dilAut ht) k :=
  S03S2.chg_congr' γ (act_dil ht).symm k

theorem dil_one {t : ℝ} (ht : 0 < t) : autMap (dilAut ht) 1 = 1 := by
  have h := ofMat_one (dil_det ht)
  have h0 : ((√t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  rw [Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at h
  exact mul_right_cancel₀ h0 (h.trans (one_mul _).symm)

theorem dil_neg {t : ℝ} (ht : 0 < t) : autMap (dilAut ht) (-1) = -1 := by
  have hs : (√t)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 ht).ne'
  have h := ofMat_edge (dil_det ht) (x := 0) (by simpa using hs)
  rw [Complex.ofReal_zero, cayley_zero] at h
  rw [dilAut, h]
  simp [cayley_zero]

variable {γ s : ℝ}

/-- What is used of the boundary measure of one field. -/
def GoodLen (γ s : ℝ) (k : HField) : Prop := halfLength γ k univ = ENNReal.ofReal s ∧ (∀ x, halfLength γ k {x} = 0) ∧
  ∀ O : Set ℝ, IsOpen O → O.Nonempty → 0 < halfLength γ k O

section Sets
variable (γ : ℝ) (S : Set HField) (J : Set ℝ)

/-- The surface is seen in `S` from a non-null set of charts. -/
def seen : Set HField := {k | automorphismLaw {g | moved γ g k ∈ S} ≠ 0}

/-- It is seen in `S` from almost no chart without marks in `J`. -/
def unseen : Set HField := {k | automorphismLaw {g | g ∈ NoMark J ∧ moved γ g k ∈ S} = 0}

end Sets

variable {S : Set HField} {J : Set ℝ}

theorem meas_slice (hS : MeasurableSet S) (k : HField) : MeasurableSet {g | moved γ g k ∈ S} :=
  (Measurable.comp (g := fun p : DiskAut × HField => moved γ p.1 p.2) (f := fun g : DiskAut => (g, k)) (measurable_moved γ)
    (measurable_id.prodMk measurable_const)) hS

theorem measurable_seen (hS : MeasurableSet S) : MeasurableSet (seen γ S) := by
  have h : MeasurableSet {p : HField × DiskAut | moved γ p.2 p.1 ∈ S} := ((measurable_moved γ).comp measurable_swap) hS
  exact (measurable_measure_prodMk_left (ν := automorphismLaw) h (measurableSet_singleton 0)).compl

theorem measurable_unseen (hS : MeasurableSet S) (hJ : MeasurableSet J) : MeasurableSet (unseen γ S J) := by
  have h : MeasurableSet {p : HField × DiskAut | moved γ p.2 p.1 ∈ S} := ((measurable_moved γ).comp measurable_swap) hS
  have h2 : MeasurableSet {p : HField × DiskAut | p.2 ∈ NoMark J ∧ moved γ p.2 p.1 ∈ S} :=
    (measurable_snd (measurable_noMark hJ)).inter h
  exact measurable_measure_prodMk_left (ν := automorphismLaw) h2 (measurableSet_singleton 0)

theorem seen_moved (S : Set HField) (a : DiskAut) (k : HField) : moved γ a k ∈ seen γ S ↔ k ∈ seen γ S := by
  refine not_congr ?_
  rw [← null_left a {g | moved γ g k ∈ S}]
  simp only [moved_moved]
  rfl

theorem unseen_moved (S : Set HField) (J : Set ℝ) (a : DiskAut) (k : HField) :
    moved γ a k ∈ unseen γ S J ↔
      automorphismLaw {g | g ∈ NoPt (autMap a 1) (autMap a (-1)) J ∧ moved γ g k ∈ S} = 0 := by
  rw [← null_left a {g | g ∈ NoPt (autMap a 1) (autMap a (-1)) J ∧ moved γ g k ∈ S}]
  have e : {g | g ∈ NoMark J ∧ moved γ g (moved γ a k) ∈ S} =
      (fun g => autM a g) ⁻¹' {g | g ∈ NoPt (autMap a 1) (autMap a (-1)) J ∧ moved γ g k ∈ S} := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, moved_moved]
    exact and_congr (noMark_iff a g J) Iff.rfl
  show automorphismLaw {g | g ∈ NoMark J ∧ moved γ g (moved γ a k) ∈ S} = 0 ↔ _
  rw [e]

theorem inv_seen (S : Set HField) : S13P2.Inv γ (seen γ S) := fun t ht k => by
  rw [dl_moved γ ht]; exact seen_moved S _ k

theorem inv_unseen (S : Set HField) (J : Set ℝ) : S13P2.Inv γ (unseen γ S J) := fun t ht k => by
  have e : NoPt (autMap (dilAut ht) 1) (autMap (dilAut ht) (-1)) J = NoMark J := by rw [dil_one, dil_neg]; rfl
  rw [dl_moved γ ht, unseen_moved S J _ k, e]
  rfl

theorem full_ae {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hν : ν univ ≠ ⊤)
    (hf : ∀ x, f x ≤ c) (h : c * ν univ ≤ ∫⁻ x, f x ∂ν) : ∀ᵐ x ∂ν, f x = c := by
  have hle : ∫⁻ x, f x ∂ν ≤ c * ν univ := (lintegral_mono hf).trans (by rw [lintegral_const])
  refine ae_eq_of_ae_le_of_lintegral_le (g := fun _ => c) (Eventually.of_forall hf)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hν) hle) aemeasurable_const ?_
  rw [lintegral_const]; exact h

/-- If almost every pair of new marks leads to an unseen field, the surface is not seen. -/
theorem not_seen (hS : MeasurableSet S) (hJ : MeasurableSet J) {u v : ℝ} (hb : J ⊆ Icc u v) {k : HField}
    (hk : GoodLen γ s k)
    (h : ∀ᵐ b ∂halfLength γ k, ∀ᵐ a ∂halfLength γ k, chg γ hWin (S33P1.markChart a b) k ∈ unseen γ S J) :
    k ∉ seen γ S := by
  obtain ⟨h1, h2, h3⟩ := hk
  have hfin : IsFiniteMeasure (halfLength γ k) := ⟨by rw [h1]; exact ENNReal.ofReal_lt_top⟩
  let N := halfLength γ k
  let W : Set ((ℝ × ℝ) × DiskAut) := {q | q.2 ∈ NoPt (S04.cayley q.1.1) (S04.cayley q.1.2) J ∧ moved γ q.2 k ∈ S}
  have hW : MeasurableSet W := (measurable_noPt hJ).inter (measurable_snd (meas_slice (γ := γ) hS k))
  have h4 : ∀ᵐ p ∂N.prod N, automorphismLaw (Prod.mk p ⁻¹' W) = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ | automorphismLaw (Prod.mk p ⁻¹' W) = 0} :=
      measurable_measure_prodMk_left hW (measurableSet_singleton 0)
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [h] with b hb'
    have hne : ∀ᵐ a ∂N, a ≠ b := by
      rw [ae_iff]
      have e : {a : ℝ | ¬a ≠ b} = {b} := by ext a; simp
      rw [e]; exact h2 b
    filter_upwards [hb', hne] with a ha hab
    have e1 : autMap (markAut a b) (-1) = S04.cayley a := mark_neg hab
    have e2 : autMap (markAut a b) 1 = S04.cayley b := mark_one a b
    rw [chg_mark, unseen_moved S J _ k, e1, e2] at ha
    exact ha
  have h5 : (N.prod N).prod automorphismLaw W = 0 := (Measure.measure_prod_null hW).2 h4
  have h6 : ∀ᵐ g ∂automorphismLaw, (N.prod N) ((fun p => (p, g)) ⁻¹' W) = 0 := by
    have h7 : automorphismLaw.prod (N.prod N) (Prod.swap ⁻¹' W) = 0 := by
      rw [← Measure.map_apply measurable_swap hW, Measure.prod_swap]; exact h5
    exact (Measure.measure_prod_null (measurable_swap hW)).1 h7
  refine not_not.2 ?_
  have h8 : ∀ᵐ g ∂automorphismLaw, ¬ moved γ g k ∈ S := by
    filter_upwards [h6] with g hg hgS
    obtain ⟨O, hO, hne, hd⟩ := exists_free_open g hb
    have h9 : O ×ˢ O ⊆ (fun p : ℝ × ℝ => (p, g)) ⁻¹' W := fun p hp =>
      ⟨fun x hx => ⟨hd p.1 hp.1 x hx, hd p.2 hp.2 x hx⟩, hgS⟩
    have h10 := measure_mono_null h9 hg
    rw [Measure.prod_prod] at h10
    exact (mul_ne_zero (h3 O hO hne).ne' (h3 O hO hne).ne') h10
  rw [ae_iff] at h8
  simpa only [not_not] using h8

end CriticalFK.P88
