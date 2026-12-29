import CriticalFK.P480Core
import CriticalFK.P480Tape
import CriticalFK.P223Product

/-! P480: the repaired `FiniteFresh`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

abbrev Rec := S08.SideLengths × List Step × (ℕ → FDisk)

/-- The tapes of the pieces. -/
def tapesLaw : Measure (ℕ → Tape) := Measure.infinitePi fun _ : ℕ => tapeLaw
instance : IsProbabilityMeasure tapesLaw := by unfold tapesLaw; infer_instance

def zipT (p : (ℕ → S08.Filling) × (ℕ → Tape)) (i : ℕ) : FDisk := (p.1 i, p.2 i)

theorem zipT_measurable : Measurable zipT := measurable_pi_iff.2 fun i =>
  ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

/-- The record assembled from the independent parts. -/
def asm (b : S08.SideLengths) (z : List Step × (ℕ → S08.Filling)) (t : ℕ → Tape) : Rec := (b, z.1, zipT (z.2, t))

theorem asm_measurable : Measurable fun q : (S08.SideLengths × (List Step × (ℕ → S08.Filling))) × (ℕ → Tape) =>
    asm q.1.1 q.1.2 q.2 :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
    (zipT_measurable.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))

/-- The probability of `B`, given split, word and pieces. -/
def hit (B : Set Rec) (q : S08.SideLengths × (List Step × (ℕ → S08.Filling))) : ℝ≥0∞ :=
  tapesLaw {t | asm q.1 q.2 t ∈ B}

theorem hit_measurable {B : Set Rec} (hB : MeasurableSet B) : Measurable (hit B) :=
  measurable_measure_prodMk_left (asm_measurable hB)

theorem piece_mass (b : S08.SideLengths) (w : List Step) {B : Set Rec} (hB : MeasurableSet B) :
    ((Measure.infinitePi (pieceLaw (b, w))).map fun f => (b, w, f)) B =
      ∫⁻ z, hit B (b, z) ∂(Measure.infinitePi (fillLaw b w)).map (Prod.mk w) := by
  have h1 : Measure.infinitePi (pieceLaw (b, w)) = ((Measure.infinitePi (fillLaw b w)).prod tapesLaw).map zipT := by
    rw [show pieceLaw (b, w) = fun i => (fillLaw b w i).prod tapeLaw from funext (pieceLaw_eq b w)]
    exact (P223.infinitePi_zip (fillLaw b w) fun _ => tapeLaw).symm
  have m1 : Measurable fun f : ℕ → FDisk => ((b, w, f) : Rec) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hh : Measurable fun z : List Step × (ℕ → S08.Filling) => hit B (b, z) := (hit_measurable hB).comp measurable_prodMk_left
  rw [Measure.map_apply m1 hB, h1, Measure.map_apply zipT_measurable (m1 hB),
    Measure.prod_apply (zipT_measurable (m1 hB)),
    lintegral_map hh measurable_prodMk_left]
  rfl

/-- The law of the split. -/
def splitLaw (k : ℕ) : Measure S08.SideLengths := (volume : Measure unitInterval).map (splitOf k)

theorem splitOf_measurable (k : ℕ) : Measurable (splitOf k) := by
  have h : Measurable fun u : unitInterval => ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  exact (measurable_of_countable fun n : ℕ =>
    (⟨min n (k - 2), k - 2 - min n (k - 2)⟩ : S08.SideLengths)).comp h

theorem right_mass (k : ℕ) {B : Set Rec} (hB : MeasurableSet B) :
    ((wordLaw k).bind fun q => (Measure.infinitePi (pieceLaw q)).map fun f => (q.1, q.2, f)) B =
      ∫⁻ b, ∫⁻ z, hit B (b, z) ∂runLaw b ∂splitLaw k := by
  have hs : ∀ b : S08.SideLengths, Measurable fun s : S08.PeelingSequence => (b, stopWord s) := fun b =>
    measurable_const.prodMk stopWord_measurable
  rw [Measure.bind_apply hB (measurable_of_countable _).aemeasurable, wordLaw,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun b => ?_
  have hh : Measurable fun z : List Step × (ℕ → S08.Filling) => hit B (b, z) := (hit_measurable hB).comp measurable_prodMk_left
  rw [lintegral_map (measurable_of_countable _) (hs b), runLaw,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable hh.aemeasurable, stopLaw,
    lintegral_map (measurable_of_countable _) stopWord_measurable]
  exact lintegral_congr fun s => piece_mass b (stopWord s) hB

/-- The record, almost everywhere. -/
def rec' (k : ℕ) (x : S08.Filling × ((unitInterval × (ℕ → unitInterval)) × (ℕ → Tape))) : Rec :=
  asm (splitOf k x.2.1.1) (asSeq (ex (splitOf k x.2.1.1) (x.1, x.2.1.2))) x.2.2

theorem seqOf_map {D : S08.Filling} (l : List (Piece D)) (i : ℕ) :
    ((l[i]?).map Piece.filling).getD ⟨0, S03.pointDisk⟩ = seqOf (l.map Piece.filling) i := by
  rw [seqOf, List.getElem?_map]; rfl

theorem record_eq {k : ℕ} (hk : 2 ≤ k) (x : FDisk) (hx : x.1.1 = k) : record x = rec' k (x.1, parts x.2) := by
  obtain ⟨b, w, l, h⟩ := explores_exists x (by omega)
  have h' : ∃ z : S08.SideLengths × List Step × List (Piece x.1), Explores x z.1 z.2.1 z.2.2 := ⟨(b, w, l), h⟩
  rw [record, dite_eq_left h']
  have hz := h'.choose_spec
  generalize h'.choose = z at hz ⊢
  obtain ⟨-, h2, h3⟩ := Full.of_explores hz
  have h4 : ex z.1 (x.1, (parts x.2).1.2) = (z.2.1, z.2.2.map Piece.filling) := ex_eq h3
  rw [hx] at h2
  have h5 : splitOf k (parts x.2).1.1 = z.1 := h2.symm
  rw [rec']
  dsimp only
  rw [h5, h4]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  exact Prod.ext (seqOf_map z.2.2 i) rfl

/-- Split, word and pieces from the disk and the numbers. -/
def pre (k : ℕ) (x : S08.Filling × (unitInterval × (ℕ → unitInterval))) :
    S08.SideLengths × (List Step × (ℕ → S08.Filling)) :=
  (splitOf k x.2.1, asSeq (ex (splitOf k x.2.1) (x.1, x.2.2)))

theorem pre_measurable (k : ℕ) : Measurable (pre k) := by
  have h : Measurable fun q : S08.SideLengths × Sample => (q.1, asSeq (ex q.1 q.2)) :=
    measurable_from_prod_countable_right fun b =>
      measurable_const.prodMk ((measurable_of_countable asSeq).comp (ex_measurable b))
  exact h.comp (((splitOf_measurable k).comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem rec'_measurable (k : ℕ) : Measurable (rec' k) := by
  have h : Measurable fun x : S08.Filling × ((unitInterval × (ℕ → unitInterval)) × (ℕ → Tape)) =>
      (pre k (x.1, x.2.1), x.2.2) :=
    ((pre_measurable k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  exact asm_measurable.comp h

theorem left_mass (k : ℕ) (hk : 2 ≤ k) {B : Set Rec} (hB : MeasurableSet B) :
    ((crit k).prod (((volume : Measure unitInterval).prod seqLaw).prod tapesLaw)) (rec' k ⁻¹' B) =
      ∫⁻ b, ∫⁻ z, hit B (b, z) ∂runLaw b ∂splitLaw k := by
  have hp : Measurable fun x => hit B (pre k x) := (hit_measurable hB).comp (pre_measurable k)
  have h1 : ∀ D : S08.Filling, (((volume : Measure unitInterval).prod seqLaw).prod tapesLaw) (Prod.mk D ⁻¹' (rec' k ⁻¹' B)) =
      ∫⁻ u, ∫⁻ v, hit B (pre k (D, u, v)) ∂seqLaw := by
    intro D
    rw [Measure.prod_apply (measurable_prodMk_left (rec'_measurable k hB)),
      ← lintegral_prod (fun y => hit B (pre k (D, y))) (hp.comp measurable_prodMk_left).aemeasurable]
    rfl
  rw [Measure.prod_apply (rec'_measurable k hB)]
  simp only [h1]
  have hq : Measurable (Function.uncurry fun (D : S08.Filling) (u : unitInterval) => ∫⁻ v, hit B (pre k (D, u, v)) ∂seqLaw) := by
    have : Measurable fun y : (S08.Filling × unitInterval) × (ℕ → unitInterval) => hit B (pre k (y.1.1, y.1.2, y.2)) :=
      hp.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  rw [lintegral_lintegral_swap hq.aemeasurable, splitLaw, lintegral_map (measurable_of_countable _) (splitOf_measurable k)]
  refine lintegral_congr fun u => ?_
  have hb : (splitOf k u).perimeter = k := splitOf_perimeter hk u
  have hh : Measurable fun z => hit B (splitOf k u, z) := (hit_measurable hB).comp measurable_prodMk_left
  have ha : Measurable fun a : List Step × List S08.Filling => hit B (splitOf k u, asSeq a) := measurable_of_countable _
  have hx : Measurable fun x : Sample => hit B (splitOf k u, asSeq (ex (splitOf k u) x)) := ha.comp (ex_measurable _)
  rw [← core, hb, lintegral_map hh (measurable_of_countable _),
    lintegral_map ha (ex_measurable _), sampleLaw, lintegral_prod _ hx.aemeasurable]
  rfl

theorem finiteLaw_parts (k : ℕ) : (finiteLaw k).map (Prod.map id parts) =
    (crit k).prod (((volume : Measure unitInterval).prod seqLaw).prod tapesLaw) := by
  rw [finiteLaw_eq, ← Measure.map_prod_map _ _ measurable_id parts_measurable, Measure.map_id, parts_law]
  rfl

theorem FiniteFresh_of : CriticalFK.S48.FiniteFresh := by
  intro k hk
  have hm : Measurable fun x : FDisk => rec' k (Prod.map id parts x) :=
    (rec'_measurable k).comp (measurable_id.prodMap parts_measurable)
  have he : record =ᵐ[finiteLaw k] fun x : FDisk => rec' k (Prod.map id parts x) := by
    filter_upwards [finiteLaw_per k] with x hx
    exact record_eq hk x hx
  refine ⟨⟨_, hm, he⟩, ?_⟩
  rw [Measure.map_congr he]
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB, right_mass k hB, ← left_mass k hk hB, ← finiteLaw_parts,
    Measure.map_apply (measurable_id.prodMap parts_measurable) (rec'_measurable k hB)]
  rfl

end CriticalFK.P480
