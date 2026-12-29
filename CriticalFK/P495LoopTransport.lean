import CriticalFK.P495CollarLoops
import CriticalFK.P495Matching

/-! P495: transporting the complete loop comparison through a collar and a fixed chart. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S09 ST3

def postTour (H : Sphere ≃ₜ Sphere) {I : Type*} (η : I → ParametrizedLoop) :
    I → ParametrizedLoop := fun i => (⟨H, H.continuous⟩ : C(Sphere, Sphere)).comp (η i)

theorem postTour_loop (H : Sphere ≃ₜ Sphere) {I : Type*} (η : I → ParametrizedLoop) (i : I) :
    loopOf (postTour H η i) = (loopOf (η i)).map H :=
  (loop_map_wellDefined H (η i)).symm

def SideLoopsNear (ε : ℝ) (x : FiniteMarked) (Γ : LoopCollection) (L : Loop) (len : Loop → ℝ)
    (S : Set Sphere) (H : Source x.1 ≃ₜ Sphere) (η : SourceLoop x.1 → ParametrizedLoop) : Prop :=
  ∃ (A : Set (SourceLoop x.1)) (B : Set (Occurrence Γ)),
    (∀ i ∈ A, i ≠ x.2.1 ∧ H '' P191.sourceTrace x.1 i ⊆ S) ∧
    (∀ j ∈ B, occurrenceLoop j ≠ L ∧ (occurrenceLoop j).trace ⊆ S) ∧
    (∃ e : A ≃ B, ∀ i : A,
      dLoop (loopOf (η i.val)) (occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) i.val : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) i.val : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ≠ x.2.1 → H '' P191.sourceTrace x.1 i ⊆ S → i ∉ A →
      (loopOf (η i)).diameter ≤ ε) ∧
    ∀ j, occurrenceLoop j ≠ L → (occurrenceLoop j).trace ⊆ S → j ∉ B →
      (occurrenceLoop j).diameter ≤ ε

theorem length_rescale {p k B l s δ K : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hd : |p / k - l| < δ) (hK : |l| ≤ K) :
    |p / B - s * l| < k / B * δ + |k / B - s| * K := by
  have he : p / B - s * l = k / B * (p / k - l) + (k / B - s) * l := by
    field_simp
    <;> ring
  rw [he]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_of_pos (div_pos hk hB), abs_mul]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd (div_pos hk hB))
    (mul_le_mul_of_nonneg_left hK (abs_nonneg _))

theorem collar_loops_transfer {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
    (hcut : CutDarts x t c e) {side : Bool} {F : Frame (codeDisk c side)}
    {G : Source x.1 ≃ₜ Sphere} {η : SourceLoop x.1 → ParametrizedLoop}
    (hc : Collar x c e side F G η) {y : LoopDisk} {Γ : LoopCollection} {L : Loop} {len : Loop → ℝ}
    (H : Sphere ≃ₜ Sphere) {S : Set Sphere} (hS : H '' closedDisc = S)
    (b : Occurrence y.2 ≃ {j : Occurrence Γ // occurrenceLoop j ≠ L ∧ (occurrenceLoop j).trace ⊆ S})
    {s : ℝ} (hb : ∀ j, occurrenceLoop (b j).val = (occurrenceLoop j).map H ∧
      len (occurrenceLoop (b j).val) = s * cutLength y.1.1 (occurrenceLoop j))
    {δ ρ ε K : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hn : LoopsNear δ ∅ F y)
    (hK : ∀ j : Occurrence y.2, ρ < (occurrenceLoop j).diameter →
      |cutLength y.1.1 (occurrenceLoop j)| ≤ K)
    (hk : 0 < (codeDisk c side).1) (hB : 0 < S03.B x.1.1)
    (hunit : (codeDisk c side).1 / S03.B x.1.1 * δ +
      |(codeDisk c side).1 / S03.B x.1.1 - s| * K < ε)
    (hmod : ∀ u v : Sphere, dist u v < ρ + 2 * δ → dist (H u) (H v) < ε / 2) :
    SideLoopsNear ε x Γ L len S (G.trans H) (postTour H η) := by
  obtain ⟨a, ha⟩ := collar_loop_equiv hcut hc
  obtain ⟨A, B, q, hA, -, hq, hu, hv⟩ := loopsNear_trim hρ hδ hn
  let f : A → SourceLoop x.1 := fun i => (a ⟨i.val, fun he => hA (he ▸ i.property)⟩).val
  let g : B → Occurrence Γ := fun j => (b j.val).val
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hh := a.injective (Subtype.ext hij)
    exact congrArg (fun z : {j : SourceLoop (capSample F.cap) // j ≠ capLoop F.cap} => z.val) hh
  have hg : Function.Injective g := fun i j hij => Subtype.ext (b.injective (Subtype.ext hij))
  have hside (i : SourceLoop x.1) :
      (G.trans H) '' P191.sourceTrace x.1 i ⊆ S ↔ G '' P191.sourceTrace x.1 i ⊆ closedDisc := by
    rw [← hS]
    constructor
    · intro hs z ⟨u, hu, huz⟩
      obtain ⟨w, hw, he⟩ := hs ⟨u, hu, rfl⟩
      have he' : w = G u := H.injective he
      exact huz ▸ (he' ▸ hw)
    · rintro hs z ⟨u, hu, rfl⟩
      exact ⟨G u, hs ⟨u, hu, rfl⟩, rfl⟩
  have hrel (i : A) :
      dLoop (loopOf (postTour H η (f i))) (occurrenceLoop (g (q i))) < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) (f i) : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop (g (q i)))| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) (f i) : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop (g (q i)))| < ε := by
    have hi := ha ⟨i.val, fun he => hA (he ▸ i.property)⟩
    have hd := hq i
    have hlen := (hb (q i).val).2
    have hb' := (hb (q i).val).1
    change occurrenceLoop (g (q i)) = _ at hb'
    change len (occurrenceLoop (g (q i))) = _ at hlen
    refine ⟨?_, ?_⟩
    · rw [postTour_loop, show η (f i) = F.tour i.val from hi.1, hb']
      exact (P352.dLoop_map_le (by positivity) hmod (hd.1.trans (by linarith))).trans_lt (half_lt_self hε)
    · have hblue := (length_rescale (by exact_mod_cast hk) hB hd.2.1 (hK _ hd.2.2.2)).trans hunit
      have hred := (length_rescale (by exact_mod_cast hk) hB hd.2.2.1 (hK _ hd.2.2.2)).trans hunit
      have hp := hi.2
      change SamePerimeters x F side (f i) i.val at hp
      rw [hlen]
      cases side
      · have hp1 := congrArg Prod.fst hp
        have hp2 := congrArg Prod.snd hp
        dsimp [SamePerimeters] at hp1 hp2
        rw [hp1, hp2]
        exact ⟨hblue, hred⟩
      · have hp1 := congrArg Prod.fst hp
        have hp2 := congrArg Prod.snd hp
        dsimp [SamePerimeters] at hp1 hp2
        rw [hp1, hp2]
        exact ⟨hred, hblue⟩
  obtain ⟨q', hq'⟩ := range_matching q f g hf hg
    (P := fun i j => dLoop (loopOf (postTour H η i)) (occurrenceLoop j) < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop j)| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 -
        len (occurrenceLoop j)| < ε) hrel
  refine ⟨range f, range g, ?_, ?_, ⟨q', hq'⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(a _).property.1, (hside _).mpr (a _).property.2⟩
  · rintro _ ⟨j, rfl⟩
    exact (b j.val).property
  · intro i hine his hi
    let j := a.symm ⟨i, hine, (hside i).mp his⟩
    have haj : (a j).val = i := congrArg Subtype.val (a.apply_symm_apply _)
    have hjA : j.val ∉ A := by
      intro hj
      exact hi ⟨⟨j.val, hj⟩, haj⟩
    have hji : η i = F.tour j.val := haj ▸ (ha j).1
    rw [postTour_loop, hji]
    exact (P352.diameter_map_le (by positivity) hmod (hu _ hjA j.property)).trans (by linarith)
  · intro j hjne hjs hj
    let i := b.symm ⟨j, hjne, hjs⟩
    have hbi : (b i).val = j := congrArg Subtype.val (b.apply_symm_apply _)
    have hiB : i ∉ B := fun hi => hj ⟨⟨i, hi⟩, hbi⟩
    rw [← hbi, (hb i).1]
    exact (P352.diameter_map_le (by positivity) hmod (hv _ hiB)).trans (by linarith)

#print axioms collar_loops_transfer
end CriticalFK.P495
