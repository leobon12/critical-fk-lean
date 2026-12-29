import CriticalFK.P1166Defs
import InteractingSLE.WangWu.UnboundedComponent

/-! Rerooting for the unsigned counting measure. An identity on the side away
from the pole is carried by `z ↦ 1 / (z - q)` to the side away from `q`; the
bounded sides are partitioned by their first rational point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology MeasureTheory IGBlueprint
open IGBlueprint.Lib.SphereTopology
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- An integral vanishes when it vanishes on all small pieces of a countable cover. -/
theorem integral_zero_of_cover {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {π : X → Y} (hπ : Measurable π) {B : Set Y} (hB : MeasurableSet B)
    {h : X → ℂ} (hi : IntegrableOn h (π ⁻¹' B) μ) {C : ℕ → Set Y} (hC : ∀ n, MeasurableSet (C n))
    (hcover : ∀ᵐ x ∂μ, π x ∈ B → ∃ n, π x ∈ C n)
    (h0 : ∀ n, ∀ A, MeasurableSet A → A ⊆ B ∩ C n → ∫ x in π ⁻¹' A, h x ∂μ = 0) :
    ∫ x in π ⁻¹' B, h x ∂μ = 0 := by
  let A : ℕ → Set Y := fun n => B ∩ disjointed C n
  have hA (n : ℕ) : MeasurableSet (A n) := hB.inter (MeasurableSet.disjointed hC n)
  have hd : Pairwise (Disjoint on fun n => π ⁻¹' A n) := fun i j hij =>
    ((disjoint_disjointed C hij).mono inter_subset_right inter_subset_right).preimage π
  have he : (π ⁻¹' B : Set X) =ᵐ[μ] ⋃ n, π ⁻¹' A n := by
    filter_upwards [hcover] with x hx
    apply propext
    constructor
    · intro hxB
      have h1 : π x ∈ ⋃ n, disjointed C n := by
        rw [iUnion_disjointed]
        exact mem_iUnion.2 (hx hxB)
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, hxB, hn⟩
    · intro h1
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact hn.1
  rw [setIntegral_congr_set he, integral_iUnion (fun n => (hA n).preimage hπ) hd
    (hi.mono_set (iUnion_subset fun n => preimage_mono inter_subset_left))]
  simp only [h0 _ (A _) (hA _) (inter_subset_inter_right _ (disjointed_subset C _)), tsum_zero]

/-- The unsigned identity on the side away from `q`. -/
def UnsignedIdentity (Q : Measure WallSample) (q : ST3.Sphere) : Prop :=
  ∀ (χ : PlaneTest) (E : Set ST3.Loop), MeasurableSet E →
    loopPalm Q (Prod.snd ⁻¹' E) < ∞ →
    (∀ L ∈ E, q ∉ L.trace ∧ tsupport χ ⊆ pt ⁻¹' offRegion L q) →
    ∀ b : ST3.Loop → ℂ, Measurable b → (∀ L, ‖b L‖ ≤ 1) →
      ∫ x in Prod.snd ⁻¹' E, b x.2 * offDefect χ q x ∂loopPalm Q = 0

theorem offRegion_map (f : ST3.Sphere ≃ₜ ST3.Sphere) (L : ST3.Loop) {q : ST3.Sphere}
    (hq : q ∉ L.trace) : offRegion (L.map f) (f q) = f '' offRegion L q := by
  unfold offRegion
  rw [P38.loop_map_trace, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn hq,
    image_sdiff f.injective]

theorem notMem_offRegion (L : ST3.Loop) (q : ST3.Sphere) : q ∉ offRegion L q :=
  fun h => h.2 (mem_connectedComponentIn h.1)

theorem tsupport_push_subset {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ)
    {A : Set ST3.Sphere} (hA : tsupport χ ⊆ pt ⁻¹' A) :
    tsupport (pushTest q χ) ⊆ pt ⁻¹' (toPole q '' A) := by
  rw [coe_pushTest]
  refine (InteractingSLE.WangWu.tsupport_confPushTest_subset _ _).trans ?_
  rw [coe_cut hq]
  rintro _ ⟨z, hz, rfl⟩
  have hzq : z ≠ q := fun h => hq (h ▸ hz)
  exact ⟨pt z, hA hz, by rw [toPole_apply_pt, invert_pt_of_ne (sub_ne_zero.2 hzq)]⟩

theorem loopPalm_map {p : Bool} {Q : Measure WallSample} (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    {f : ST3.Sphere ≃ₜ ST3.Sphere}
    (hf : (Q.map fun x => unmarked x.2).map (ST3.mapCollection f) = Q.map fun x => unmarked x.2) :
    (loopPalm Q).map (fun x => (ST3.mapCollection f x.1, x.2.map f)) = loopPalm Q := by
  have hm : Measurable fun x : ST3.LoopCollection × ST3.Loop =>
      (ST3.mapCollection f x.1, x.2.map f) :=
    ((ST3.mapCollection_continuous f).measurable.comp measurable_fst).prodMk
      ((measurable_loop_map f).comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgm : Measurable fun x : ST3.LoopCollection × ST3.Loop =>
      g (ST3.mapCollection f x.1, x.2.map f) := hg.comp hm
  rw [lintegral_map hg hm, loopPalm, lintegral_map hgm measurable_unsign,
    lintegral_map hg measurable_unsign]
  exact lintegral_unsigned_map hv hf hg

/-- The rerooting step. -/
theorem unsignedIdentity_reroot {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2) {q : ℂ}
    (hf : (Q.map fun x => unmarked x.2).map (ST3.mapCollection (toPole q)) =
      Q.map fun x => unmarked x.2)
    (h : UnsignedIdentity Q pole) : UnsignedIdentity Q (pt q) := by
  intro χ E hE hfin hs b hb hb1
  rcases E.eq_empty_or_nonempty with rfl | ⟨L₀, hL₀⟩
  · simp
  have hq : q ∉ tsupport χ := fun hqχ => notMem_offRegion L₀ (pt q) ((hs L₀ hL₀).2 hqχ)
  let f := toPole q
  have hfq : f (pt q) = pole := toPole_self q
  let F : ST3.LoopCollection × ST3.Loop → ST3.LoopCollection × ST3.Loop :=
    fun x => (ST3.mapCollection f x.1, x.2.map f)
  have hF : Measurable F :=
    ((ST3.mapCollection_continuous f).measurable.comp measurable_fst).prodMk
      ((measurable_loop_map f).comp measurable_snd)
  have hback (L : ST3.Loop) : (L.map f).map f.symm = L := by
    rw [← P38.loop_map_trans, Homeomorph.self_trans_symm, P38.loop_map_refl]
  have hforth (L : ST3.Loop) : (L.map f.symm).map f = L := by
    rw [← P38.loop_map_trans, Homeomorph.symm_trans_self, P38.loop_map_refl]
  let E' : Set ST3.Loop := {L | L.map f.symm ∈ E}
  have hE' : MeasurableSet E' := measurable_loop_map f.symm hE
  let b' : ST3.Loop → ℂ := fun L => b (L.map f.symm)
  have hpre : F ⁻¹' (Prod.snd ⁻¹' E') = Prod.snd ⁻¹' E := by
    ext x
    change (x.2.map f).map f.symm ∈ E ↔ _
    rw [hback]
    rfl
  have hμ := loopPalm_map hv hf
  have hfin' : loopPalm Q (Prod.snd ⁻¹' E') < ∞ := by
    rw [← hμ, Measure.map_apply hF (hE'.preimage measurable_snd)]
    rwa [hpre]
  have hmain := h (pushTest q χ) E' hE' hfin' (fun L hL => by
      have h0 := hs _ hL
      have h1 := tsupport_push_subset hq h0.2
      rw [← offRegion_map f _ h0.1, hforth, hfq] at h1
      refine ⟨fun hp => h0.1 ?_, h1⟩
      rw [P38.loop_map_trace]
      exact ⟨pole, hp, by rw [← hfq, f.symm_apply_apply]⟩)
    b' (hb.comp (measurable_loop_map f.symm)) (fun L => hb1 _)
  have hg : Measurable fun x : ST3.LoopCollection × ST3.Loop =>
      b' x.2 * offDefect (pushTest q χ) pole x :=
    ((hb.comp (measurable_loop_map f.symm)).comp measurable_snd).mul (measurable_offDefect _ _)
  rw [← hμ, setIntegral_map (hE'.preimage measurable_snd) hg.aestronglyMeasurable hF.aemeasurable]
    at hmain
  change ∫ x in F ⁻¹' _, _ ∂loopPalm Q = 0 at hmain
  rw [hpre] at hmain
  rw [← hmain]
  refine setIntegral_congr_fun (hE.preimage measurable_snd) fun x hx => ?_
  have hxq : pt q ∉ x.2.trace := (hs _ hx).1
  have h1 : b' (F x).2 = b x.2 := congrArg b (hback x.2)
  have h2 : offDefect (pushTest q χ) pole (F x) = offDefect χ (pt q) x := by
    unfold offDefect offChar
    have h3 : offRegion (F x).2 pole = f '' offRegion x.2 (pt q) := by
      rw [← hfq]
      exact offRegion_map f x.2 hxq
    rw [h3, green_map hq (isOpen_offRegion _ _) (notMem_offRegion _ _)]
    exact congrArg (fun r : ℝ => (r : ℂ) - _) (loopChar_map hq x.1 x.2)
  change _ = b' (F x).2 * offDefect (pushTest q χ) pole (F x)
  rw [h1, h2]

end CriticalFK.P1166
