import CriticalFK.P611Loop
import CriticalFK.P611Piece

/-! P611, part 4: the loops of a cut surface off the image of a hole are the loops of the pieces, those of the piece with the hole off the hole. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH IsCut inSurface lenM)
open scoped ENNReal Classical
open CriticalFK.S49 (flat LoopsBy SplitLoops Clear)
open CriticalFK.ST3 (LoopCollection Occurrence occurrenceLoop)

namespace CriticalFK.P611
open CriticalFK.P439

variable {x y : Weld}

/-- A loop whose trace is an injective image of a simple loop: it has no isolated point at ∞, which is all we use. -/
theorem pole_in {L L' : ST3.Loop} (h : L.IsSimple) {F : SphereMap} {A : Set Sph} (hA : L.trace ⊆ A) (hF : ContinuousOn F A) (hi : InjOn F A)
    (e : L'.trace = F '' L.trace) {C : Set Sph} (hC : IsClosed C) (hs : flat L'.trace ⊆ flat C) : L'.trace ⊆ C := by
  obtain ⟨η, rfl, hη⟩ := h
  rw [ST3.trace_loopOf] at hA e
  let ζ : ST3.ParametrizedLoop := ⟨F ∘ η, hF.comp_continuous η.continuous fun t => hA ⟨t, rfl⟩⟩
  have h1 : (ST3.loopOf ζ).trace = L'.trace := by rw [ST3.trace_loopOf, e, ← range_comp]; rfl
  have h2 : (ST3.loopOf ζ).IsSimple := ⟨ζ, rfl, fun a b h => hη (hi (hA ⟨a, rfl⟩) (hA ⟨b, rfl⟩) h)⟩
  rw [← h1] at hs ⊢
  exact in_closed h2 hC hs

theorem piece_of {d : Side → CutData} (hd : S41.IsCut 2 x.raw d) {t : Side} {j : ℕ} (h : ((d t).out j).isSome) :
    PieceOf x t ((d t).piece j) := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 h
  exact ((list_info (hd t)).1 _ _ _ hg).2.1

theorem surface_eq {p : Piece} {s : Side} (hp : PieceOf x s p) (K : Set ℂ) : inSurface p K = flat (p.F '' hole K) := by
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  show pt ⁻¹' _ = pt ⁻¹' _
  rw [image_hole c]

/-- A finite point of the chart lies in the hole exactly if its image lies in the image of the hole. -/
theorem mem_surface (hx : Weldable2 x) {p : Piece} {s : Side} (hp : PieceOf x s p) {K : Set ℂ} (hK : IsClosed K) {u z : ℂ}
    (hu : pt u ∈ closure half) (e : p.F (pt u) = pt z) : z ∈ inSurface p K ↔ u ∈ K := by
  rw [surface_eq hp]
  constructor
  · rintro ⟨w, hw, e'⟩
    have h1 := piece_inj hx hp (hole_sub K hw) hu (e'.trans e.symm)
    exact ((mem_hole hK).1 (h1 ▸ hw)).1
  · exact fun h => ⟨pt u, (mem_hole hK).2 ⟨h, pt_closed.1 hu⟩, e⟩

theorem surface_sub {p : Piece} {s : Side} (hp : PieceOf x s p) (K : Set ℂ) : inSurface p K ⊆ flat (closure p.U) := by
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  rw [surface_eq hp, ← S12E2.chart_closure c]
  exact preimage_mono (image_mono (hole_sub K))

/-- **The loops off the hole, piece by piece.** -/
theorem off_equiv {Γ : LoopCollection} {d : Side → CutData} {Δ : Side → ℕ → LoopCollection} (hx : Weldable2 x) (hd : S41.IsCut 2 x.raw d)
    (hS : SplitLoops Γ d Δ) {S : Set (Side × ℕ)} (hSd : ∀ q, q ∈ S ↔ ((d q.1).out q.2).isSome) {q₀ : Side × ℕ} (h₀ : q₀ ∈ S)
    {K : Set ℂ} (hK : IsClosed K) (C : Clear (Δ q₀.1 q₀.2) K) (C' : Clear Γ (inSurface ((d q₀.1).piece q₀.2) K)) :
    ∃ E : (Σ q : S, {δ : Occurrence (Δ q.1.1 q.1.2) // q.1 = q₀ → flat (occurrenceLoop δ).trace ⊆ closedH \ K}) ≃
        {i : Occurrence Γ // flat (occurrenceLoop i).trace ⊆ closedH \ inSurface ((d q₀.1).piece q₀.2) K},
      ∀ p, (occurrenceLoop (E p).1).trace = ((d p.1.1.1).piece p.1.1.2).F '' (occurrenceLoop p.2.1).trace ∧
        (occurrenceLoop p.2.1).trace ⊆ closure half ∧ (occurrenceLoop p.2.1).IsSimple := by
  have hb := fun q : S => hS.1 q.1.1 q.1.2 ((hSd _).1 q.2)
  choose b hb using hb
  have hP : ∀ q : S, PieceOf x q.1.1 ((d q.1.1).piece q.1.2) := fun q => piece_of hd ((hSd _).1 q.2)
  -- a finite point of a loop of a piece and its image
  have pnt : ∀ (q : S) (δ : Occurrence (Δ q.1.1 q.1.2)), ∃ u z : ℂ, u ∈ flat (occurrenceLoop δ).trace ∧ pt u ∈ closure half ∧
      z ∈ flat (occurrenceLoop (b q δ).1).trace ∧ ((d q.1.1).piece q.1.2).F (pt u) = pt z := fun q δ => by
    obtain ⟨h1, h2, h3⟩ := hb q δ
    obtain ⟨u, hu⟩ := flat_nonempty h1
    have h4 := piece_fin hx (hP q) (h2 hu) (OnePoint.coe_ne_infty u)
    refine ⟨u, _, hu, h2 hu, ?_, (pt_value h4).symm⟩
    show pt _ ∈ (occurrenceLoop (b q δ).1).trace
    rw [pt_value h4, h3]; exact mem_image_of_mem _ hu
  have off : ∀ p : (Σ q : S, {δ : Occurrence (Δ q.1.1 q.1.2) // q.1 = q₀ → flat (occurrenceLoop δ).trace ⊆ closedH \ K}),
      flat (occurrenceLoop (b p.1 p.2.1).1).trace ⊆ closedH \ inSurface ((d q₀.1).piece q₀.2) K := by
    rintro ⟨q, δ, hδ⟩
    refine (C' (b q δ).1).resolve_right fun h => ?_
    by_cases hq : q.1 = q₀
    · obtain ⟨⟨t, j⟩, hqS⟩ := q
      obtain rfl : (t, j) = q₀ := hq
      obtain ⟨u, z, hu, hu', hz, e⟩ := pnt ⟨(t, j), hqS⟩ δ
      exact (hδ rfl hu).2 ((mem_surface hx (hP ⟨(t, j), hqS⟩) hK hu' e).1 (h hz))
    · obtain ⟨h1, h2, h3⟩ := hb q δ
      have h1 := pole_in h1 h2 (S12E2.piece_chart (hP q)).choose_spec.choose_spec.1.2 (piece_inj hx (hP q)) h3 isClosed_closure
        (h.trans (surface_sub (hP ⟨q₀, h₀⟩) K))
      exact hq ((hS.2 (b q δ).1).unique ⟨(hSd _).1 q.2, (b q δ).2⟩ ⟨(hSd _).1 h₀, h1⟩)
  let f : (Σ q : S, {δ : Occurrence (Δ q.1.1 q.1.2) // q.1 = q₀ → flat (occurrenceLoop δ).trace ⊆ closedH \ K}) →
      {i : Occurrence Γ // flat (occurrenceLoop i).trace ⊆ closedH \ inSurface ((d q₀.1).piece q₀.2) K} := fun p => ⟨(b p.1 p.2.1).1, off p⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨q, hq⟩, δ, hδ⟩ ⟨⟨q', hq'⟩, δ', hδ'⟩ h
      have h1 : (b ⟨q, hq⟩ δ).1 = (b ⟨q', hq'⟩ δ').1 := congrArg Subtype.val h
      obtain rfl : q = q' := (hS.2 (b ⟨q, hq⟩ δ).1).unique ⟨(hSd _).1 hq, (b _ δ).2⟩ ⟨(hSd _).1 hq', h1 ▸ (b _ δ').2⟩
      obtain rfl : δ = δ' := (b ⟨q, hq⟩).injective (Subtype.ext h1)
      rfl
    · rintro ⟨i, hi⟩
      obtain ⟨q, ⟨h1, h2⟩, -⟩ := hS.2 i
      have hq : q ∈ S := (hSd q).2 h1
      let δ := (b ⟨q, hq⟩).symm ⟨i, h2⟩
      have hδ : (b ⟨q, hq⟩ δ).1 = i := by simp [δ]
      refine ⟨⟨⟨q, hq⟩, δ, fun h => ?_⟩, Subtype.ext hδ⟩
      obtain rfl : q = q₀ := h
      refine (C δ).resolve_right fun h => ?_
      obtain ⟨u, z, hu, hu', hz, e⟩ := pnt ⟨q, hq⟩ δ
      rw [hδ] at hz
      exact (hi hz).2 ((mem_surface hx (hP ⟨q, hq⟩) hK hu' e).2 (h hu))
  exact ⟨Equiv.ofBijective f hf, fun p => ⟨(hb p.1 p.2.1).2.2, (hb p.1 p.2.1).2.1, (hb p.1 p.2.1).1⟩⟩

/-- The finite points of an image. -/
theorem flat_image {F : SphereMap} {ψ : ℂ → ℂ} {A A' : Set Sph} (h1 : ∀ z ∈ flat A, pt (ψ z) = F (pt z)) (m1 : ∀ z ∈ flat A, F (pt z) ∈ A')
    (m2 : ∀ z' ∈ flat A', ∃ a ∈ A, a ≠ pole ∧ F a = pt z') : flat A' = ψ '' flat A := by
  refine Subset.antisymm (fun z' hz' => ?_) ?_
  · obtain ⟨a, ha, hn, e⟩ := m2 z' hz'
    refine ⟨value a, show pt _ ∈ A by rwa [pt_value hn], OnePoint.coe_injective ?_⟩
    show pt _ = pt _
    rw [h1 _ (show pt _ ∈ A by rwa [pt_value hn]), pt_value hn, e]
  · rintro _ ⟨z, hz, rfl⟩
    show pt _ ∈ A'
    rw [h1 z hz]; exact m1 z hz

end CriticalFK.P611
