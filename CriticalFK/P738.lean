import CriticalFK.P738Root
import CriticalFK.P221RawShift
import CriticalFK.P211Walls
import CriticalFK.P209Main

/-! `P221.Gap5`: on an exterior ordinary side the raw drawing is the ball of
the comparison graph around the wall, at every raw generation. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

section
variable {J : AuxiliaryField} (D : Sample J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} {P : S10.Wall} {r : Side}
  (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
include D hW hP hNC hA

/-- The walls of the parity of the generation cover the half-layer of a raw node. -/
theorem raw_cover (a : List ℕ)
    (hne : (points (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain).Nonempty) :
    AttachedWallCover (walls (a.length % 2 == 0) J)
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  let R := P211.sideNode J W s
  have hR : RawPNice R := D.nice false W hW s
  have hf : R.field = restrictField R.domain (liftAtWall J W) := rfl
  have hS : State J R (P211.sg b) := root_state D hW hP hNC hA
  change AttachedWallCover _ (sweepNode R.domain R.mean R.field a)
  change (points (sweepNode R.domain R.mean R.field a).domain).Nonempty at hne
  have hn := hR a hne
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hst := even_states D hW R hR hf hS n a he hne
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d = -rawSign R (P211.sg b) a := by
      rcases hst.sign with h | h
      · exact ⟨true, by rw [h]; norm_num [P211.sg]⟩
      · exact ⟨false, by rw [h]; norm_num [P211.sg]⟩
    have hpar : (a.length % 2 == 0) = true := by simp [he]
    rw [hpar]
    refine attached_cover (D.ctx.val true) (D.pole true) hn (b := d) fun i hi hm => ?_
    apply (hst.other i hi).1
    rw [hm, hd]; ring
  · rcases List.eq_nil_or_concat a with rfl | ⟨e, j, rfl⟩
    · simp at ho
    simp only [List.concat_eq_append] at ho hne hn ⊢
    have he : e.length = 2 * n := by simp at ho; omega
    have hne0 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field e [j])
    have hj := raw_step_index R e j hne
    have hn0 := hR e hne0
    have hst := even_states D hW R hR hf hS n e he hne0
    have hmean := plane_ch_mean hn0.two hj
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d =
        (P211.ch (sweepNode R.domain R.mean R.field e) j).mean -
          (sweepNode R.domain R.mean R.field e).mean := by
      rcases hmean with h | h
      · exact ⟨false, by rw [h]; simp [P211.sg]⟩
      · exact ⟨true, by rw [h]; simp [P211.sg]⟩
    have hpar : ((e ++ [j]).length % 2 == 0) = false := by simp [ho]
    rw [hpar]
    refine attached_cover (D.ctx.val false) (D.pole false) hn (b := d) fun i hi hm => ?_
    rw [P214.sweepNode_append_singleton] at hi hm ⊢
    have hm' : (P211.ch (P211.ch (sweepNode R.domain R.mean R.field e) j) i).mean ≠
        (sweepNode R.domain R.mean R.field e).mean := by
      change (P211.ch (P211.ch _ j) i).mean = (P211.ch _ j).mean + P211.sg d at hm
      rw [hd] at hm
      rcases hmean with h | h <;> intro heq <;> linarith
    obtain ⟨m, hm, hem⟩ := plane_term_cell hn0.comp (hR.geometry.kids e) hj hi hm'
    change PlanarWallSide _ (P211.ch (P211.ch _ j) i).domain
    rw [hem]
    exact hst.ordinary m hm

theorem raw_full_or_cover (a : List ℕ)
    (hne : (points (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain).Nonempty)
    (q : Bool) :
    PlanarFullCells (walls q J) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) ∨
      P215.KindCover (walls q J)
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  let R := P211.sideNode J W s
  have hR : RawPNice R := D.nice false W hW s
  have hS : State J R (P211.sg b) := root_state D hW hP hNC hA
  have hc := (raw_cover D hW hP hNC hA a hne).kindCover
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · rw [show (a.length % 2 == 0) = true by simp [he]] at hc
    cases q
    · exact Or.inl (even_states D hW R hR rfl hS n a he hne).full
    · exact Or.inr hc
  · rw [show (a.length % 2 == 0) = false by simp [ho]] at hc
    cases q
    · exact Or.inr hc
    · exact Or.inl (odd_full D hW R hR rfl hS
        (fun i hi => first_full D hW hP hNC hA hi) n a ho hne)

/-- The ball identity on either side of an ordinary wall. -/
theorem side_ball (base : ℕ) (hbase : comparisonWalls J base = some W) :
    SideBallReadout J base W s := by
  intro n
  let R := P211.sideNode J W s
  have hR : RawPNice R := D.nice false W hW s
  have hr := hR.readers
  have hWv := P202.valid_of (D.ctx.val false) hW
  have hpole : ∀ i, pole ∉ wallTrace (comparisonWalls J) i := by
    intro i h
    cases hV : comparisonWalls J i with
    | none => simp [wallTrace, hV] at h
    | some V =>
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      exact D.pole q V hq (by simpa [wallTrace, hV] using h)
  have hzero : pt '' frontier (points R.domain) = wallTrace (comparisonWalls J) base := by
    rw [wallTrace, hbase]
    exact (side_trace_eq_planar_frontier hWv (D.pole false W hW) s).symm
  have hfwd := rawDrawing_subset_fullWallBall_all_sides (comparisonWalls J)
    (comparisonWalls_null J D.ctx.val) hpole base R hr hzero
    (fun a ha => (raw_cover D hW hP hNC hA a ha).mono
      (fun V hV => P220.comparisonWalls_occurs J _ V hV))
  apply rawDrawing_restrict_of_image_eq R (comparisonWalls J) base n
  apply Subset.antisymm (subset_inter (hfwd n)
    (image_mono (rawDrawing_subset_closure_of_readers R hr n)))
  apply fullWallBall_subset_rawDrawing_all_sides (comparisonWalls J) base R hr hzero hfwd
    (root_wall_confinement_all_sides D.ctx hW s hpole)
  · intro i hin htouch
    cases hV : comparisonWalls J i with
    | none => simp [wallTrace, hV] at hin
    | some V =>
      have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
      rw [htr] at hin
      rw [htr, wallTrace, hbase] at htouch
      rw [htr]
      have hin' : (V.loop.trace ∩ W.side s).Nonempty := by
        obtain ⟨x, hxV, z, hz, rfl⟩ := hin
        change z ∈ points (sideWindow W s) at hz
        rw [P209.points_sideWindow hWv] at hz
        exact ⟨pt z, hxV, hz⟩
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      cases q
      · obtain ⟨x, hxV, hxW⟩ := hin'
        have hne : V.loop ≠ W.loop := fun h =>
          disjoint_left.mp (P202.side_disj hWv s) hxW (h ▸ hxV)
        obtain ⟨y, hyV, hyW⟩ := htouch
        exact False.elim
          (disjoint_left.mp (P202.disj_of (D.ctx.val false) hq hW hne) hyV hyW)
      · exact (first_neighbor D hW hP hNC hA hq hin' htouch).trans
          (image_mono (halfLayer_subset_rawDrawing R.domain R.mean R.field [] (root_ne D hW)))
  · intro a z i hz hzH hzi
    cases hV : comparisonWalls J i with
    | none => simp [wallTrace, hV] at hzi
    | some V =>
      have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
      rw [htr] at hzi ⊢
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      exact raw_contact_drawn_all_sides D.ctx.val D.pole R hR.geometry
        (raw_full_or_cover D hW hP hNC hA) hq hz hzH hzi
end

/-- Pole avoidance passes from the preliminary walls to the selected ones. -/
theorem walls_no_pole (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → pole ∉ W.loop.trace := by
  have hpre : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → pole ∉ W.loop.trace := by
    filter_upwards [(P208.ae_wallCampbell_iff _
      (fun x : PalmSample => pole ∉ x.2.loop.trace)).mp (walls_avoid_pole_of hb p),
      (hh p).1.2.1] with x hx hs W hW
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    rw [← hVW.1]
    exact hx V hV
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at hpre
  filter_upwards [Measure.ae_ae_of_ae_compProd hpre] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

/-- **Gap5 of P221**, from the walls of P6.1. -/
theorem Gap5_of (h : CriticalFK.S10.P6_1) : CriticalFK.P221.Gap5 := by
  intro hcomp
  have h1 : S10.U6_1a := P201.U6_1a_new
  filter_upwards [P211.ae_ctx h1 (P201.U6_2a_of h1) L6_5_closed h, P209.U6_2b_of h1 h,
    ae_all_iff.mpr fun p => walls_no_pole h.1 h.2.1 p,
    ae_all_iff.mpr fun p => wall_raw_pnice hcomp h.1 h.2.1 p, h.2.2.2.1]
    with J hC hA hpole hn hg base W hbase hp s _
  have hW : Occurs (walls false J) W := by
    obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J W).mp ⟨base, hbase⟩
    cases q
    · exact hq
    · have h2 := ((hC.val true).1 W hq).2.1
      simp only [WallParity] at hp h2
      simp_all
  obtain ⟨⟨P, r, hP⟩, hAP⟩ := hA W hW s
  obtain ⟨σ, hσ, _, hA'⟩ := hAP P r hP
  obtain ⟨b, rfl⟩ : ∃ b, P211.sg b = σ := by
    rcases hσ with h | h
    · exact ⟨false, by rw [h]; rfl⟩
    · exact ⟨true, by rw [h]; rfl⟩
  exact side_ball ⟨hC, hpole, hn⟩ hW hP (fun V hV => (hg.1 W V hW hV).1) hA' base hbase

#print axioms Gap5_of

end CriticalFK.P738
