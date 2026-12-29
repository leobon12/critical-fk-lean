import CriticalFK.P613LoopMatching
import CriticalFK.P613ComparisonFields

/-! P613: reading a transported exterior in its normalized ring chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem ringChart_comp {r : ℝ} {U K H U' K' H' : Set ℂ} {p p' : ℂ} {a T : ℂ → ℂ}
    (ha : RingChart r U H p a) (hT : BandMap U K H U' K' H' T) (hp : T p = p') :
    RingChart r U' H' p' (T ∘ a) := by
  have hm : MapsTo a (ring r ∪ S04.boundaryCircle) (U ∪ K ∪ H) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (Or.inl (ha.image ▸ mem_image_of_mem a hz))
    · exact Or.inr (ha.edge ▸ mem_image_of_mem a hz)
  refine ⟨ha.radius, hT.hol.comp ha.hol (fun z hz => ha.image ▸ mem_image_of_mem a hz),
    hT.cont.comp ha.cont hm, hT.inj.comp ha.inj hm, ?_, ?_, ?_⟩
  · rw [image_comp, ha.image, hT.image]
  · rw [image_comp, ha.edge, hT.hole]
  · exact (congrArg T ha.root).trans hp

theorem loopsBy_push {Γ Γ' Δ : LoopCollection} {U U' A : Set Sph} {F a : SphereMap}
    (hm : LoopMatching Γ Γ' U U' F) (ha : LoopsBy a A U Γ Δ) :
    LoopsBy (F ∘ a) A U' Γ' Δ := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨e', he'⟩ := ha
  refine ⟨e'.trans e, fun i => ⟨(he' i).1, (he' i).2.1, ?_⟩⟩
  change (occurrenceLoop (e (e' i)).1).trace = _
  rw [he, (he' i).2.2, image_comp]

theorem rim_transport {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {ρ : Sph} {h h' : Fld W} {Γ Γ' : LoopCollection} {L L' : Loop} {p p' : ℂ}
    {O O' : Rim} {I I' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h' Γ' L' p' O' I')
    {K K' : Set ℂ} {T : ℂ → ℂ}
    (hT : BandMap (outside W L) K (flat L.trace) (outside W L') K' (flat L'.trace) T)
    (hp : T p = p') (hq : O.1 = O'.1)
    (hf : restrictField (win (outside W L)) h = chg 2 (win (outside W L)) T h')
    (hl : LoopMatching Γ Γ' (pt '' outside W L) (pt '' outside W L') (atInfinity T)) : O = O' := by
  obtain ⟨a, ha, -, hea, hla, -⟩ := H.outer
  obtain ⟨b, hb, -, heb, hlb, -⟩ := H'.outer
  have hab := ringChart_comp ha hT hp
  have heab := (outer_chart_unique hW H'.simple H'.sub H'.around hab hb).2
  have ho := outside_open (W := W) H.simple (pole_not_trace H.sub)
  have hpoint : points (win (outside W L)) = outside W L := ho.interior_eq
  have hconf := band_conf hT ho (show outside W L' ⊆ points W from inter_subset_left)
  apply Prod.ext hq
  apply Prod.ext
  · rw [hea, heb]
    funext n
    unfold rimFields
    rw [← hq]
    split_ifs with hn
    · have hnsub : ring (radius n) ⊆ ring ‖O.1‖ := fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
      have hac : Conf a (ringWin (radius n)) (win (outside W L)) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [P615.points_ringWin]; exact ha.hol.mono hnsub
        · rw [P615.points_ringWin]; exact ha.inj.mono (hnsub.trans subset_union_left)
        · rw [P615.points_ringWin, hpoint]
          exact fun z hz => ha.image ▸ mem_image_of_mem a (hnsub hz)
      have hh := congrArg (chg 2 (ringWin (radius n)) a) hf
      rw [S03S2.chg_rest 2 hac (show win (outside W L) ≤ W from
        fun z hz => (show z ∈ outside W L from hpoint ▸ (show z ∈ points (win (outside W L)) from hz)).1),
        chg_comp 2 hconf hac] at hh
      exact hh.trans (S03S2.chg_congr' 2 (by
        rw [P615.points_ringWin]; exact fun z hz => heab (Or.inl (hnsub hz))) h')
    · rfl
  · have hlpush := loopsBy_push hl hla
    have hcmp : EqOn (atInfinity T ∘ atInfinity a) (atInfinity b) (pt '' ring ‖O.1‖) := by
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg pt (heab (Or.inl hz))
    have hres := P612.loopsBy_congr hcmp hlpush
    rw [hq] at hres
    exact P612.loopsBy_unique (P612.atInfinity_injOn (hb.inj.mono subset_union_left)) hres hlb

#print axioms ringChart_comp
#print axioms rim_transport
end CriticalFK.P613
