import CriticalFK.P613Comparison

/-! P613: transporting the field across the pasted annular comparison. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49

theorem band_conf {U K H U' K' H' : Set ℂ} {f : ℂ → ℂ}
    (hf : BandMap U K H U' K' H' f) (ho : IsOpen U)
    {W : Window} (hs : U' ⊆ points W) : Conf f (win U) W := by
  have hU : points (win U) = U := ho.interior_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]; exact hf.hol
  · rw [hU]; exact hf.inj.mono (subset_union_left.trans subset_union_left)
  · rw [hU]; exact fun z hz => hs (hf.image ▸ mem_image_of_mem f hz)

theorem pull_inner_field {W W' : Window} {U K U' K' V V' J J' : Set ℂ}
    {p p' : ℂ} {a a' f T : ℂ → ℂ} {h : Fld W} {h' : Fld W'}
    {I I' : PField}
    (ha : RingChart 0 U K p a) (ha' : RingChart 0 U' K' p' a')
    (hU : U ⊆ points W) (hU' : U' ⊆ points W')
    (hV : IsOpen V) (hB : IsOpen (a '' V)) (hs : V ⊆ ring 0) (hs' : V' ⊆ ring 0)
    (hf : BandMap V S04.boundaryCircle J V' S04.boundaryCircle J' f)
    (hT : Conf T (win (a '' V)) W')
    (hcomp : EqOn (T ∘ a) (a' ∘ f) V)
    (hI : I = chg 2 pWin a h) (hI' : I' = chg 2 pWin a' h')
    (he : restrictField (win V) I = chg 2 (win V) f I') :
    restrictField (win (a '' V)) h = chg 2 (win (a '' V)) T h' := by
  have hpV : points (win V) = V := hV.interior_eq
  have hpB : points (win (a '' V)) = a '' V := hB.interior_eq
  have hv : win V ≤ pWin := by
    intro z hz
    change z ∈ points pWin
    rw [P615.points_ringWin]
    exact hs (hpV ▸ (show z ∈ points (win V) from hz))
  have hac := ringChart_conf ha hU
  have hac' := ringChart_conf ha' hU'
  have hfc : Conf f (win V) pWin := band_conf hf hV (by rw [P615.points_ringWin]; exact hs')
  have hab : Conf a (win V) W := ⟨hac.diff.mono hv, hac.inj.mono hv, hac.maps.mono_left hv⟩
  have hbc : Conf (a' ∘ f) (win V) W' := ⟨hac'.diff.comp hfc.diff hfc.maps,
    hac'.inj.comp hfc.inj hfc.maps, hac'.maps.comp hfc.maps⟩
  have hBW : win (a '' V) ≤ W := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ : z ∈ a '' V := hpB ▸ (show z ∈ points (win (a '' V)) from hz)
    exact hU (ha.image ▸ mem_image_of_mem a (hs hw))
  apply field_transport hab hbc hT hBW
  · rw [hpV, hpB]
  · rw [hpV]; exact hcomp
  · rw [hI, hI', S03S2.rest_chg 2 hac hv, chg_comp 2 hac' hfc] at he
    exact he

theorem paste_fields {W W' : Window} {D D' J A K B H K' H' : Set ℂ}
    (S : SplitDomain D J A K B H) {T : ℂ → ℂ}
    (hT : BandMap D K H D' K' H' T) (hD : D ⊆ points W) (hD' : D' ⊆ points W')
    {h : Fld W} {h' : Fld W'} (hK : S15O1.IsThin W K)
    (hh : NegSobolev (1 / 8) h) (hh' : NegSobolev (1 / 8) h')
    (heA : restrictField (win A) h = chg 2 (win A) T h')
    (heB : restrictField (win B) h = chg 2 (win B) T h') :
    restrictField (win D) h = chg 2 (win D) T h' := by
  have hpd : points (win D) = D := S.open_domain.interior_eq
  have hpa : points (win A) = A := S.open_outer.interior_eq
  have hpb : points (win B) = B := S.open_band.interior_eq
  have hAK : Disjoint A K := by
    rw [← S.frontier]
    apply disjoint_left.2
    intro z hz hfr
    have hzD := (S.outer_mem (Or.inl hz)).1
    have hA : A ⊆ Jᶜ := fun z hz => (S.outer_mem (Or.inl hz)).2
    have hzInt : z ∈ interior Jᶜ := S.open_outer.subset_interior_iff.mpr hA hz
    rw [interior_compl] at hzInt
    exact hzInt (frontier_subset_closure hfr)
  have hBK : Disjoint B K := by
    rw [← S.frontier]
    exact disjoint_left.2 fun z hz hf => (S.open_inside.frontier_eq ▸ hf).2 (S.inner_mem hz).2
  apply field_seam (show win D ≤ W from fun z hz => hD (hpd ▸ (show z ∈ points (win D) from hz)))
    hK hh hh' (band_conf hT S.open_domain hD')
  · rw [hpa, hpd]
    exact fun z hz => ⟨(S.outer_mem (Or.inl hz)).1, disjoint_left.1 hAK hz⟩
  · rw [hpb, hpd]
    exact fun z hz => ⟨(S.inner_mem hz).1, disjoint_left.1 hBK hz⟩
  · rw [hpd, hpa, hpb, S.cover]
    exact fun z hz => hz.1.elim (fun h => h.elim Or.inl (fun h => (hz.2 h).elim)) Or.inr
  · exact heA
  · exact heB

#print axioms pull_inner_field
#print axioms paste_fields
end CriticalFK.P613
