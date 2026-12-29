import CriticalFK.P438Seam
import CriticalFK.P438Ray

/-! P438, part E: a good cut with finite length on the chord is a configuration `S41.Weldable2`. Deterministic. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13V
open IGBlueprint.Lib.N5_3Fin (Good shore)
open CriticalFK.S41 (bank lenM len chainPos SeamMatched Cut seamOf GoodCut CutMatch Weldable2)
open scoped ENNReal Classical

namespace CriticalFK.P438

variable {p : Cut} {d d' : Side → CutData}

/-- What is used of a cut, besides the length on the chord near ∞. -/
structure CutOK (p : Cut) : Prop where
  good : GoodCut 2 p
  null : volume p.2.realTrace = 0

namespace CutOK
variable (H : CutOK p)
include H

theorem chord : Good p.2 := ⟨H.good.1, H.good.2.1⟩

theorem chords : Chords p.raw := fun i hi => by
  obtain rfl := raw_idx hi
  rw [crv_raw]; exact ⟨H.chord, H.null⟩

theorem cm (hd : S41.IsCut 2 p.raw d) : CutMatch 2 p.raw d := (H.good.2.2.2 d hd).2

theorem seamed (hd : S41.IsCut 2 p.raw d) : Seamed 2 p.raw d :=
  ⟨fun s => listed H.chords (hd s), (H.cm hd).seam, fun s m hm => by
    obtain ⟨l, e⟩ := some_eq hm
    exact (H.cm hd).diffuse s m l _ e s.opp⟩

/-- A piece with its own chart, in the list of some cut. -/
theorem rechart' (hd : S41.IsCut 2 p.raw d) {s : Side} {q : Piece} (hq : PieceOn p.2 s q) :
    ∃ d', S41.IsCut 2 p.raw d' ∧ d s.opp = d' s.opp ∧ ∃ m, ((d' s).out m).isSome ∧ (d' s).idx m = 0 ∧
      (∀ t : ℝ, ((d' s).piece m).F (realPt t) = q.F (realPt t)) ∧ fieldAt (d' s).out m = chg 2 hWin (localCoord q.F) p.1 := by
  have hq' : PieceOn (crv p.raw 0) s q := by rw [crv_raw]; exact hq
  obtain ⟨d', h1, h2, m, h3, h4, h5, h6⟩ := rechart H.chords hd raw_some hq'
  exact ⟨d', h1, h2, m, h3, h4, h5, by rw [h6, fld_raw]⟩

theorem outerOK : OuterOK 2 p.1 p.2 := fun s q hq => by
  obtain ⟨d, hd⟩ := H.good.2.2.1
  obtain ⟨d', h', -, m, hm, e1, hF, hf⟩ := H.rechart' hd hq
  obtain ⟨l', e2⟩ := some_eq hm
  rw [← hf]
  refine ⟨(H.cm h').diffuse s m l' _ e2 s, fun B hB1 hB2 => ?_⟩
  rw [(H.cm h').outer s m l' _ e2 0 p.1 (fun _ => p.2) (by rw [e1]; exact raw_zero) B hB1 hB2]
  congr 1; ext v; exact exists_congr fun x => and_congr_right fun _ => by rw [hF]

/-- The length on the chord is the same for all lists. -/
theorem lenOf_any (hd : S41.IsCut 2 p.raw d) (hd' : S41.IsCut 2 p.raw d') : lenOf 2 p.raw d 0 = lenOf 2 p.raw d' 0 := by
  have h3 : S41.IsCut 2 p.raw (Function.update d .left (d' .left)) := fun s => by
    cases s
    · rw [Function.update_self]; exact hd' .left
    · rw [Function.update_of_ne (by simp)]; exact hd .right
  rw [lenOf_congr (H.seamed hd) (H.seamed h3) raw_some .right (by rw [Function.update_of_ne (by simp)]),
    lenOf_congr (H.seamed h3) (H.seamed hd') raw_some .left (by rw [Function.update_self])]

theorem contact : lenM 2 p.1 p.2.realTrace = 0 ∧ ∀ s, 0 < len 2 s p.1 ∧ len 2 s p.1 < ⊤ := by
  obtain ⟨d, hd⟩ := H.good.2.2.1
  exact (H.cm hd).contact 0 0 p.1 (fun _ => p.2) raw_zero

theorem ray_total (s : Side) : lenM 2 p.1 (raySet s (Ioi 0)) < ⊤ := by
  have e : raySet s (Ioi 0) = s.ray := by rw [raySet_eq]; rfl
  rw [e]; exact (H.contact.2 s).2

/-- **A good cut is a configuration**, if the length on the chord is finite. -/
theorem weldable (hN : NegSobolev (1 / 8) p.1) (hT : S15O1.IsThin hWin p.2.finiteTrace) (hd : S41.IsCut 2 p.raw d)
    (htot : lenOf 2 p.raw d 0 univ < ⊤) : Weldable2 (p.weld d) := by
  have hS := H.seamed hd
  have hc := H.chord
  have hA : Arc (lenOf 2 p.raw d 0) p.2 := by have := arc hS raw_some; rwa [crv_raw] at this
  exact
    { simple := hc.1
      chord := hc.2
      order := S13C1.outwards hc
      pieces := fun U hU => by
        obtain ⟨s, ⟨q, hq, e⟩, -⟩ := S13C1.comp_side hc hU
        exact ⟨s, q, hq, e⟩
      sobolev := hN
      thin := hT
      seam_on := by
        show seamOf p d (pt ⁻¹' (p.2.openTrace)ᶜ) = 0
        rw [seam_apply hS]
        refine lenOf_null hS raw_some (meas_run hc.1 measurableSet_Ioo Subset.rfl).compl .left fun t ht h1 _ => h1 ⟨t, ht, ?_⟩
        rw [crv_raw]
      seam_atom := fun z => by
        have : ({z} : Set ℂ) = pt ⁻¹' {pt z} := by ext w; exact ⟨fun e => congrArg pt e, fun e => OnePoint.coe_injective e⟩
        show seamOf p d {z} = 0
        rw [this, seam_apply hS]; exact hA.atom _
      seam_pos := fun t u h0 h1 h2 => by
        show 0 < seamOf p d _
        rw [seam_apply hS]; exact hA.pos t u h0 h1 h2
      seam_fin := fun u hu => by
        show seamOf p d _ < ⊤
        rw [seam_apply hS]; exact hA.fin u hu
      ray_zero := lenM_zero 2 p.1
      ray_diffuse := ray_diffuse hc H.null H.outerOK H.contact.1
      ray_fin := fun s a => (measure_mono (image_mono fun x hx => hx.1)).trans_lt (H.ray_total s)
      total := by
        refine ⟨?_, H.ray_total⟩
        show seamOf p d univ < ⊤
        rw [← preimage_univ (f := pt), seam_apply hS]; exact htot
      contact_ray := H.contact.1
      contact_seam := by
        have : {z : ℂ | z.im = 0} = pt ⁻¹' range realPt := by
          ext z; constructor
          · intro hz; exact ⟨z.re, congrArg pt (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (show z.im = 0 from hz).symm))⟩
          · rintro ⟨x, e⟩; show z.im = 0; rw [← OnePoint.coe_injective e]; exact Complex.ofReal_im x
        show seamOf p d _ = 0
        rw [this, seam_apply hS]; exact lenOf_real hS raw_some
      outer := fun s q hq B hB1 hB2 => by
        show bank 2 (chg 2 hWin (localCoord q.F) p.1) s B = lenM 2 p.1 _
        rw [(H.outerOK s q hq).2 B hB1 hB2, outer_set]
      inner := fun s q hq B hB1 hB2 => by
        obtain ⟨d', h', e, m, hm, e0, hF, hf⟩ := H.rechart' hd hq
        have hS' := H.seamed h'
        show bank 2 (chg 2 hWin (localCoord q.F) p.1) s.opp B = seamOf p d _
        rw [← hf, bank_inner hS' s hm hB1 hB2, e0, bankImage, seam_apply hS, lenOf_congr hS hS' raw_some s.opp e]
        have hq' := ((hS'.list s).piece m hm).2
        rw [e0] at hq'
        congr 1
        rw [raySet, image_image, image_image, image_image]
        exact image_congr fun x hx => by rw [← (runs_in hq').2.2.2.2.2.2 x (hB1 hx), hF] }

end CutOK

end CriticalFK.P438
