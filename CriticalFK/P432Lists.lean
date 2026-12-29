import CriticalFK.P432Marks
import CriticalFK.S41DefsLaws
import MoT.S15A4I
import MoT.S05M5A
import MoT.S13GD
import MoT.S13C0

/-! P432, part 6 (geometry): the ordered chains of the two sides of `W` are the last parts of the ordered chains of `c`; on the left the first entry
is the piece which is cut, read from another point of its right bank. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open MoT.S05M5 (Occ ob eq_some exists_iso sameChain_of_iso occMap ob_map lab_map)
open CriticalFK.S41 (afterBead beforeBead consBead)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {W c : Curve} {s : Side} {p q : Piece} {Φ : SphereMap} {t' : ℝ} {θ : ℝ → ℝ}

/-! ## Lists of the pieces of one side -/

/-- `d` lists the pieces of one chord on the side `s`, with the fields. -/
structure Lst (h : HField) (W : Curve) (s : Side) (d : CutData) : Prop where
  pc : ∀ m, (d.out m).isSome → Pc W s (d.piece m)
  fld : ∀ m, (d.out m).isSome → fieldAt d.out m = chg 2 hWin (localCoord (d.piece m).F) h
  inj : ∀ m m', (d.out m).isSome → (d.out m').isSome → (d.piece m).U = (d.piece m').U → m = m'
  all : ∀ p, Pc W s p → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p.U
  ord : ∀ m m', (d.out m).isSome → (d.out m').isSome → (lab d.out m < lab d.out m' ↔ (d.piece m).a s.opp < (d.piece m').a s.opp)

theorem lst_of {h : HField} (hW : Good W) {d : CutData} (hd : d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (h, W))) : Lst h W s d := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have info : ∀ m, (d.out m).isSome → d.idx m = 0 ∧ Pc W s (d.piece m) ∧ fieldAt d.out m = chg 2 hWin (localCoord (d.piece m).F) h := by
    intro m hm
    obtain ⟨⟨l', g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h', c', e1, e2, e3⟩ := h1 m l' g e
    obtain ⟨i0, e4⟩ := MoT.S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    refine ⟨i0, e2, ?_⟩
    unfold fieldAt; rw [e]; exact e3
  refine ⟨fun m hm => (info m hm).2.1, fun m hm => (info m hm).2.2, fun m m' hm hm' hU => h2 m m' hm hm' ((info m hm).1.trans (info m' hm').1.symm) hU,
    fun p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨m, hm, -, e⟩ := h3 0 0 h (fun _ => W) rfl p hp
    exact ⟨m, hm, e⟩
  · rw [h4 m m' hm hm', (info m hm).1, (info m' hm').1, order hW (info m hm).2.1 (info m' hm').2.1 .left s.opp]
    simp

theorem Lst.ob {h : HField} {d : CutData} (L : Lst h W s d) (i : Occ d.out) :
    MoT.S05M5.ob d.out i = chg 2 hWin (localCoord (d.piece i).F) h := by
  rw [← L.fld i i.2]; unfold fieldAt; rw [eq_some d.out i]; rfl

/-! ## Entries of the changed lists -/

theorem after_some {r : RawChain HField} {n m : ℕ} : (afterBead r n m).isSome ↔ (r m).isSome ∧ lab r n < lab r m := by
  unfold afterBead; split_ifs with h <;> simp [h]
theorem after_eq {r : RawChain HField} {n m : ℕ} (h : lab r n < lab r m) : afterBead r n m = r m := ite_eq_left h
theorem lab_eq {X : Type} {r r' : RawChain X} {n m : ℕ} (h : r n = r' m) : lab r n = lab r' m := by unfold lab; rw [h]
theorem ob_eq {X : Type} {r r' : RawChain X} {i : Occ r} {j : Occ r'} (h : r i = r' j) : ob r i = ob r' j := by
  unfold ob; congr 1; exact Option.get_congr h  

/-- A bijective correspondence which respects the order gives the same chain of surfaces. -/
theorem same_plain {r r' : RawChain HField} (e : Occ r → Occ r') (hi : Function.Injective e) (hs : Function.Surjective e)
    (h1 : ∀ j, Bead.of 2 (ob r j) = Bead.of 2 (ob r' (e j))) (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab r' (e i) < lab r' (e j)) :
    plainBeads 2 r = plainBeads 2 r' := by
  let E : Occ r ≃ Occ r' := Equiv.ofBijective e ⟨hi, hs⟩
  refine Quotient.sound (sameChain_of_iso ((occMap (Bead.of 2) r).symm.trans (E.trans (occMap (Bead.of 2) r'))) (fun j => ?_) fun i j => ?_)
  · obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [ob_map, ob_map]; exact h1 j
  · obtain ⟨i, rfl⟩ := (occMap (Bead.of 2) r).surjective i
    obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [lab_map, lab_map, lab_map, lab_map]; exact h2 i j

/-! ## Fields in composed charts -/

theorem conf_of {F : SphereMap} {U : Region} {x y : Sph} (hF : ChordChart F U x y) (hU : U ⊆ half) : Conf (localCoord F) hWin hWin := by
  obtain ⟨-, d1, b1⟩ := chart_fin hF fun h => pole_notMem_half (hU h)
  exact ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hU (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩

theorem field_comp {F G : SphereMap} {U V : Region} {x y x' y' : Sph} (hF : ChordChart F U x y) (hU : U ⊆ half) (hG : ChordChart G V x' y')
    (hV : V ⊆ half) (h : HField) :
    chg 2 hWin (localCoord G) (chg 2 hWin (localCoord F) h) = chg 2 hWin (localCoord (F ∘ G)) h := by
  rw [chg_comp 2 (conf_of hF hU) (conf_of hG hV)]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) h
  obtain ⟨k1, -, -⟩ := chart_fin hG fun h => pole_notMem_half (hV h)
  show value (F (pt (localCoord G z))) = value (F (G (pt z)))
  rw [k1 z hz]

/-- Charts which differ by a similarity. -/
theorem field_sim {F G : SphereMap} {U : Region} {x y : Sph} (hG : ChordChart G U x y) (hU : U ⊆ half) {α m : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ H, F (pt z) = G (pt (α * z + m))) (k : HField) :
    chg 2 hWin (localCoord F) k = chg 2 hWin (fun z => (α : ℂ) * z + m) (chg 2 hWin (localCoord G) k) := by
  have hc : Conf (fun z : ℂ => (α : ℂ) * z + m) hWin hWin := by
    refine ⟨by fun_prop, fun a _ b _ h => ?_, fun z hz => ?_⟩
    · have := add_right_cancel h
      exact mul_left_cancel₀ (by exact_mod_cast hα.ne') this
    · show 0 < ((α : ℂ) * z + m).im
      have : 0 < z.im := hz
      simp; positivity
  rw [chg_comp 2 (conf_of hG hU) hc]
  exact S03S2.chg_congr' 2 (fun z hz => congrArg value (h z (id hz : z ∈ points hWin))) k

namespace Nest
variable (N : Nest Φ W c t' θ)
include N

/-- Another description of a corresponding piece gives the same times. -/
theorem link (hq : Pc W s q) (hp : Pc c s p) (hU : p.U = Φ '' q.U) : ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨p', hp', hU', h⟩ := N.piece hq
  obtain ⟨-, -, -, -, -, ea, eb⟩ :=
    determined (goodWalls_chord (c := fun _ => c) N.gc.1 (outwards N.gc) _) hp hp' (hU.trans hU'.symm) pole_notMem_half
  rw [ea, eb]; exact h

theorem img_inj {U V : Region} (hU : U ⊆ half) (hV : V ⊆ half) (h : Φ '' U = Φ '' V) : U = V := by
  have hi := N.inj.mono (subset_closure (s := half))
  exact (hi.image_eq_image_iff hU hV).1 h

theorem q_sub (hq : Pc W s q) : q.U ⊆ half := (piece_sub hq).trans sdiff_subset

theorem bead_eq (hq : Pc W s q) (hp : Pc c s p) (hU : p.U = Φ '' q.U) (hs : s = .right ∨ 0 < q.a s.opp) (k : HField) :
    Bead.of 2 (chg 2 hWin (localCoord q.F) (chg 2 hWin (localCoord Φ) k)) = Bead.of 2 (chg 2 hWin (localCoord p.F) k) := by
  obtain ⟨α, hα, h⟩ := N.chart_eq hq hp hU (N.link hq hp hU) hs
  have G := N.chart_q hq
  have hsub : Φ '' q.U ⊆ half := (image_mono (N.q_sub hq)).trans N.sub
  rw [field_comp N.chart N.sub (hq.2 .left).1 (N.q_sub hq), field_sim (F := p.F) (G := Φ ∘ q.F) (m := 0) G hsub hα (fun z hz => by rw [h z hz]; simp)]
  have e : (fun z : ℂ => (α : ℂ) * z + ((0 : ℝ) : ℂ)) = mulChart (α : ℂ) := by funext z; simp [mulChart]
  rw [e, S15A4.bead_dil hα]

/-- The first left piece, moved. -/
theorem bead_first (hq : Pc W .left q) (hp : Pc c .left p) (hU : p.U = Φ '' q.U) (h0 : q.a .right = 0) (k : HField) :
    ∃ x : ℝ, 0 < x ∧ p.u .right x = t' ∧ Bead.of 2 (chg 2 hWin (localCoord q.F) (chg 2 hWin (localCoord Φ) k)) =
      Bead.of 2 (chg 2 hWin (fun z => z + (x : ℂ)) (chg 2 hWin (localCoord p.F) k)) := by
  obtain ⟨α, x, hα, hx, ex, h⟩ := N.chart_first hq hp hU (N.link (s := .left) hq hp hU) h0
  have G := N.chart_q hq
  have hsub : Φ '' q.U ⊆ half := (image_mono (N.q_sub hq)).trans N.sub
  have hc : Conf (fun z : ℂ => z + (x : ℂ)) hWin hWin := by
    refine ⟨by fun_prop, fun a _ b _ h => add_right_cancel h, fun z hz => ?_⟩
    have hz : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using hz
  refine ⟨x, hx, ex, ?_⟩
  rw [field_comp N.chart N.sub (hq.2 .left).1 (N.q_sub hq), chg_comp 2 (conf_of (hp.2 .left).1 ((piece_sub hp).trans sdiff_subset)) hc]
  have e : chg 2 hWin (localCoord p.F ∘ fun z : ℂ => z + (x : ℂ)) k = chg 2 hWin (mulChart (α : ℂ)) (chg 2 hWin (localCoord (Φ ∘ q.F)) k) := by
    have hd : Conf (mulChart (α : ℂ)) hWin hWin := conf_mul_half hα
    rw [chg_comp 2 (conf_of G hsub) hd]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) k
    show value (p.F (pt (z + x))) = value (Φ (q.F (pt (α * z))))
    have hz : 0 < z.im := hz
    rw [h _ (show 0 < (z + (x : ℂ)).im by simpa using hz)]
    congr 5; ring
  rw [e, S15A4.bead_dil hα]

end Nest
end CriticalFK.P432
