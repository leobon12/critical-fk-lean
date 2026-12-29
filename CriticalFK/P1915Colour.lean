import CriticalFK.P1915Walls
import CriticalFK.P1827Walls
import CriticalFK.P1872Facts
import CriticalFK.P1916
import CriticalFK.P705Target

/-! P1915: the colours of the auxiliary field in a moved chart. A painted field is J or J plus half a period, according to the colour of
the first mark at one loop; when the first mark is drawn again, the colour changes exactly if the loop separates the two points. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P208 P1018 P705
open P1872 (loopsOf half measurable_loopsOf measurable_half loops_law)

/-- The first mark p is on a blue side of the loop L of the walls of J. -/
def Col (L : ST3.Loop) (p : ST1.Sphere) (J : AuxiliaryField) : Prop := wallBlue L p (J,walls false J)

/-- The field with the colour b for the point 0 at the loop L. -/
def paint (L : ST3.Loop) (b : Bool) (J : AuxiliaryField) : AuxiliaryField := if (Col L (pt 0) J ↔ b = true) then J else half J

theorem blue_occurs {L : ST3.Loop} {p : ST1.Sphere} {w : WallSample} :
    wallBlue L p w ↔ ∃ V, Occurs w.2 V ∧ V.loop = L ∧ ∃ s, p ∈ V.side s ∧ Zero4 (V.datum s) := by
  constructor
  · rintro ⟨n, h1, h2, s, h3, k, hk⟩
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h1
    have e : selectedWall w.2 n = V := by simp [selectedWall, hV]
    rw [e] at h2 h3 hk
    exact ⟨V, ⟨n, hV⟩, h2, s, h3, k, hk⟩
  · rintro ⟨V, ⟨n, hV⟩, h2, s, h3, k, hk⟩
    have e : selectedWall w.2 n = V := by simp [selectedWall, hV]
    exact ⟨n, by simp [hV], by rw [e]; exact h2, s, by rw [e]; exact h3, k, by rw [e]; exact hk⟩

theorem blue_same {S T : WallSystem} (h : SameSystem S T) {J J' : AuxiliaryField} {L : ST3.Loop} {p : ST1.Sphere} :
    wallBlue L p (J,S) ↔ wallBlue L p (J',T) := by
  have key : ∀ {S T : WallSystem} {J J' : AuxiliaryField}, SameSystem S T → wallBlue L p (J,S) → wallBlue L p (J',T) := by
    intro S T J J' h hb
    obtain ⟨V, hV, e, s, h1, h2⟩ := blue_occurs.1 hb
    obtain ⟨W, hW, k⟩ := h.1 V hV
    exact blue_occurs.2 ⟨W, hW, k.1.symm.trans e, s, sameWall_side k s ▸ h1, sameWall_datum k s ▸ h2⟩
  exact ⟨key h, key (sameSystem_symm h)⟩

theorem blue_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {S : WallSystem} (hS : ValidSystem false S) {J J' : AuxiliaryField}
    {L : ST3.Loop} {p : ST1.Sphere} : wallBlue (L.map f) (f p) (J,mapSystem f S) ↔ wallBlue L p (J',S) := by
  constructor
  · intro hb
    obtain ⟨V, hV, e, s, h1, h2⟩ := blue_occurs.1 hb
    obtain ⟨U, hU, rfl⟩ := (P1206.occurs_map f).1 hV
    rw [P1064.side_mapWall f (hS.1 U hU).1, f.injective.mem_set_image] at h1
    exact blue_occurs.2 ⟨U, hU, P1063.loop_map_injective f e, s, h1, h2⟩
  · intro hb
    obtain ⟨V, hV, rfl, s, h1, h2⟩ := blue_occurs.1 hb
    refine blue_occurs.2 ⟨_, P1064.occurs_mapSystem hV, rfl, s, ?_, h2⟩
    rw [P1064.side_mapWall f (hS.1 V hV).1]
    exact mem_image_of_mem _ h1

/-- Two points have the same colour at a wall exactly if they are on the same side. -/
theorem blue_two {J : AuxiliaryField} {S : WallSystem} (hS : ValidSystem false S) {V : S10.Wall} (hV : Occurs S V) {p q : ST1.Sphere}
    (hp : p ∉ V.loop.trace) (hq : q ∉ V.loop.trace) :
    (wallBlue V.loop p (J,S) ↔ wallBlue V.loop q (J,S)) ↔ q ∈ connectedComponentIn V.loop.traceᶜ p := by
  have hv := (hS.1 V hV).1
  have T := P209.sides hv .left
  have ex {p : ST1.Sphere} (hp : p ∉ V.loop.trace) : ∃ s, p ∈ V.side s := by
    rcases T.union.ge hp with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨s, hs⟩ := ex hp
  obtain ⟨t, ht⟩ := ex hq
  rw [wallBlue_iff (x := (J,S)) hS hV hs, wallBlue_iff (x := (J,S)) hS hV ht, side_component hv hs]
  have hz := P1827.zero4_opp (hS.1 V hV).2.1 s
  rcases P209.side_cases s t with rfl | rfl
  · exact ⟨fun _ => ht, fun _ => Iff.rfl⟩
  · exact ⟨fun h => by tauto, fun h => ((P209.sides hv s).disj.le_bot ⟨h, ht⟩).elim⟩

/-! ### The chart of two points -/

/-- The marks m.1, m.2, ∞. -/
def nm (m : ℂ × ℂ) : Fin 3 → ST1.Sphere := ![pt m.1, pt m.2, (OnePoint.infty : ST1.Sphere)]

theorem nm_distinct {m : ℂ × ℂ} (h : m.1 ≠ m.2) : ST2.DistinctMarks (nm m) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nm, pt]

theorem nm_chart {m : ℂ × ℂ} (h : m.1 ≠ m.2) :
    S16.prescribedNormalization (nm m) = (P1917.aff m.1 (m.2 - m.1) (sub_ne_zero.2 h.symm)).symm := by
  have ha := sub_ne_zero.2 h.symm
  unfold S16.prescribedNormalization
  congr 1
  obtain ⟨f, hf⟩ := P10.exists_frac (m.2 - m.1) m.1 0 1 (by simpa using ha)
  have hfa : f = P1917.aff m.1 (m.2 - m.1) ha := by
    refine Homeomorph.ext fun p => ?_
    rw [hf]
    induction p using OnePoint.rec with
    | infty => rw [P1917.aff_infty]; simp [P10.frac]; rfl
    | coe w =>
      have := P1917.aff_pt m.1 ha w
      refine Eq.trans ?_ this.symm
      simp [P10.frac, pt, add_comm]
  rw [← hfa]
  symm
  refine ST2.normalizingMap_unique (nm_distinct h) f ⟨_, _, _, _, by simpa using ha, hf⟩ fun i => ?_
  rw [hfa]
  fin_cases i
  · exact (P1917.aff_pt m.1 ha 0).trans (by simp [nm])
  · exact (P1917.aff_pt m.1 ha 1).trans (by simp [nm])
  · exact P1917.aff_infty m.1 ha

def mvT (m : ℂ × ℂ) (Γ : ST3.LoopCollection) : ST3.LoopCollection := ST3.mapCollection (S16.prescribedNormalization (nm m)) Γ
def mvL (m : ℂ × ℂ) (L : ST3.Loop) : ST3.Loop := L.map (S16.prescribedNormalization (nm m))

/-- The auxiliary field in the chart in which m.1, m.2 are 0 and 1. -/
def pullm (m : ℂ × ℂ) (J : AuxiliaryField) : AuxiliaryField := (P1916.zoomed ((m.1,m.2 - m.1),((0:PlaneField),J))).2

theorem pullm_eq {m : ℂ × ℂ} (h : m.1 ≠ m.2) (J : AuxiliaryField) : pullm m J = pull m.1 (m.2 - m.1) J := by
  have := P1916.zoomed_eq (y := (m.1,m.2 - m.1)) (sub_ne_zero.2 h.symm) ((0:PlaneField),J)
  exact (congrArg Prod.snd this).symm

theorem pullm_measurable : Measurable fun q : (ℂ × ℂ) × AuxiliaryField => pullm q.1 q.2 :=
  (P1916.zoomed_measurable.comp (((measurable_fst.fst).prodMk (measurable_fst.snd.sub measurable_fst.fst)).prodMk
    (measurable_const.prodMk measurable_snd))).snd

theorem pull_half (z : ℂ) {a : ℂ} (ha : a ≠ 0) (J : AuxiliaryField) : pull z a (half J) = half (pull z a J) := by
  have hc := P1917.conf_affine z ha
  have hne : (points (⊤:Window)).Nonempty := ⟨0, trivial⟩
  have e (k : PlaneField) : pull z a (reduceField commonPeriod k) = reduceField commonPeriod (MoT.S03F1.comp ⊤ (fun w => z + a * w) k) := by
    unfold pull
    rw [P1917.local_top]
    exact P348.pull_red hne hc k
  have r (k : PlaneField) : half (reduceField commonPeriod k) = reduceField commonPeriod (shift k (2 * heightGap)) := by
    refine Lib.N21_2Fin.reduce_eq_iff.2 ?_
    have h1 : reduceField commonPeriod (reduceField commonPeriod k : AuxiliaryField).rep = reduceField commonPeriod k :=
      Lib.N21_2Fin.reduce_rep commonPeriod_pos _
    obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 h1
    refine Lib.N21_2.reduce_eq_iff.1 ?_
    refine Lib.N21_2.reduce_eq_iff.2 ⟨j, ?_⟩
    refine DFunLike.ext _ _ fun φ => ?_
    have h2 := DFunLike.congr_fun hj φ
    simp only [Lib.N21_2.shift_apply] at h2 ⊢
    linarith
  conv_lhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos J, r, e, P53.comp_shift hc]
  conv_rhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos J, e, r]

/-- The colours of J at its loops, read in the moved chart. A Borel property of m and J. -/
def Comm (m : ℂ × ℂ) (J : AuxiliaryField) : Prop := ∀ n, (walls false J n).isSome = true →
  (Col (mvL m (selectedWall (walls false J) n).loop) (pt 0) (pullm m J) ↔ Col (selectedWall (walls false J) n).loop (pt m.1) J)

theorem comm_ae (H : P1761.WallInputs) (M : P1758.MapInputs) {m : ℂ × ℂ} (h : m.1 ≠ m.2) : ∀ᵐ J ∂auxiliaryLaw, Comm m J := by
  have ha := sub_ne_zero.2 h.symm
  have h2 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  filter_upwards [pull_walls H M m.1 ha, h2] with J hJ hn n _
  unfold Col
  rw [pullm_eq h, ← blue_same (J := J) hJ, mvL, nm_chart h]
  have e : (P1917.aff m.1 (m.2 - m.1) ha).symm (pt m.1) = pt 0 := by
    rw [Homeomorph.symm_apply_eq, P1917.aff_pt]; simp
  conv_lhs => rw [← e]
  exact blue_map _ (hn.valid false)

/-- Painting commutes with the change of the chart, when the two colour bits agree exactly for points on one side. -/
theorem paint_pull {m : ℂ × ℂ} (h : m.1 ≠ m.2) {J : AuxiliaryField} (hJ : Comm m J) (hv : ValidSystem false (walls false J))
    {V : S10.Wall} (hV : Occurs (walls false J) V) (h0 : pt 0 ∉ V.loop.trace) (hz : pt m.1 ∉ V.loop.trace) {b b' : Bool}
    (hb : b = b' ↔ pt m.1 ∈ connectedComponentIn V.loop.traceᶜ (pt 0)) :
    pullm m (paint V.loop b J) = paint (mvL m V.loop) b' (pullm m J) := by
  obtain ⟨n, hn⟩ := id hV
  have e : selectedWall (walls false J) n = V := by simp [selectedWall, hn]
  have h1 := hJ n (by simp [hn])
  rw [e] at h1
  have h2 := blue_two (J := J) hv hV h0 hz
  have hhalf : pullm m (half J) = half (pullm m J) := by rw [pullm_eq h, pullm_eq h, pull_half _ (sub_ne_zero.2 h.symm)]
  have h3 : (Col V.loop (pt 0) J ↔ b = true) ↔ (Col (mvL m V.loop) (pt 0) (pullm m J) ↔ b' = true) := by
    rw [h1]
    change ((Col V.loop (pt 0) J ↔ Col V.loop (pt m.1) J) ↔ _) at h2
    rw [← hb] at h2
    cases b <;> cases b' <;> simp at h2 ⊢ <;> tauto
  unfold paint
  by_cases hc : Col V.loop (pt 0) J ↔ b = true
  · rw [ite_eq_left hc, ite_eq_left (h3.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun k => hc (h3.2 k)), hhalf]

end CriticalFK.P1915
#print axioms CriticalFK.P1915.comm_ae
#print axioms CriticalFK.P1915.paint_pull
