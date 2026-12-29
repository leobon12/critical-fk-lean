import CriticalFK.P2026Image
import CriticalFK.P1897Field
import CriticalFK.P2083Gap2

/-! P2026, part 4: **the walls of BOTH parities move along with a similarity.** `P1915.pull_walls` says it for parity false. The shift of the field by a quarter of the period
exchanges the parities (`Turn.image`), a preliminary coupling has the walls of the field (`P1827.coupled_good`), and the shift commutes with the change of the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P2026
open S10 P208 P1018 P644.Fair
open P1897 (SameW)

/-- The shift by a quarter of the period. -/
def quarter : Turn where
  e := 1
  c₀ := heightGap
  k l := -((l + 1) / 4)
  T W := ⟨W.loop, W.leftPoint, (W.level + 1) % 4⟩
  π := id
  he := Or.inl rfl
  hπ := Or.inl fun _ => rfl
  mT := measurable_mk P209.measurable_loop P209.measurable_leftPoint
    ((measurable_of_countable fun l : ℤ => (l + 1) % 4).comp P209.measurable_level)
  loop _ := rfl
  valid _ h := h
  side _ _ _ := rfl
  parity p W h := by
    unfold WallParity at h ⊢
    show (W.level + 1) % 4 % 2 = _
    cases p <;> simp at h ⊢ <;> omega
  level W := by
    show 0 ≤ (W.level + 1) % 4 ∧ (W.level + 1) % 4 < 4
    omega
  datum W s := by
    rw [datum_eq, datum_eq]
    show (((W.level + 1) % 4 : ℤ) : ℝ) * heightGap + _ = 1 * ((W.level : ℝ) * heightGap + s.sign * heightGap) + _
    rw [Int.emod_def]
    unfold commonPeriod
    push_cast; ring
  inj W hW V hV h := by
    have k1 := congrArg Wall.loop h
    have k2 := congrArg Wall.leftPoint h
    have k3 := congrArg Wall.level h
    have h1 : W.loop = V.loop := k1
    have h2 : W.leftPoint = V.leftPoint := k2
    have h3 : (W.level + 1) % 4 = (V.level + 1) % 4 := k3
    have h4 : W.level = V.level := by have := hW.2; have := hV.2; omega
    cases W; cases V; cases h1; cases h2; cases h4; rfl

/-- J plus a quarter of the period. -/
def raise (J : AuxiliaryField) : AuxiliaryField := act 1 heightGap J
theorem raise_measurable : Measurable raise := measurable_act _ _
theorem raise_law : auxiliaryLaw.map raise = auxiliaryLaw := act_law (Or.inl rfl) _

/-- The walls of parity true are the walls of parity false of the raised field. -/
theorem raised_walls (H : P1761.WallInputs) : ∀ᵐ J ∂auxiliaryLaw, SameSystem (quarter.sys (walls true J)) (walls false (raise J)) := by
  have hb := (H.six.1 true).1
  have ib : IsProbabilityMeasure (preliminaryLaw true) := hb.1
  have h1 := P1827.coupled_good H (quarter.image H.cle hb)
  have h2 := ae_of_ae_map quarter.measurable_F.aemeasurable h1
  have h3 : ∀ᵐ x ∂preliminaryLaw true, SameSystem x.2 (walls true x.1) := (H.six.2.1 true).1.2.1
  rw [← hb.2.1]
  refine P202.ae_map_of measurable_fst ?_
  filter_upwards [h2, h3] with x a b
  refine P1915.sameSystem_trans (P1915.sameSystem_symm ?_) a.same
  have key : ∀ {W V : S10.Wall}, SameWall W V → SameWall (quarter.T W) (quarter.T V) := fun {W V} h =>
    ⟨h.1, h.2.1, congrArg (fun l : ℤ => (l + 1) % 4) h.2.2⟩
  constructor
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := quarter.occurs_sys.1 hW
    obtain ⟨U, hU, e⟩ := b.1 V hV
    exact ⟨_, quarter.occurs_sys.2 ⟨U, hU, rfl⟩, key e⟩
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := quarter.occurs_sys.1 hW
    obtain ⟨U, hU, e⟩ := b.2 V hV
    exact ⟨_, quarter.occurs_sys.2 ⟨U, hU, rfl⟩, key e⟩

theorem raise_eq (J : AuxiliaryField) : raise J = reduceField commonPeriod (shift J.rep heightGap) := by
  unfold raise act mv; rw [one_smul]

theorem pull_raise (z : ℂ) {a : ℂ} (ha : a ≠ 0) (J : AuxiliaryField) : P1915.pull z a (raise J) = raise (P1915.pull z a J) := by
  have hc := P1917.conf_affine z ha
  have hne : (points (⊤:Window)).Nonempty := ⟨0, trivial⟩
  have e (k : PlaneField) : P1915.pull z a (reduceField commonPeriod k) = reduceField commonPeriod (MoT.S03F1.comp ⊤ (fun w => z + a * w) k) := by
    unfold P1915.pull
    rw [P1917.local_top]
    exact P348.pull_red hne hc k
  have r (k : PlaneField) : raise (reduceField commonPeriod k) = reduceField commonPeriod (shift k heightGap) := by
    rw [raise_eq]
    have h1 : reduceField commonPeriod (reduceField commonPeriod k : AuxiliaryField).rep = reduceField commonPeriod k :=
      Lib.N21_2Fin.reduce_rep commonPeriod_pos _
    obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 h1
    refine Lib.N21_2.reduce_eq_iff.2 ⟨j, ?_⟩
    refine DFunLike.ext _ _ fun φ => ?_
    have h2 := DFunLike.congr_fun hj φ
    simp only [Lib.N21_2.shift_apply] at h2 ⊢
    linarith
  conv_lhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos J, r, e, P53.comp_shift hc]
  conv_rhs => rw [← Lib.N21_2Fin.reduce_rep commonPeriod_pos J, e, r]

/-- f carries the marked walls of T to those of S (`SameW`), from the image of the system under f⁻¹. -/
theorem sameW_of {f : ST3.Sphere ≃ₜ ST3.Sphere} {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) (h : SameSystem (mapSystem f.symm S) T) : SameW f S T := by
  have key : ∀ {W V : S10.Wall}, Occurs S W → SameWall (mapWall f.symm W) V → f '' V.loop.trace = W.loop.trace ∧ f '' V.left = W.left := fun {W V} hW e => by
    refine ⟨?_, ?_⟩
    · rw [← e.1]; exact P1897.image_symm_map f W.loop
    · rw [← e.2.1]
      refine (congrArg (f '' ·) (P204.wallImage_left f.symm (hS.1 W hW).1)).trans ?_
      rw [image_image]; simp
  constructor
  · intro W hW
    obtain ⟨V, hV, e⟩ := h.1 _ (P1064.occurs_mapSystem hW)
    exact ⟨V, hV, key hW e⟩
  · intro V hV
    obtain ⟨U, hU, e⟩ := h.2 V hV
    obtain ⟨W, hW, rfl⟩ := (P1206.occurs_map f.symm).1 hU
    exact ⟨W, hW, key hW e⟩

/-- The two parities together. -/
theorem sameW_both {f : ST3.Sphere ≃ₜ ST3.Sphere} {J K : AuxiliaryField} (h : ∀ p, SameW f (walls p J) (walls p K)) :
    SameW f (S11.comparisonWalls J) (S11.comparisonWalls K) := by
  have num : ∀ {J : AuxiliaryField} {W : S10.Wall}, Occurs (S11.comparisonWalls J) W ↔ ∃ p, Occurs (walls p J) W := fun {J W} => by
    constructor
    · rintro ⟨n, hn⟩
      unfold S11.comparisonWalls at hn
      split_ifs at hn
      exacts [⟨true, _, hn⟩, ⟨false, _, hn⟩]
    · rintro ⟨p, k, hk⟩
      cases p with
      | true => exact ⟨2 * k, by unfold S11.comparisonWalls; rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, hk]⟩
      | false => exact ⟨2 * k + 1, by unfold S11.comparisonWalls; rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, hk]⟩
  constructor
  · intro W hW
    obtain ⟨p, hp⟩ := num.1 hW
    obtain ⟨V, hV, e⟩ := (h p).1 W hp
    exact ⟨V, num.2 ⟨p, hV⟩, e⟩
  · intro W hW
    obtain ⟨p, hp⟩ := num.1 hW
    obtain ⟨V, hV, e⟩ := (h p).2 W hp
    exact ⟨V, num.2 ⟨p, hV⟩, e⟩

/-- Raising the levels does not change loops and sides. -/
theorem sameW_quarter {f : ST3.Sphere ≃ₜ ST3.Sphere} {S T S' T' : WallSystem} (h1 : SameSystem (quarter.sys S) S') (h2 : SameSystem (quarter.sys T) T')
    (h : SameW f S' T') : SameW f S T := by
  constructor
  · intro W hW
    obtain ⟨W', hW', e⟩ := h1.1 _ (quarter.occurs_sys.2 ⟨W, hW, rfl⟩)
    obtain ⟨V', hV', a, b⟩ := h.1 W' hW'
    obtain ⟨U, hU, g⟩ := h2.2 V' hV'
    obtain ⟨V, hV, rfl⟩ := quarter.occurs_sys.1 hU
    refine ⟨V, hV, ?_, ?_⟩
    · rw [← g.1, ← e.1] at a; exact a
    · rw [← g.2.1, ← e.2.1] at b; exact b
  · intro V hV
    obtain ⟨V', hV', g⟩ := h2.1 _ (quarter.occurs_sys.2 ⟨V, hV, rfl⟩)
    obtain ⟨W', hW', a, b⟩ := h.2 V' hV'
    obtain ⟨U, hU, e⟩ := h1.2 W' hW'
    obtain ⟨W, hW, rfl⟩ := quarter.occurs_sys.1 hU
    refine ⟨W, hW, ?_, ?_⟩
    · rw [← g.1, ← e.1] at a; exact a
    · rw [← g.2.1, ← e.2.1] at b; exact b

/-- **All marked walls move along with an affine map.** -/
theorem all_walls (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ J ∂auxiliaryLaw,
    SameW (P1917.aff z a ha) (S11.comparisonWalls J) (S11.comparisonWalls (P1915.pull z a J)) := by
  obtain ⟨m1, m2⟩ := P705.affine_field z ha
  have n1 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P2083.ae_nice H.six
  have w1 := P1915.pull_walls H M z ha
  have r1 := raised_walls H
  have r2 := r1
  rw [← m2] at r2
  have n2 := n1
  have w2 := w1
  rw [← raise_law] at n2 w2
  filter_upwards [n1, w1, r1, ae_of_ae_map m1.aemeasurable r2, ae_of_ae_map raise_measurable.aemeasurable n2,
    ae_of_ae_map raise_measurable.aemeasurable w2] with J a1 a2 a3 a4 a5 a6
  refine sameW_both fun p => ?_
  cases p with
  | false => exact sameW_of (a1.valid false) a2
  | true =>
    rw [pull_raise z ha] at a6
    exact sameW_quarter a3 a4 (sameW_of (a5.valid false) a6)

end CriticalFK.P2026
#print axioms CriticalFK.P2026.all_walls
