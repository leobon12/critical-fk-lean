import CriticalFK.P1897Sweep
import CriticalFK.P1895
import CriticalFK.P1915Walls

/-! P1897: the signed field after a similarity. If the loops of two signed fields correspond under a similarity with the same
left sides, the second field is the first one, moved, plus a whole number of gaps. The partner of an ordinary wall is ordinary. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1897
open S10 S11 P1018 P1895
open IGBlueprint.Lib.N2_3 (oSet kSet oWin isOpen_oSet oSet_subset_kSet isCompact_kSet)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {J K : AuxiliaryField}

theorem onSphere_top : onSphere (⊤ : Window) = {pole}ᶜ := by
  ext x
  cases x with
  | none => exact ⟨fun ⟨y, _, h⟩ => absurd h (OnePoint.coe_ne_infty y), fun h => absurd rfl h⟩
  | some x => exact ⟨fun _ h => OnePoint.coe_ne_infty x h, fun _ => ⟨x, trivial, rfl⟩⟩

theorem no_crossing (hJ : Fine ε J) (C : Set ℂ) : crossing (walls false J) ⊤ C = ∅ := by
  refine eq_empty_of_forall_notMem fun L hL => ?_
  obtain ⟨⟨W, hW, e⟩, h, -⟩ := hL
  refine h ?_
  rw [onSphere_top]
  rintro x hx rfl
  exact hJ.pole W hW (e ▸ hx)

/-- **The same directed loops: the same field up to a whole number of gaps.** -/
theorem field_match (hε : Scales ε) (hJ : Fine ε J) (hK : Fine ε K) (hin : InsideSame ⊤ (walls false J) (walls false K)) :
    ∃ j : ℤ, J.rep = shift K.rep (j * heightGap) := by
  have h1 : ∀ s : Finset ℕ, IsPreconnected (oSet s) → (oSet s).Nonempty → ∃ j : ℤ, ∀ φ : Test (oWin s),
      J.rep (asTest ⊤ φ) - K.rep (asTest ⊤ φ) = j * (Real.pi / 2) * mass φ := by
    intro s hs hne
    obtain ⟨j, hj⟩ := fam_flat (E := oWin s) (restrictField (oWin s) J.rep - restrictField (oWin s) K.rep) fun i => by
      have h2 := star hε hJ hK hin hs hne (fun _ _ => trivial) ∅ ∅ (by rw [no_crossing hJ]; simp) (by rw [no_crossing hK]; simp) i
      have h3 : (∫ z, (step ∅ (walls false J) z - step ∅ (walls false K) z) * fam (oWin s) i z) = 0 := by simp [step]
      rw [h3] at h2
      have h4 : (restrictField (oWin s) J.rep - restrictField (oWin s) K.rep) (fam (oWin s) i) =
          J.rep (up s i) - K.rep (up s i) := by
        show restrictField (oWin s) J.rep _ - restrictField (oWin s) K.rep _ = _
        rw [MoT.S03F1.restrict_eval le_top, MoT.S03F1.restrict_eval le_top]; rfl
      rw [h4, ← h2]; simp [cis]
    refine ⟨j, fun φ => ?_⟩
    rw [← hj φ]
    show _ = restrictField (oWin s) J.rep φ - restrictField (oWin s) K.rep φ
    rw [MoT.S03F1.restrict_eval le_top, MoT.S03F1.restrict_eval le_top]
  obtain ⟨φ₀, hφ₀⟩ := IGBlueprint.Lib.N21_2Fin.exists_mass_one (V := (⊤ : Window)) ⟨0, trivial⟩
  have h2 : ∀ φ : PlaneTest, ∃ j : ℤ, J.rep φ - K.rep φ = j * (Real.pi / 2) * mass φ ∧ J.rep φ₀ - K.rep φ₀ = j * (Real.pi / 2) := by
    intro φ
    obtain ⟨s, s1, s2, -⟩ := exists_code (U := ⊤) isPreconnected_univ
      ((φ.hasCompactSupport.isCompact.union φ₀.hasCompactSupport.isCompact).union (isCompact_singleton (x := (0 : ℂ)))) (fun _ _ => trivial)
    obtain ⟨j, hj⟩ := h1 s s1 ⟨0, s2 (Or.inr rfl)⟩
    have h3 : ∀ ψ : PlaneTest, tsupport ψ ⊆ oSet s → J.rep ψ - K.rep ψ = j * (Real.pi / 2) * mass ψ := by
      intro ψ hψ
      have e0 : ((asTest (oWin s) ψ : Test (oWin s)) : ℂ → ℝ) = ψ := Lib.N2_3.coe_asTest ψ hψ
      have e : (asTest ⊤ (asTest (oWin s) ψ) : PlaneTest) = ψ := DFunLike.coe_injective (by
        rw [Lib.N2_3.coe_asTest (asTest (oWin s) ψ) (subset_univ _), e0])
      have h4 := hj (asTest (oWin s) ψ)
      rw [e] at h4
      rw [h4]; unfold mass; rw [e0]
    refine ⟨j, h3 φ fun x hx => s2 (Or.inl (Or.inl hx)), ?_⟩
    rw [h3 φ₀ fun x hx => s2 (Or.inl (Or.inr hx)), hφ₀, mul_one]
  obtain ⟨j, -, hj⟩ := h2 φ₀
  refine ⟨j, DFunLike.ext _ _ fun φ => ?_⟩
  obtain ⟨i, h3, h4⟩ := h2 φ
  rw [Lib.N25_2Pin.shift_apply]
  have h5 : (i : ℝ) * (Real.pi / 2) = j * (Real.pi / 2) := h4.symm.trans hj
  rw [h5] at h3
  show J.rep φ = _ + j * (Real.pi / 2) * mass φ
  linarith

/-- An ordinary and a shifted wall have different traces. -/
theorem no_twin (hJ : P209.Nice J) {W V : S10.Wall} (hW : Occurs (walls false J) W) (hV : Occurs (walls true J) V) :
    W.loop.trace ≠ V.loop.trace := by
  intro h
  have w1 := (hJ.valid false).1 W hW
  have v1 := (hJ.valid true).1 V hV
  have e := P209.loop_eq_of_trace_eq w1.1.1 v1.1.1 h
  have h1 := P208.sameWall_of_loop_eq w1.1 v1.1 e w1.2.2 v1.2.2 (hJ.lift false W hW) (hJ.lift true V hV)
  have p1 := w1.2.1
  have p2 := v1.2.1
  unfold WallParity at p1 p2
  rw [h1.2.2] at p1
  simp at p1 p2
  omega

/-- The walls of the comparison are the ordinary and the shifted walls. -/
theorem occurs_cmp {W : S10.Wall} : Occurs (comparisonWalls J) W ↔ ∃ p, Occurs (walls p J) W := by
  constructor
  · rintro ⟨n, hn⟩
    unfold comparisonWalls at hn
    split_ifs at hn
    exacts [⟨true, _, hn⟩, ⟨false, _, hn⟩]
  · rintro ⟨p, n, hn⟩
    cases p
    · refine ⟨2 * n + 1, ?_⟩
      unfold comparisonWalls
      rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]; exact hn
    · refine ⟨2 * n, ?_⟩
      unfold comparisonWalls
      rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]; exact hn

/-- The walls of T are those of S after the map e. -/
def SameW (e : ST3.Sphere ≃ₜ ST3.Sphere) (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → ∃ W', Occurs T W' ∧ e '' W'.loop.trace = W.loop.trace ∧ e '' W'.left = W.left) ∧
  ∀ W', Occurs T W' → ∃ W, Occurs S W ∧ e '' W'.loop.trace = W.loop.trace ∧ e '' W'.left = W.left

/-- The ordinary loops of K are those of J before the map e. -/
def LoopsVia (e : ST3.Sphere ≃ₜ ST3.Sphere) (J K : AuxiliaryField) : Prop :=
  ∀ L : ST3.Loop, (∃ W, Occurs (walls false K) W ∧ W.loop = L) ↔ ∃ W, Occurs (walls false J) W ∧ W.loop.map e.symm = L

theorem image_symm_map (e : ST3.Sphere ≃ₜ ST3.Sphere) (L : ST3.Loop) : e '' (L.map e.symm).trace = L.trace := by
  rw [P38.loop_map_trace, image_image]; simp

/-- **Ordinary walls have ordinary partners.** -/
theorem partners {e : ST3.Sphere ≃ₜ ST3.Sphere} (hJ : P209.Nice J) (h : LoopsVia e J K)
    (hS : SameW e (comparisonWalls J) (comparisonWalls K)) : SameW e (walls false J) (walls false K) := by
  have key : ∀ W', Occurs (walls false K) W' → ∃ W, Occurs (walls false J) W ∧ e '' W'.loop.trace = W.loop.trace ∧ e '' W'.left = W.left := by
    intro W' hW'
    obtain ⟨W₀, h0, h1⟩ := (h _).1 ⟨W', hW', rfl⟩
    obtain ⟨W, hW, a1, a2⟩ := hS.2 W' (occurs_cmp.2 ⟨_, hW'⟩)
    obtain ⟨p, hp⟩ := occurs_cmp.1 hW
    have h2 : W₀.loop.trace = W.loop.trace := by rw [← a1, ← h1, image_symm_map]
    cases p
    · exact ⟨W, hp, a1, a2⟩
    · exact absurd h2 (no_twin hJ h0 hp)
  refine ⟨fun W hW => ?_, key⟩
  obtain ⟨W', hW', h1⟩ := (h _).2 ⟨W, hW, rfl⟩
  obtain ⟨V, hV, a1, a2⟩ := key W' hW'
  have h2 : V.loop.trace = W.loop.trace := by rw [← a1, h1, image_symm_map]
  have v := hJ.valid false
  have h3 := P208.occurs_eq_of_loop_eq v hV hW (P209.loop_eq_of_trace_eq (v.1 V hV).1.1 (v.1 W hW).1.1 h2)
  subst h3
  exact ⟨W', hW', a1, a2⟩

/-- The loops of the added fields, and the pairing with the signed fields. -/
theorem loopsVia_of {e : ST3.Sphere ≃ₜ ST3.Sphere} {Ja Ja' : AuxiliaryField} (h1 : Paired Ja J) (h2 : Paired Ja' K)
    (h : SameSystem (mapSystem e.symm (walls false Ja)) (walls false Ja')) : LoopsVia e J K := by
  intro L
  rw [← h2 L]
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨V, ⟨n, hV⟩, s⟩ := h.2 W hW
    obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.1 hV
    obtain ⟨Y, hY, e1⟩ := (h1 _).1 ⟨X, ⟨n, hX⟩, rfl⟩
    exact ⟨Y, hY, by rw [e1, ← s.1]; rfl⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨X, ⟨n, hX⟩, e1⟩ := (h1 _).2 ⟨W, hW, rfl⟩
    obtain ⟨V, hV, s⟩ := h.1 (mapWall e.symm X) ⟨n, by rw [mapSystem, hX]; rfl⟩
    exact ⟨V, hV, by rw [← s.1, ← e1]; rfl⟩

/-- The jumps of K are those of the moved field. -/
theorem inside_moved {e : ST3.Sphere ≃ₜ ST3.Sphere} {T : AuxiliaryField} (hJ : ValidSystem false (walls false J)) (hK : ValidSystem false (walls false K))
    (hT : ValidSystem false (walls false T)) (h : SameSystem (mapSystem e.symm (walls false J)) (walls false T))
    (hS : SameW e (walls false J) (walls false K)) : InsideSame ⊤ (walls false K) (walls false T) := by
  have key : ∀ {W V W' : S10.Wall}, Occurs (walls false J) W → SameWall (mapWall e.symm W) V → Occurs (walls false T) V → Occurs (walls false K) W' →
      e '' W'.loop.trace = W.loop.trace → e '' W'.left = W.left → W'.loop = V.loop ∧ W'.left = V.left := by
    intro W V W' hW s hV hW' a1 a2
    have b1 : W'.loop.trace = V.loop.trace := by
      refine e.injective.image_injective ?_
      rw [a1, ← s.1]; exact (image_symm_map e W.loop).symm
    refine ⟨P209.loop_eq_of_trace_eq (hK.1 W' hW').1.1 (hT.1 V hV).1.1 b1, ?_⟩
    have b2 : (mapWall e.symm W).left = e.symm '' W.left := P204.wallImage_left e.symm (hJ.1 W hW).1
    rw [← s.2.1, b2, ← a2, image_image]; simp
  intro L _
  funext z
  by_cases h1 : ∃ W, Occurs (walls false K) W ∧ W.loop = L
  · obtain ⟨W', hW', rfl⟩ := h1
    obtain ⟨W, hW, a1, a2⟩ := hS.2 W' hW'
    obtain ⟨V, hV, s⟩ := h.1 _ (P1064.occurs_mapSystem hW)
    obtain ⟨b1, b2⟩ := key hW s hV hW' a1 a2
    rw [jump_eq hK hW', b1, jump_eq hT hV, leftSign, leftSign, b2]
  · have h2 : ¬ ∃ W, Occurs (walls false T) W ∧ W.loop = L := by
      rintro ⟨V, hV, rfl⟩
      obtain ⟨X, ⟨n, hX⟩, s⟩ := h.2 V hV
      obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hX
      obtain ⟨W', hW', a1, a2⟩ := hS.1 W ⟨n, hW⟩
      exact h1 ⟨W', hW', (key ⟨n, hW⟩ s hV hW' a1 a2).1⟩
    rw [jump_none h1, jump_none h2]

end CriticalFK.P1897
#print axioms CriticalFK.P1897.field_match
#print axioms CriticalFK.P1897.partners
#print axioms CriticalFK.P1897.loopsVia_of
#print axioms CriticalFK.P1897.inside_moved
