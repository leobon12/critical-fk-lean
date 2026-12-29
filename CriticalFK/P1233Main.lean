import CriticalFK.P1233Node
import CriticalFK.P1233Rank
import CriticalFK.P909Contracts
import CriticalFK.P909Plan

/-! P1233: `P909.Gap8`: the data of the levels above the leaves, from numbers alone. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1233
open S48 P658 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The almost sure properties of one input which `CallerExplores` gives. -/
def Exploring (x : FanInput) : Prop := ∀ J, I01.joinedDisk x.1.2 = some J → J.Exact →
    ∀ w a c, fanFrom J x.2 w a = some c → (c.target (seeded J x.2)).isSome →
      ∃ (τ : Tape) (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart c.disk.filling.2) (l : List (Piece E)),
      IsReroot E c.disk.filling c.sourceIndex r ∧
      Explores (E, τ) (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) l ∧
      ∀ (i : ℕ) ev, (I01.callerTrace (seeded J x.2) c)[i]? = some ev → ∃ P, l[i]? = some P ∧ P.filling = ev.child.filling ∧
        ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2, ∀ b, ev.child.dart (σ b) = c.disk.dart (r (P.dart b))

theorem joined_exact {p : ℕ} {D : S03.Disk p} {J : I01.JoinedDisk p D} (h : I01.joinedDisk D = some J) : J.Exact := by
  unfold I01.joinedDisk at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ h1.choose_spec

theorem exists_found {x : FanInput} (hx : Exploring x) {w : Window} {a : List ℕ} {J : I01.JoinedDisk x.1.1 x.1.2}
    (hJ : I01.joinedDisk x.1.2 = some J) {c : I01.FanCaller (ST1.representative J.sample.1)} (hc : fanFrom J x.2 w a = some c)
    (hw : callerSteps (seeded J x.2) c ≠ []) : Nonempty (Found x w a) := by
  have hne : I01.callerTrace (seeded J x.2) c ≠ [] := fun h => hw (by simp [callerSteps, h])
  have ht : (c.target (seeded J x.2)).isSome := by
    by_contra ht
    exact hne (P910.trace_nil (Option.not_isSome_iff_eq_none.1 ht))
  obtain ⟨τ, E, r, l, h1, h2, h3⟩ := hx J hJ (joined_exact hJ) w a c hc ht
  exact ⟨⟨(E, τ), l, J, hJ, joined_exact hJ, c, hc, hne, r, h1, h2, h3⟩⟩

/-- **One node.** -/
theorem node_data {Φ : FanSpace T Z} {z : Z} {X : ℕ → FanInput} {w : ℕ → Window} {d : ℕ} (hE : ∀ n, Exploring (X n))
    (h0 : Tendsto (fun n => (X n).1.1) atTop atTop) (hN : NumberConvergence Φ X w z d) {a : List ℕ} (ha : a.length < d) (hC : Calm X w a)
    (hsz : 0 < Φ.size z a) (hS : StepGeometry (T.step (Φ.node z a))) (hr : ∀ j, RegularDisk (T.disk (T.shift j (Φ.node z a))))
    (hR : Φ.path z a ∈ P660.RankSet) :
    ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ LateSmall T (Φ.node z a) A.level ∧ Ranked Φ z A := by
  set v := Φ.path z a with hvd
  have hcr : S07.CornerRegular v := hS.2.2.1.1
  have hv : P488.Ends v := ⟨hcr.1, hcr.2.1, hcr.2.2.1⟩
  have hv0 : 0 < v.1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  -- the exploration exists from some index on
  have hF : ∀ᶠ n in atTop, Nonempty (Found (X n) (w n) a) := by
    filter_upwards [P910.size_near hN ha.le hv0] with n ⟨J, hJ, c, hc, _, h1⟩
    refine exists_found (hE n) hJ hc fun h2 => ?_
    have h3 := (h1 ha).2
    rw [h2, List.length_nil, Nat.cast_zero, zero_div, zero_sub, abs_neg] at h3
    exact absurd ((le_abs_self _).trans_lt h3) (lt_irrefl _)
  obtain ⟨o, ho⟩ := eventually_atTop.1 hF
  have F (n : ℕ) : Found (X (n + o)) (w (n + o)) a := (ho (n + o) (Nat.le_add_left _ _)).some
  have hsh : Tendsto (fun n => n + o) atTop atTop := tendsto_add_atTop_nat o
  let k : ℕ → ℕ := fun n => (F n).size
  let q : ℕ → P488.Word := fun n => (F n).word
  have h2k (n : ℕ) : 2 ≤ k n := by
    have h1 : 2 ≤ (F n).E.1.1 := (F n).explores.1
    have h2 : (F n).E.1.1 = k n := (F n).isReroot.1
    omega
  have hk : Tendsto k atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop.comp (h0.comp hsh)).const_mul_atTop (half_pos hsz))
    filter_upwards [hsh.eventually (P910.size_near hN ha.le (half_pos hsz)), (h0.comp hsh).eventually_gt_atTop 0]
      with n ⟨J, hJ, c, hc, h1, _⟩ h2
    have h3 : |((F n).size : ℝ) / (X (n + o)).1.1 - Φ.size z a| < Φ.size z a / 2 :=
      (F n).unique hJ hc (fun J c => |(c.disk.filling.1 : ℝ) / (X (n + o)).1.1 - Φ.size z a| < Φ.size z a / 2) h1
    have h4 : (0 : ℝ) < (X (n + o)).1.1 := by exact_mod_cast h2
    have h5 : Φ.size z a / 2 < ((F n).size : ℝ) / (X (n + o)).1.1 := by linarith [(abs_lt.1 h3).1]
    exact ((lt_div_iff₀ h4).1 h5).le
  have hq (n : ℕ) : (S08.runLengths (q n).1 (q n).2).isSome := steps_valid (F n).target
  have hNW : NearWords k q v := fun ε hε => by
    filter_upwards [hsh.eventually (P910.size_near hN ha.le hε)] with n ⟨J, hJ, c, hc, _, h1⟩
    exact (F n).unique hJ hc (fun J c => PathNearLate ε c.disk.filling.1 (callerSplit (seeded J (X (n + o)).2) c)
      (callerSteps (seeded J (X (n + o)).2) c) v) (h1 ha)
  have hCW : CalmWords k q := fun δ hδ ε hε =>
    (hsh.eventually (hC δ hδ ε hε)).mono fun n hn s runs hm => hn _ (F n).chosen _ (F n).reads s runs hm
  obtain ⟨σ, hG⟩ := good_of hk hq hv hNW hCW
  let L : LevelData := ⟨fun n => (F n).E, fun n => (q n).1, fun n => (q n).2, fun n => (F n).ps, fun j n => σ n j (q n, v)⟩
  obtain ⟨h1, h2⟩ := P907.level_of (T := T) (t := Φ.node z a) (L := L) (k := k) (σ := σ) hk (fun n => by have := h2k n; omega)
    (fun n => (F n).isReroot.1) (fun n => (F n).explores) (fun _ _ => rfl) hG hS hr
  refine ⟨⟨o, L, fun n => (F n).cap, fun n => (F n).chosen, fun n => (F n).exact, fun n => (F n).caller, fun n => (F n).reads,
    fun n => (F n).reroot, fun n => (F n).isReroot, fun _ => rfl, fun _ => rfl, fun n => (F n).trace⟩, h1, h2, fun i => ?_⟩
  filter_upwards [rank_place hk hv.2.1 hR hG i, step_lt hG (P910.bySize_rank hv.2.1 hR i).1] with n g1 g2
  exact (F n).ranked g2 g1

theorem Gap8_of : CriticalFK.P909.Gap8 := by
  intro hCaller _ Ω Z _ _ _ _ T Φ hΦ d k w hw Q hQ hall
  have := hQ.1
  have h1 : ∀ᵐ z ∂Q, ∀ n, Exploring (z.1 n) ∧ (z.1 n).1.1 = k n := ae_all_iff.2 fun n => by
    have h := (P907.explores_ae hCaller (k n)).and (fanLaw_perimeter (k n))
    rw [← hQ.2.1 n] at h
    exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
  have h2 : ∀ᵐ y ∂Φ.law, (∀ a, 0 < Φ.size y a) ∧ (∀ a, StepGeometry (T.step (Φ.node y a))) ∧
      (∀ a j, RegularDisk (T.disk (T.shift j (Φ.node y a)))) ∧ ∀ a, Φ.path y a ∈ P660.RankSet := by
    have g : ∀ᵐ ω ∂T.law, ∀ j, RegularDisk (T.disk (T.shift j ω)) :=
      P488.shift_ae hΦ.1 (P := fun ω => RegularDisk (T.disk ω)) (hΦ.1.2.2.2.2.2.2.2.mono fun ω h => h.1)
    filter_upwards [P660.fan_good hΦ, P910.ranks_ae hΦ,
      ae_all_iff.2 fun a => ae_of_ae_map (hΦ.2.2.2.2.1 a).aemeasurable ((P660.node_law hΦ a).ae_le g)] with y a1 a2 a3
    exact ⟨fun a => P910.size_pos a1 a [], fun a => (a1 a).1, a3, a2⟩
  rw [← hQ.2.2] at h2
  filter_upwards [hall, h1, ae_of_ae_map measurable_snd.aemeasurable h2] with z ⟨g1, g2⟩ g3 ⟨g4, g5, g6, g7⟩ a ha
  have h0 : Tendsto (fun n => (z.1 n).1.1) atTop atTop := by simp only [fun n => (g3 n).2]; exact hw.1
  exact node_data (fun n => (g3 n).1) h0 g1 ha (g2 a ha) (g4 a) (g5 a) (g6 a) (g7 a)

end CriticalFK.P1233
#print axioms CriticalFK.P1233.Gap8_of
