import CriticalFK.P1818Read
import CriticalFK.P484LengthMeas
import CriticalFK.P1758Gaps

/-! P1818, part 2: the inside of a loop of the ring in a chart; near the line the chart lies in the ring. The length read there is a
Borel function of the field in the ring and the loop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1818
open InteractingSLE.WangWu
open CriticalFK.P1602 (protoWindow)


/-! ## A neighbourhood of the line in the half-plane -/

def An (m : ℕ) : Set ℂ := {w | 1 - 1 / ((m : ℝ) + 2) < ‖w‖ ∧ ‖w‖ < 1}

theorem an_open (m : ℕ) : IsOpen (An m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def edgeWin (m : ℕ) : Window :=
  ⟨points hWin ∩ S04.cayley ⁻¹' {w | 1 - 1 / ((m : ℝ) + 2) < ‖w‖},
    P189.conf_cayley.diff.continuousOn.isOpen_inter_preimage hWin.isOpen (isOpen_lt continuous_const continuous_norm)⟩

theorem edge_le (m : ℕ) : edgeWin m ≤ hWin := fun _ h => h.1

theorem cayley_lt {z : ℂ} (hz : z ∈ points hWin) : ‖S04.cayley z‖ < 1 := by
  have := P189.conf_cayley.maps hz
  rwa [P189.points_disk, mem_ball_zero_iff] at this

theorem cayley_an {m : ℕ} {z : ℂ} (hz : z ∈ points (edgeWin m)) : S04.cayley z ∈ An m := ⟨hz.2, cayley_lt hz.1⟩

theorem edge_flat (m : ℕ) : FlatEdge (edgeWin m) univ := by
  refine ⟨isOpen_univ, fun x _ => ?_⟩
  have h0 : (x : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have hc : ContinuousAt S04.cayley (x : ℂ) := by
    unfold S04.cayley
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
  have h1 : ‖S04.cayley (x : ℂ)‖ = 1 := P91.cayley_mem x
  have h2 : ∀ᶠ z in 𝓝 (x : ℂ), 1 - 1 / ((m : ℝ) + 2) < ‖S04.cayley z‖ := by
    refine hc.norm.eventually (lt_mem_nhds ?_)
    show _ < ‖S04.cayley (x : ℂ)‖; rw [h1]
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨r, hr, ?_⟩
  ext z
  constructor
  · rintro ⟨h4, h5⟩; exact ⟨h5, h4.1⟩
  · rintro ⟨h4, h5⟩; exact ⟨⟨h5, h3 z h4⟩, h4⟩

/-! ## The chart of the inside -/

def rm (n : ℕ) (l : ST3.Loop) : ℂ → ℂ := S05M2.rmap (P39.complementWindow l) (TopologicalSpace.denseSeq ℂ n)

/-- The base point number n lies inside, and the chart maps the annulus into the ring. -/
def Ok (n m : ℕ) (l : ST3.Loop) : Prop :=
  TopologicalSpace.denseSeq ℂ n ∈ jordanIn (P39.planeTrace l) ∧
  S05M2.Disky (P39.complementWindow l) (TopologicalSpace.denseSeq ℂ n) ∧
  ∀ j, TopologicalSpace.denseSeq ℂ j ∈ An m →
    1/2 ≤ ‖rm n l (TopologicalSpace.denseSeq ℂ j) - 10‖ ∧ ‖rm n l (TopologicalSpace.denseSeq ℂ j) - 10‖ ≤ 3

theorem measurableSet_ok (n m : ℕ) : MeasurableSet {l | Ok n m l} := by
  refine ((measurable_id.prodMk measurable_const) P39.plane_inside_membership_measurable).inter
    (((measurable_id.prodMk measurable_const) P39.riemann_locus_measurable).inter ?_)
  refine P484.measurableSet_all fun j => ?_
  by_cases hj : TopologicalSpace.denseSeq ℂ j ∈ An m
  · simp only [hj, true_imp_iff]
    have h1 : Measurable fun l => ‖rm n l (TopologicalSpace.denseSeq ℂ j) - 10‖ :=
      ((P484.measurable_rmapAt _ _).sub_const _).norm
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)
  · simp [hj]

theorem an_ball {m : ℕ} : An m ⊆ Metric.ball 0 1 := fun _ hz => mem_ball_zero_iff.2 hz.2

theorem ok_maps {n m : ℕ} {l : ST3.Loop} (h : Ok n m l) : MapsTo (rm n l) (An m) (points protoWindow) := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨hb, -, -⟩ := S05M2.rmap_isNorm h2
  have hd : DifferentiableOn ℂ (rm n l) (An m) := hb.1.mono an_ball
  have hi : InjOn (rm n l) (An m) := hb.2.injOn.mono an_ball
  have ho : IsOpen (rm n l '' An m) := QuantumZipper.CA.isOpen_image_of_injOn (an_open m) hd hi (an_open m) Subset.rfl
  have hc : ∀ z ∈ An m, rm n l z ∈ {w : ℂ | 1/2 ≤ ‖w - 10‖ ∧ ‖w - 10‖ ≤ 3} := fun z hz => by
    have h4 : z ∈ closure (An m ∩ range (TopologicalSpace.denseSeq ℂ)) :=
      (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter (an_open m) hz
    have h5 : ContinuousWithinAt (rm n l) (An m ∩ range (TopologicalSpace.denseSeq ℂ)) z :=
      (hd.continuousOn z hz).mono inter_subset_left
    refine closure_minimal ?_ ?_ (h5.mem_closure_image h4)
    · rintro _ ⟨w, ⟨hw, j, rfl⟩, rfl⟩; exact h3 j hw
    · have hn : Continuous fun w : ℂ => ‖w - 10‖ := by fun_prop
      exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  intro z hz
  refine ⟨?_, ?_⟩
  · have h6 : Disjoint (rm n l '' An m) (Metric.ball 10 (1/2)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ h7
      rw [Metric.mem_ball, dist_eq_norm] at h7
      exact absurd (hc w hw).1 (not_le.2 h7)
    have h7 := h6.closure_right ho
    rw [closure_ball _ (by norm_num)] at h7
    by_contra hn
    refine Set.disjoint_left.1 h7 ⟨z, hz, rfl⟩ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]; exact not_lt.1 hn
  · have h6 : rm n l '' An m ⊆ interior (Metric.closedBall 10 3) := interior_maximal (by
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (hc w hw).2) ho
    rw [interior_closedBall _ (by norm_num)] at h6
    have := h6 ⟨z, hz, rfl⟩
    rwa [Metric.mem_ball, dist_eq_norm] at this

/-- Near its boundary the inside of a loop of the ring lies in the ring. -/
theorem exists_ok {l : ST3.Loop} (hs : l.IsSimple) (ht : l.trace ⊆ onSphere protoWindow) : ∃ n m, Ok n m l := by
  have hi : (OnePoint.infty : ST3.Sphere) ∉ l.trace := fun h => by
    obtain ⟨z, -, hz⟩ := ht h; exact OnePoint.coe_ne_infty z hz
  have hJ := P39.planeTrace_jordan hs hi
  have hne : (jordanIn (P39.planeTrace l)).Nonempty := by
    obtain ⟨h, -, h2⟩ := exists_homeomorph_jordanIn hJ
    exact h2 ▸ ⟨h 0, 0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨_, hz, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (isOpen_jordanIn hJ) hne
  obtain ⟨h1, -, -⟩ := P39.interiorMap_spec hJ hz
  change SupercriticalConformalCovariance.IsConformalBijection (rm n l) _ _ at h1
  have hsub : P39.planeTrace l ⊆ points protoWindow := fun w hw => by
    obtain ⟨u, hu, e⟩ := ht hw
    rwa [← OnePoint.coe_injective e]
  -- the part of the inside which is not in the ring is compact
  let C : Set ℂ := closure (jordanIn (P39.planeTrace l)) \ points protoWindow
  have hC : IsCompact C := (isBounded_jordanIn hJ).isCompact_closure.diff protoWindow.isOpen
  have hCi : C ⊆ jordanIn (P39.planeTrace l) := fun w hw => by
    have := hw.1
    rw [closure_jordanIn hJ] at this
    exact this.resolve_right fun h => hw.2 (hsub h)
  let ι := Function.invFunOn (rm n l) (Metric.ball 0 1)
  have hι : ContinuousOn ι (jordanIn (P39.planeTrace l)) := by
    rw [← h1.2.image_eq]
    exact (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball h1.1 h1.2.injOn).continuousOn
  have hK : IsCompact (ι '' C) := hC.image_of_continuousOn (hι.mono hCi)
  have hKb : ∀ w ∈ ι '' C, ‖w‖ < 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : w ∈ rm n l '' Metric.ball 0 1 := h1.2.image_eq.symm ▸ hCi hw
    exact mem_ball_zero_iff.1 (Function.invFunOn_mem h2)
  obtain ⟨ρ, hρ, hKρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ w ∈ ι '' C, ‖w‖ ≤ ρ := by
    rcases (ι '' C).eq_empty_or_nonempty with he | hn
    · exact ⟨0, one_pos, fun w hw => by rw [he] at hw; exact hw.elim⟩
    · obtain ⟨w, hw, hm⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
      exact ⟨‖w‖, hKb w hw, fun v hv => hm hv⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hρ)
  refine ⟨n, m, hz, P39.jordan_disky hJ hz, fun j hj => ?_⟩
  set q := TopologicalSpace.denseSeq ℂ j
  have hq := an_ball hj
  have h3 : rm n l q ∈ points protoWindow := by
    by_contra hc
    have h4 : rm n l q ∈ C := ⟨subset_closure (h1.2.mapsTo hq), hc⟩
    have h5 : ι (rm n l q) = q := h1.2.injOn (Function.invFunOn_mem ⟨q, hq, rfl⟩) hq (Function.invFunOn_eq ⟨q, hq, rfl⟩)
    have h6 := hKρ _ ⟨_, h4, h5⟩
    have h7 := hj.1
    have h8 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact ⟨h3.1.le, h3.2.le⟩

/-! ## The reader -/

def chart (n m : ℕ) (l : ST3.Loop) : ℂ → ℂ :=
  if Ok n m l then fun z => rm n l (S04.cayley z) else fun z => 23/2 + S04.cayley z

theorem chart_conf (n m : ℕ) (l : ST3.Loop) : Conf (chart n m l) (edgeWin m) protoWindow := by
  have c : Conf S04.cayley (edgeWin m) dWin :=
    ⟨P189.conf_cayley.diff.mono (edge_le m), P189.conf_cayley.inj.mono (edge_le m), fun z hz => P189.conf_cayley.maps hz.1⟩
  unfold chart
  split_ifs with h
  · obtain ⟨hb, -, -⟩ := S05M2.rmap_isNorm h.2.1
    exact ⟨(hb.1.mono an_ball).comp c.diff fun z hz => cayley_an hz,
      (hb.2.injOn.mono an_ball).comp c.inj fun z hz => cayley_an hz, fun z hz => ok_maps h (cayley_an hz)⟩
  · refine ⟨c.diff.const_add _, fun z hz w hw e => c.inj hz hw (add_left_cancel e), fun z hz => ?_⟩
    have h1 := cayley_lt hz.1
    have e : (23/2 + S04.cayley z - 10 : ℂ) = 3/2 + S04.cayley z := by ring
    have h2 : ‖(3/2 : ℂ)‖ = 3/2 := by norm_num
    change 1/2 < ‖(23/2 + S04.cayley z - 10 : ℂ)‖ ∧ ‖(23/2 + S04.cayley z - 10 : ℂ)‖ < 3
    rw [e]
    have h3 := norm_add_le (3/2 : ℂ) (S04.cayley z)
    have h4 := norm_sub_le (3/2 + S04.cayley z : ℂ) (S04.cayley z)
    rw [add_sub_cancel_right] at h4
    rw [h2] at h3 h4
    constructor <;> linarith

def readAt (n m : ℕ) (p : Fld protoWindow × ST3.Loop) : ℝ≥0∞ :=
  total (edgeWin m) (chg 2 (edgeWin m) (chart n m p.2) p.1)

theorem measurable_readAt (n m : ℕ) : Measurable (readAt n m) := by
  have h1 := S05M6.measurable_chg_family (Ω := ST3.Loop) 2 (U := protoWindow) (V := edgeWin m) (F := chart n m)
    (chart_conf n m) fun z _ => by
      have e : (fun l => chart n m l z) = fun l => if Ok n m l then rm n l (S04.cayley z) else 23/2 + S04.cayley z := by
        funext l; unfold chart; split_ifs <;> rfl
      rw [e]
      exact Measurable.ite (measurableSet_ok n m) (P484.measurable_rmapAt _ _) measurable_const
  exact (measurable_total (edge_flat m)).comp h1

/-- **The reader of the length.** If it is right for all good charts, it is right for the chosen one. -/
theorem exists_reader : ∃ Λ : Fld protoWindow × ST3.Loop → ℝ, Measurable Λ ∧
    ∀ (k : Fld protoWindow) (l : ST3.Loop) (x : ℝ), l.IsSimple → l.trace ⊆ onSphere protoWindow → 0 ≤ x →
      (∀ n m, Ok n m l → ENNReal.ofReal (S04.boundaryScale 2) * readAt n m (k,l) = ENNReal.ofReal x) → Λ (k,l) = x := by
  have hex : ∀ p : Fld protoWindow × ST3.Loop, ∃ i : ℕ, Ok i.unpair.1 i.unpair.2 p.2 ∨ ∀ j : ℕ, ¬ Ok j.unpair.1 j.unpair.2 p.2 := fun p => by
    by_cases h : ∃ i : ℕ, Ok i.unpair.1 i.unpair.2 p.2
    · exact h.imp fun i hi => .inl hi
    · exact ⟨0, .inr (not_exists.1 h)⟩
  have hm : Measurable fun p => readAt (Nat.find (hex p)).unpair.1 (Nat.find (hex p)).unpair.2 p :=
    Measurable.find (fun i : ℕ => measurable_readAt i.unpair.1 i.unpair.2) (fun i => by
      have h2 : MeasurableSet {l | ∀ j : ℕ, ¬ Ok j.unpair.1 j.unpair.2 l} :=
        P484.measurableSet_all fun j => (measurableSet_ok _ _).compl
      exact measurable_snd ((measurableSet_ok i.unpair.1 i.unpair.2).union h2)) hex
  refine ⟨fun p => (ENNReal.ofReal (S04.boundaryScale 2) * readAt (Nat.find (hex p)).unpair.1 (Nat.find (hex p)).unpair.2 p).toReal,
    (hm.const_mul _).ennreal_toReal, fun k l x hs ht hx h => ?_⟩
  have h1 := (Nat.find_spec (hex (k,l))).resolve_right fun hn => by
    obtain ⟨n, m, h2⟩ := exists_ok hs ht
    refine hn (Nat.pair n m) ?_
    rw [Nat.unpair_pair]; exact h2
  dsimp only
  rw [h _ _ h1, ENNReal.toReal_ofReal hx]

end CriticalFK.P1818
#print axioms CriticalFK.P1818.exists_reader
