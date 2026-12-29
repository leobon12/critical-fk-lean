import CriticalFK.P1864Slots
import CriticalFK.P231Drawn
import CriticalFK.P357Walls

/-! P1864: the facts on the full layer which hold at every visited node (`facts_ae`): the drawn half layers fill it, its labels are read from
the field, and both labels occur (`both_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 S11 P223 P227

/-- The labels are read from the field. -/
def ReadsAll (D : Window) (m : ℝ) (g : PlaneField) : Prop :=
  ∀ i, CellIndex D (fullLayer D m (restrictField D g)) i → P209.Tame (cell D (fullLayer D m (restrictField D g)) i) →
    P209.Reads (cell D (fullLayer D m (restrictField D g)) i) g ((fullLayer D m (restrictField D g)).label i)

/-- The mean of the window is read from the field. -/
def ReadsSelf (D : Window) (m : ℝ) (g : PlaneField) : Prop := P209.Tame D → P209.Reads D g (m * heightGap)

/-- The facts at one node. -/
def NodeFacts (D : Window) (m : ℝ) (g : PlaneField) : Prop :=
  GoodW D (m * heightGap) (restrictField D g) ∧ P231.SideFine D (m * heightGap) (restrictField D g) ∧ ReadsAll D m g ∧ ReadsSelf D m g

theorem meas_facts : MeasurableSet {y : Window × ℝ × PlaneField | NodeFacts y.1 y.2.1 y.2.2} := by
  have h1 : U6_1a := P201.U6_1a_new
  have hs := P214.famMeas_of h1
  have mr : Measurable fun y : Window × ℝ × PlaneField => (y.1, y.2.1 * heightGap, y.2.2) :=
    measurable_fst.prodMk ((measurable_snd.fst.mul_const _).prodMk measurable_snd.snd)
  have a1 : MeasurableSet {y : Window × ℝ × PlaneField | GoodW y.1 (y.2.1 * heightGap) (restrictField y.1 y.2.2)} := by
    convert mr (measurable_good h1 ⊤) using 1
    ext y; exact ⟨fun h => ⟨le_top, h⟩, fun h => h.2⟩
  have a2 : MeasurableSet {y : Window × ℝ × PlaneField | P231.SideFine y.1 (y.2.1 * heightGap) (restrictField y.1 y.2.2)} :=
    mr (P231.measurable_sideFine h1)
  have mA : Measurable fun y : Window × ℝ × PlaneField => fullLayer y.1 y.2.1 (restrictField y.1 y.2.2) :=
    meas_full hs (U := ⊤) measurable_fst measurable_snd.fst measurable_snd.snd fun _ => le_top
  have mc := fun i => P209.meas_cell (α := Window × ℝ × PlaneField) measurable_fst mA i
  have a3 : MeasurableSet {y : Window × ℝ × PlaneField | ReadsAll y.1 y.2.1 y.2.2} := by
    simp only [ReadsAll, ofPred_forall]
    refine .iInter fun i => P212.meas_imp ((measurable_fst.prodMk mA) (P202.measurableSet_cellIndex i))
      (P212.meas_imp ((mc i) P209.measurableSet_tame) ?_)
    exact (((mc i).prodMk measurable_snd.snd).prodMk ((P202.measurable_label_apply i).comp mA)) (P209.measurableSet_reads ⊤)
  have a4 : MeasurableSet {y : Window × ℝ × PlaneField | ReadsSelf y.1 y.2.1 y.2.2} := by
    simp only [ReadsSelf]
    refine P212.meas_imp (measurable_fst P209.measurableSet_tame) ?_
    exact ((measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_snd.fst.mul_const heightGap)) (P209.measurableSet_reads ⊤)
  exact a1.inter (a2.inter (a3.inter a4))

theorem facts_null {x : QuantumChart} {D : Window} (h : Tame x D) (m : ℝ) :
    ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), ∀ g : PlaneField, restrictField D g = T → NodeFacts D m g := by
  have h1 : U6_1a := P201.U6_1a_new
  have hD := tame_dirichlet h
  have k : (∀ c : ℝ, ∀ᵐ T ∂gffLaw D (fun _ => c * heightGap), Inn D c T) ∧ ∀ c : ℝ, ∀ᵐ T ∂gffLaw D (fun _ => c * heightGap), P231.Out D c T := by
    rcases (tame_field h).1 with h | ⟨w, F, hF, h0, rfl⟩
    · exact ⟨inn_jordan h1 h, P231.out_jordan h1 h⟩
    · exact ⟨inn_image h1 hF h0, P231.out_image h1 hF h0⟩
  have hself : ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), P209.Tame D → P209.Reads D T (m * heightGap) := by
    by_cases ht : P209.Tame D
    · have e : (gffLaw D fun _ => m * heightGap).map (restrictField D) = gffLaw D fun _ => m * heightGap := by
        have : (restrictField D : Fld D → Fld D) = id := funext fun T => P214.restrictField_self' D T
        rw [this, Measure.map_id]
      exact (P209.reads_ae le_rfl (P202.admissible_of_dirichlet hD) ht e).mono fun T h _ => h
    · exact ae_of_all _ fun T h => absurd h ht
  filter_upwards [hself, good_ae h1 D ⟨hD, k.1⟩ (m * heightGap), P231.sideFine_ae h1 D ⟨hD, k.2⟩ (m * heightGap), P209.fibre_reads h1 hD (m * heightGap)]
    with T e a b c g hg
  subst hg
  exact ⟨a, b, fun i hi ht => (P209.restrict_read (P202.cell_le' _ _ _) ht _ _).1 (c i hi ht), fun ht => (P209.restrict_read le_rfl ht _ _).1 (e ht)⟩

/-! ### Both labels -/

/-- Both labels occur. -/
def BothM (D : Window) (A : Layer) (d : ℝ) : Prop :=
  (∃ z ∈ points D, z ∉ A.trace ∧ layerMean D A z = d - 2 * heightGap) ∧ ∃ z ∈ points D, z ∉ A.trace ∧ layerMean D A z = d + 2 * heightGap

/-- There is a bounded side of a wall where both labels occur for every constant. -/
theorem one_window (h6 : P6_1) : ∃ F, IsJordanWindow F ∧ P209.Tame F := by
  have hN := P209.ae_nice P201.U6_1a_new h6.1 h6.2.1 h6.2.2.2.1
  have : IsProbabilityMeasure (preliminaryLaw false) := (h6.1 false).1.1
  have hp : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (h6.1 false).1.2.1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨J, hJ⟩ := hN.exists
  obtain ⟨W, hW⟩ := hJ.nonempty false
  have hWv := P202.valid_of (hJ.valid false) hW
  have hno := hJ.noPole false W hW
  obtain ⟨s, hs⟩ : ∃ s, pole ∉ W.side s := by
    by_contra hn
    push Not at hn
    exact (P209.sides hWv .left).disj.le_bot ⟨hn .left, hn Side.left.opp⟩
  exact ⟨_, P220.disk_jordan hWv hno hs, (hJ.side false W hW s).tame⟩

theorem both_disk (h6 : P6_1) (m : ℝ) : ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), BothM dWin (fullLayer dWin m k) (m * heightGap) := by
  obtain ⟨F, hF, hT⟩ := one_window h6
  have h1 : U6_1a := P201.U6_1a_new
  obtain ⟨f, hf⟩ : ∃ f, JordanConformalMap f F := P214.exists_jordanMap hF
  have h2 := P357.both_labels h1 hF.2 (P212.isDirichlet_of_jordan hF) hT (m * heightGap)
  filter_upwards [disk_full h1 hf m, P212.ae_pull (P212.conf_back hf) P214.adm_disk h2] with k a b
  have key : ∀ v, (∃ i, CellIndex F (P202.tv F (m * heightGap) (P212.pull (P212.conf_back hf) k)) i ∧
      (P202.tv F (m * heightGap) (P212.pull (P212.conf_back hf) k)).label i = v) →
      ∃ z ∈ points dWin, z ∉ (fullLayer dWin m k).trace ∧ layerMean dWin (fullLayer dWin m k) z = v := by
    rintro v ⟨i, hi, hv⟩
    have hy := P211.cell_nonempty hi
    have hy' := P202.cell_le _ _ _ hy
    change _ ∈ points (P202.offL _ _) at hy'
    rw [P202.points_offL] at hy'
    obtain ⟨z, hz, e⟩ := (P212.conf hf).2.surjOn hy'.1
    have hz' : z ∈ IGBlueprint.D := by
      have : z ∈ points dWin := hz
      rwa [P212.pD] at this
    obtain ⟨a1, a2⟩ := a z hz'
    refine ⟨z, hz, fun h => hy'.2 ?_, ?_⟩
    · rw [← e]; exact a1.1 h
    · rw [a2, ← hv, e]; exact P202.layerMean_of_mem hy
  exact ⟨key _ b.1, key _ b.2⟩

open K13 P1832 P1853

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- What holds for the free field of the disk with an integer constant holds for the scalar field of every visited caller. -/
theorem disks_ae {R : ℝ → Fld dWin → Prop} (hR : ∀ z : ℤ, ∀ᵐ k ∂gffLaw dWin (fun _ => (z : ℝ) * heightGap), R z k) (hq : IsExploration q Λ)
    (hF : ∀ᵐ r ∂(Λ ⊗ₘ q), P231.Fair r.2.1.1.1) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → R (caller r.2.1 n).node.mean (unitScalar K13.depth (baseOf r.2) 0 n) := by
  have hN : ∀ (z : ℤ) ρ, P231.LengthLaw ρ → ∀ᵐ w ∂P231.treeMix ρ (z * heightGap), (fun w : P231.TreeSp => R z w.1.2) w := by
    intro z ρ hρ
    have := P231.rootLaw_prob P158.l44 hρ
    have := P231.fld_prob (z * heightGap)
    have := P157.tree_prob
    have h1 : ∀ᵐ x ∂P231.rootMix ρ (z * heightGap), R z x.2 := Measure.quasiMeasurePreserving_snd.ae (hR z)
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, ∀ z : ℤ, Met r.2.1 n → (caller r.2.1 n).node.mean * heightGap = z * heightGap →
      R z (unitScalar K13.depth (baseOf r.2) 0 n) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (slotCaller K13.depth b 0 n).kind ≠ 1
    · refine (slot_good P158.l44 _ (hN z) hq n (birth_of (birth_tour hq n) hk) 0).mono fun r hr hn hz => ?_
      have := P157.tree_prob
      exact (hr hn.1 hz).exists.choose_spec
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd hb (met_kind hn b)
  filter_upwards [h1, hF] with r a f n hn
  obtain ⟨m, t, a', V, hC, e⟩ := P231.slot_at hn.1
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (caller r.2.1 n).node.mean = z := by
    have hp := hC.present
    unfold caller
    rw [e]
    rw [P231.caller_node hC.wall] at hp ⊢
    exact P231.present_int f (P231.occurs_of f hC.wall hC.parity) t a' hp
  rw [hz]; exact a n z hn (by rw [hz])

theorem disks_both (h6 : P6_1) (hq : IsExploration q Λ) (hF : ∀ᵐ r ∂(Λ ⊗ₘ q), P231.Fair r.2.1.1.1) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → BothM dWin (diskLayer r n) ((caller r.2.1 n).node.mean * heightGap) :=
  disks_ae (R := fun m k => BothM dWin (fullLayer dWin m k) (m * heightGap)) (fun z => both_disk h6 z) hq hF

/-- Both labels in the disk give both labels in the domain. -/
theorem both_node {x : QuantumChart} {D : Window} (h : Fits x D) {A B : Layer} (hf : FullIn x D A B) {d : ℝ} (hA : BothM dWin A d) : BothM D B d := by
  have key : ∀ v, (∃ z ∈ points dWin, z ∉ A.trace ∧ layerMean dWin A z = v) → ∃ z ∈ points D, z ∉ B.trace ∧ layerMean D B z = v := by
    rintro v ⟨z, hz, ht, hv⟩
    have h1 := (mean_local hz ht).and ((show ∀ᶠ w in 𝓝 z, w ∈ points dWin from dWin.isOpen.mem_nhds hz).and
      (show ∀ᶠ w in 𝓝 z, w ∉ A.trace from A.closed.isClosed.isOpen_compl.mem_nhds ht))
    obtain ⟨w, ⟨h2, h3, h4⟩, h5⟩ : ∃ w, (layerMean dWin A w = layerMean dWin A z ∧ w ∈ dWin ∧ w ∉ A.trace) ∧ x.embed w ≠ pole := by
      by_contra hn
      push Not at hn
      have h6 : {w | layerMean dWin A w = layerMean dWin A z ∧ w ∈ dWin ∧ w ∉ A.trace} ∈ 𝓝 z := h1
      have h7 : z ∈ x.embed ⁻¹' {pole} := hn z ⟨rfl, hz, ht⟩
      obtain ⟨w, hw, hne⟩ : ∃ w ∈ {w | layerMean dWin A w = layerMean dWin A z ∧ w ∈ dWin ∧ w ∉ A.trace}, w ≠ z := by
        have := (infinite_of_mem_nhds z h6).nontrivial
        exact this.exists_ne z
      have hcl : ∀ {u : ℂ}, u ∈ points dWin → u ∈ closure IGBlueprint.D := fun {u} hu => by rw [P212.pD] at hu; exact subset_closure hu
      exact hne (h.2 (hcl hw.2.1) (hcl hz) ((hn w hw).trans h7.symm))
    have h6 : w ∈ points (offPole x) := mem_offPole.2 ⟨by have : w ∈ points dWin := h3; rwa [P212.pD] at this, h5⟩
    exact ⟨_, (P231.coord_into h).maps h6, fun h0 => h4 ((hf w h6).1.2 h0), by rw [← (hf w h6).2, h2, hv]⟩
  exact ⟨key _ hA.1, key _ hA.2⟩

end CriticalFK.P1864
