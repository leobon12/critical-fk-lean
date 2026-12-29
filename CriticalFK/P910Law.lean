import CriticalFK.P910Data
import CriticalFK.P912Rim
import CriticalFK.P651Limit
import CriticalFK.P660Law

/-! P910: the disk at every node of the limit fan has exactly the law `unitLaw`: it stays independent of the rim and of all numbers. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-! One step of the tree, given the target. -/

def aim (T : TreeSpace Ω) (ω : Ω) : ℝ := sidePath (T.path ω) .left 0
abbrev unitTime : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

theorem aim_measurable (hT : IsDiskTree T) : Measurable (aim T) := (P142.measurable_side .left 0).comp hT.2.2.1

theorem unit_prob (hT : IsDiskTree T) : IsProbabilityMeasure unitLaw := by
  have := hT.1
  rw [← hT.2.2.2.2.2.1]
  exact (Measure.isProbabilityMeasure_map_iff hT.2.1.aemeasurable).2 hT.1

theorem path_shift (hT : IsDiskTree T) (n : ℕ) {E : Set CornerPath} {F : Set LoopDisk} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    T.law (T.path ⁻¹' E ∩ (fun ω => T.disk (T.shift n ω)) ⁻¹' F) = T.law (T.path ⁻¹' E) * unitLaw F := by
  have := hT.1
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have hS : MeasurableSet {s : ℕ → Ω | T.disk (s n) ∈ F} := (hT.2.1.comp (measurable_pi_apply n)) hF
  have key (E' : Set CornerPath) (hE' : MeasurableSet E') :
      T.law (T.path ⁻¹' E' ∩ (fun ω => T.disk (T.shift n ω)) ⁻¹' F) =
        T.law (T.path ⁻¹' E') * Measure.infinitePi (fun _ : ℕ => T.law) {s : ℕ → Ω | T.disk (s n) ∈ F} := by
    have h := congrArg (fun μ => μ (E' ×ˢ {s : ℕ → Ω | T.disk (s n) ∈ F})) hT.2.2.2.2.2.2.1
    beta_reduce at h
    rw [Measure.map_apply hm (hE'.prod hS), Measure.prod_prod] at h
    rw [(P488.path_law hT).measure_preimage hE'.nullMeasurableSet, ← h]
    rfl
  have h1 := key univ .univ
  rw [preimage_univ, univ_inter, measure_univ, one_mul] at h1
  rw [key E hE, ← h1, ← hT.2.2.2.2.2.1, Measure.map_apply hT.2.1 hF]
  congr 1
  conv_rhs => rw [← shift_law hT n]
  rw [Measure.map_apply (hT.2.2.2.1 n) (hT.2.1 hF)]
  rfl

/-- The redraw averaged over the disk. -/
def avg (κ : Kernel (LoopDisk × ℝ) Ω) (B : Set Ω) (t : ℝ) : ℝ≥0∞ := ∫⁻ y, κ (y, t) B ∂unitLaw

variable {κ : Kernel (LoopDisk × ℝ) Ω}

theorem avg_measurable (hT : IsDiskTree T) {B : Set Ω} (hB : MeasurableSet B) : Measurable (avg κ B) := by
  have := unit_prob hT
  exact (κ.measurable_coe hB).lintegral_prod_left'

theorem avg_int (hT : IsDiskTree T) (hF : TargetFree T) (hκ : IsRedraw T κ) {B : Set Ω} {C : Set ℝ} (hB : MeasurableSet B)
    (hC : MeasurableSet C) : ∫⁻ t in C, avg κ B t ∂unitTime = T.law (aim T ⁻¹' C ∩ B) := by
  have := unit_prob hT
  have := hT.1
  have := hκ.1
  have h1 := congrArg (fun μ => μ (((univ : Set LoopDisk) ×ˢ C) ×ˢ B)) hκ.2
  beta_reduce at h1
  rw [Measure.map_apply ((P660.measurable_ask hT).prodMk (measurable_id' : Measurable fun ω : Ω => ω)) ((MeasurableSet.univ.prod hC).prod hB),
    Measure.compProd_apply_prod (MeasurableSet.univ.prod hC) hB, hF, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm' _ (κ.measurable_coe hB)] at h1
  have e : aim T ⁻¹' C ∩ B = (fun ω => (ask T ω, ω)) ⁻¹' ((univ ×ˢ C) ×ˢ B) := by
    ext ω; simp [aim, ask]
  rw [e]
  exact h1.symm

/-- Given the target, the pieces are still independent of the path. -/
theorem avg_split (hT : IsDiskTree T) (hF : TargetFree T) (hκ : IsRedraw T κ) (n : ℕ) {E : Set CornerPath} {F : Set LoopDisk}
    (hE : MeasurableSet E) (hF' : MeasurableSet F) :
    ∀ᵐ t ∂unitTime, avg κ (T.path ⁻¹' E ∩ (fun ω => T.disk (T.shift n ω)) ⁻¹' F) t = avg κ (T.path ⁻¹' E) t * unitLaw F := by
  have h1 : MeasurableSet (T.path ⁻¹' E) := hT.2.2.1 hE
  have h2 : MeasurableSet ((fun ω => T.disk (T.shift n ω)) ⁻¹' F) := (hT.2.1.comp (hT.2.2.2.1 n)) hF'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (avg_measurable hT (h1.inter h2))
    ((avg_measurable hT h1).mul_const _) fun C hC _ => ?_
  rw [lintegral_mul_const _ (avg_measurable hT h1), avg_int hT hF hκ (h1.inter h2) hC, avg_int hT hF hκ h1 hC]
  have h3 : MeasurableSet ({v : CornerPath | sidePath v .left 0 ∈ C} ∩ E) := ((P142.measurable_side .left 0) hC).inter hE
  have h4 := path_shift hT n h3 hF'
  have e : T.path ⁻¹' ({v : CornerPath | sidePath v .left 0 ∈ C} ∩ E) = aim T ⁻¹' C ∩ T.path ⁻¹' E := rfl
  rw [e, inter_assoc] at h4
  exact h4

/-! The rim as a function of the past; the target as a function of rim and numbers. -/

abbrev Below (Ω : Type) (d : ℕ) := ({a : List ℕ // a.length < d} → Ω) × LoopDisk × P660.Marks

def below (Φ : FanSpace T Z) (d : ℕ) (z : Z) : Below Ω d := (fun a => Φ.node z a.1, T.disk (Φ.node z []), Φ.marks z)

theorem below_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (d : ℕ) : Measurable (below Φ d) :=
  (Measurable.of_eval fun a : {a : List ℕ // a.length < d} => h.2.2.2.2.1 a.1).prodMk ((h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1)

theorem childM_measurable (b : List ℕ) (i : ℕ) :
    Measurable fun q : P912.Coord × CornerPath => P912.childM b (P912.rankM q.2 i) q.1 q.2 :=
  P912.measurable_varying (f := fun (q : P912.Coord × CornerPath) n => P912.childM b n q.1 q.2)
    (P912.measurable_childM _) ((P912.measurable_rankM i).comp measurable_snd)

theorem rim_below {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : ∃ f : Below Ω a.length → P912.Coord, Measurable f ∧
    ∀ᵐ z ∂Φ.law, P912.toCoord (Φ.rim z a) = f (below Φ a.length z) := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨fun _ => P912.toCoord (startRim Φ.start), measurable_const, Eventually.of_forall fun z => rfl⟩
  | append_singleton a i ih =>
    obtain ⟨f, hf, he⟩ := ih
    have hl : (a ++ [i]).length = a.length + 1 := by simp
    rw [hl]
    let r : Below Ω (a.length + 1) → Below Ω a.length := fun p => (fun b => p.1 ⟨b.1, b.2.trans (Nat.lt_succ_self _)⟩, p.2)
    have hr : Measurable r := (Measurable.of_eval fun b : {b : List ℕ // b.length < a.length} =>
        (measurable_pi_apply (⟨b.1, b.2.trans (Nat.lt_succ_self _)⟩ : {b : List ℕ // b.length < a.length + 1})).comp measurable_fst).prodMk measurable_snd
    let v : Below Ω (a.length + 1) → CornerPath := fun p => T.path (p.1 ⟨a, Nat.lt_succ_self _⟩)
    have hv : Measurable v := h.1.2.2.1.comp ((measurable_pi_apply _).comp measurable_fst)
    refine ⟨fun p => P912.childM (a ++ [i]) (P912.rankM (v p) i) (f (r p)) (v p), ?_, ?_⟩
    · exact (childM_measurable (a ++ [i]) i).comp ((hf.comp hr).prodMk hv)
    · filter_upwards [he, P912.paths_ae h] with z h1 h2
      rw [P660.rim_snoc, P912.child_eq (h2 a).1 (h2 a).2, h1]
      rfl

abbrev State := P912.Coord × P660.Marks

theorem entry_measurable (n : ℕ) : Measurable fun h : State => h.2 h.1.1 n :=
  P912.measurable_varying (f := fun (h : State) b => h.2 b n)
    (fun b => (measurable_pi_apply n).comp ((measurable_pi_apply b).comp measurable_snd)) measurable_fst.fst

/-- An entry is eligible, or none is. -/
def Hit (h : State) (n : ℕ) : Prop := h.2 h.1.1 (n + 1) ∈ Ioo h.1.2.1 h.1.2.2.1 ∨ ¬ ∃ m, h.2 h.1.1 (m + 1) ∈ Ioo h.1.2.1 h.1.2.2.1

theorem hit_exists (h : State) : ∃ n, Hit h n := by
  by_cases e : ∃ m, h.2 h.1.1 (m + 1) ∈ Ioo h.1.2.1 h.1.2.2.1
  · exact e.imp fun n hn => Or.inl hn
  · exact ⟨0, Or.inr e⟩

def firstM (h : State) : ℕ := Nat.find (hit_exists h)

theorem firstM_measurable : Measurable firstM := by
  have hs (n : ℕ) : MeasurableSet {h : State | h.2 h.1.1 (n + 1) ∈ Ioo h.1.2.1 h.1.2.2.1} :=
    (measurableSet_lt measurable_fst.snd.fst (entry_measurable (n + 1))).inter
      (measurableSet_lt (entry_measurable (n + 1)) measurable_fst.snd.snd.fst)
  refine measurable_find hit_exists fun n => (hs n).union ?_
  have e : {h : State | ¬ ∃ m, h.2 h.1.1 (m + 1) ∈ Ioo h.1.2.1 h.1.2.2.1} =
      (⋃ m, {h : State | h.2 h.1.1 (m + 1) ∈ Ioo h.1.2.1 h.1.2.2.1})ᶜ := by ext h; simp
  have h1 := (MeasurableSet.iUnion hs).compl
  rw [← e] at h1
  exact h1

def aimM (h : State) : ℝ := (h.2 h.1.1 (firstM h + 1) - h.1.2.2.2.1) * h.1.2.2.2.2

theorem aimM_measurable : Measurable aimM := by
  have h : Measurable fun h : State => h.2 h.1.1 (firstM h + 1) :=
    P912.measurable_varying (f := fun (h : State) n => h.2 h.1.1 (n + 1)) (fun n => entry_measurable (n + 1)) firstM_measurable
  exact (h.sub measurable_fst.snd.snd.snd.fst).mul measurable_fst.snd.snd.snd.snd

theorem own_eq {R : Rim} {m : P660.Marks} {u : ℝ} (h : R.First (fun j => m R.birth (j + 1)) u) :
    R.own u = aimM (P912.toCoord R, m) := by
  obtain ⟨j, hj, hu, hl⟩ := h
  have hu' : m R.birth (j + 1) ∈ Ioo R.lo R.hi := by rw [show m R.birth (j + 1) = u from hj]; exact hu
  have hm : firstM (P912.toCoord R, m) = j := by
    refine le_antisymm (Nat.find_min' _ (Or.inl hu')) (not_lt.1 fun h => ?_)
    rcases Nat.find_spec (hit_exists (P912.toCoord R, m)) with h1 | h1
    · exact hl _ h h1
    · exact h1 ⟨j, hu'⟩
  unfold aimM
  rw [hm]
  change (u - R.origin) * R.rate = (m R.birth (j + 1) - R.origin) * R.rate
  rw [show m R.birth (j + 1) = u from hj]

/-- Rim and numbers at an address. -/
def st (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : State := (P912.toCoord (Φ.rim z a), Φ.marks z)

theorem st_aemeasurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : AEMeasurable (st Φ a) Φ.law :=
  (P912.rim_aemeasurable h a).prodMk h.2.2.2.2.2.1.aemeasurable

theorem aim_ae {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : ∀ᵐ z ∂Φ.law, aim T (Φ.node z a) = aimM (st Φ a z) := by
  filter_upwards [h.2.2.2.2.2.2.2.2.1] with z hz
  obtain ⟨u, h1, h2⟩ := hz a
  exact h2.trans (own_eq h1)

/-- What holds for almost every time holds at the target of every node. -/
theorem aimed {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) {P : ℝ → Prop} (hP : ∀ᵐ t ∂unitTime, P t) :
    ∀ᵐ q ∂Φ.law.map (st Φ a), P (aimM q) := by
  have hT := h.1
  have := unit_prob hT
  have h1 : T.law.map (aim T) = unitTime := by
    have : aim T = Prod.snd ∘ ask T := rfl
    rw [this, ← Measure.map_map measurable_snd (P660.measurable_ask hT), h.2.1, Measure.map_snd_prod, measure_univ, one_smul]
  have h2 : (Φ.law.map (st Φ a)).map aimM ≪ unitTime := by
    rw [← h1, AEMeasurable.map_map_of_aemeasurable aimM_measurable.aemeasurable (st_aemeasurable h a)]
    have e : aimM ∘ st Φ a =ᵐ[Φ.law] aim T ∘ fun z => Φ.node z a := by
      filter_upwards [aim_ae h a] with z hz using hz.symm
    rw [Measure.map_congr e, ← Measure.map_map (aim_measurable hT) (h.2.2.2.2.1 a)]
    exact (P660.node_law h a).map (aim_measurable hT)
  exact ae_of_ae_map aimM_measurable.aemeasurable (h2.ae_le hP)

end CriticalFK.P910
