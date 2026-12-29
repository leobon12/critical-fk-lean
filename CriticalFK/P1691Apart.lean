import CriticalFK.P1227
import CriticalFK.P1231Tools
import CriticalFK.P1231Joint
import CriticalFK.P1226
import CriticalFK.P1311Ray
import CriticalFK.P1456Mass
import CriticalFK.P651
import CriticalFK.P662

/-! P1691: different nodes of a fan have different sizes, and so have the nodes of two independent fans. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1691
open S48 S07 P660 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

def hop (v : CornerPath) (i : ℕ) : ℝ := jumpSize v (P908.rankM v i)

theorem hop_measurable (i : ℕ) : Measurable fun v => hop v i := by
  have h1 : Measurable fun q : ℕ × CornerPath => jumpSize q.2 q.1 := measurable_from_prod_countable_right fun n => P156.measurable_jumpSize n
  exact h1.comp ((P908.measurable_rankM i).prodMk measurable_id)

/-- Size of the node a, from the nodes. -/
def walk (T : TreeSpace Ω) : (List ℕ → Ω) → List ℕ → ℝ
  | _, [] => 1
  | N, i :: a => hop (T.path (N [])) i * walk T (fun c => N (i :: c)) a

theorem walk_measurable (hT : IsDiskTree T) : ∀ a, Measurable fun N : List ℕ → Ω => walk T N a
  | [] => measurable_const
  | i :: a => ((hop_measurable i).comp (hT.2.2.1.comp (measurable_pi_apply _))).mul
      ((walk_measurable hT a).comp (Measurable.of_eval fun _ => measurable_pi_apply _))

theorem walk_eq {Φ : FanSpace T Z} {z : Z} (h : ∀ a, Φ.path z a ∈ RankSet) : ∀ a b, Φ.sizeFrom z b a = walk T (fun c => Φ.node z (b ++ c)) a
  | [], _ => rfl
  | i :: a, b => by
    unfold walk FanSpace.sizeFrom
    rw [walk_eq h a (b ++ [i])]
    simp only [List.append_nil, List.append_assoc, List.singleton_append]
    rw [P908.bySize_eq (h b)]; rfl

theorem size_walk {Φ : FanSpace T Z} {z : Z} (h : ∀ a, Φ.path z a ∈ RankSet) (a : List ℕ) : Φ.size z a = walk T (Φ.node z) a := walk_eq h a []

theorem hop_pos {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ i, 0 < hop (Φ.path z []) i := by
  filter_upwards [fan_good h, P910.ranks_ae h] with z h1 h2 i
  unfold hop
  rw [← P908.bySize_eq (h2 [])]
  exact jump_pos ((h1 []).2.2 i)

/-- The size of a node below the root avoids each number. -/
theorem walk_avoids {Φ : FanSpace T Z} (h : IsFan Φ) {a : List ℕ} (ha : a ≠ []) (c : ℝ) : ∀ᵐ z ∂Φ.law, walk T (Φ.node z) a ≠ c := by
  obtain ⟨a, i, rfl⟩ := (List.eq_nil_or_concat a).resolve_left ha
  rcases le_or_gt c 0 with hc | hc
  · filter_upwards [fan_good h, P910.ranks_ae h] with z h1 h2
    rw [← size_walk h2]
    exact (hc.trans_lt (P910.size_pos h1 _ _)).ne'
  · filter_upwards [P910.ranks_ae h, P1311.size_avoids h hc] with z h2 h3
    rw [← size_walk h2]
    have e : Φ.size z (a ++ [i]) = _ := P1456.size_snoc Φ z i a []
    simp only [List.nil_append] at e
    rw [List.concat_eq_append, e]
    exact h3 _ _

/-- Two independent variables, one of which avoids each number. -/
theorem pair_avoids {N ι : Type} [MeasurableSpace N] {ν : Measure N} [IsProbabilityMeasure ν] {ρ : Measure (ι → N)}
    (hρ : iIndepFun (fun i (x : ι → N) => x i) ρ) (he : ∀ i, ρ.map (fun x => x i) = ν) {i i' : ι} (hi : i ≠ i') {f g : N → ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ c, ∀ᵐ y ∂ν, f y ≠ c) : ∀ᵐ x ∂ρ, f (x i) ≠ g (x i') := by
  have := hρ.isProbabilityMeasure
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i').aemeasurable (measurable_pi_apply i).aemeasurable).1 (hρ.indepFun hi.symm)
  rw [he, he] at h1
  have mS : MeasurableSet {q : N × N | f q.2 ≠ g q.1} := (measurableSet_eq_fun (hf.comp measurable_snd) (hg.comp measurable_fst)).compl
  have h2 : ∀ᵐ q ∂ν.prod ν, f q.2 ≠ g q.1 := by
    rw [Measure.ae_prod_iff_ae_ae mS]
    exact .of_forall fun y => h (g y)
  rw [← h1] at h2
  exact ae_of_ae_map ((measurable_pi_apply i').prodMk (measurable_pi_apply i)).aemeasurable h2

theorem masterFan : MasterFan := P1226.Gap1_of P651.RootsFree_of P662.FanJumpSizes_of

section branch
variable [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z}

/-- A property of root path and children which holds for independent fans holds for the fan. -/
theorem branch_ae (h : IsFan Φ) {S : Set (CornerPath × (ℕ → List ℕ → Ω))} (mS : MeasurableSet S)
    (hS : ∀ (N : Type) [MeasurableSpace N] [StandardBorelSpace N] (ν : Measure N) [IsProbabilityMeasure ν] (Ψ : ℕ → FanSpace T N), (∀ i, IsFan (Ψ i) ∧ (Ψ i).law = ν) →
      ∀ v : CornerPath, (∀ i, 0 < hop v i) → ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν), (v, fun i => (Ψ i).node (x i)) ∈ S) :
    ∀ᵐ z ∂Φ.law, (Φ.path z [], fun i b => Φ.node z (i :: b)) ∈ S := by
  obtain ⟨M, hM⟩ := masterFan Ω T h.1 h.2.1
  have := hM.1
  have := h.2.2.2.1
  obtain ⟨hr, hv, Q, hQ, q1, q2, q3⟩ := P1227.LimitBranch_of Ω Z T Φ h M hM
  let φ : LimitRich × (ℕ → (List ℕ → Ω) × P909.Marks) → CornerPath × (ℕ → List ℕ → Ω) := fun p => (p.1.1, fun i => (p.2 i).1)
  have mφ : Measurable φ := measurable_fst.fst.prodMk (Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
  have hK := P1231.measurable_readKids hM Φ.start
  have mG : MeasurableSet {p : LimitRich | (∀ i, Valid (kidStart Φ.start p.1 i)) ∧ ∀ i, 0 < hop p.1 i} := by
    have m1 : MeasurableSet {p : LimitRich | ∀ i, Valid (kidStart Φ.start p.1 i)} := by
      simp only [ofPred_forall]
      exact .iInter fun i => ((P1227.measurable_kidStart Φ.start i).comp measurable_fst) P1227.measurableSet_valid
    have m2 : MeasurableSet {p : LimitRich | ∀ i, 0 < hop p.1 i} := by
      simp only [ofPred_forall]
      exact .iInter fun i => measurableSet_lt measurable_const ((hop_measurable i).comp measurable_fst)
    exact m1.inter m2
  have g1 : ∀ᵐ p ∂Φ.law.map (limitRich Φ), (∀ i, Valid (kidStart Φ.start p.1 i)) ∧ ∀ i, 0 < hop p.1 i :=
    (ae_map_iff hr mG).2 (hv.and (hop_pos h))
  have : IsProbabilityMeasure (Φ.law.map (limitRich Φ)) := (Measure.isProbabilityMeasure_map_iff hr).2 inferInstance
  have g2 : ∀ᵐ p ∂(Φ.law.map (limitRich Φ)).prod (Measure.infinitePi fun _ : ℕ => M.law), φ (readKids M Φ.start p) ∈ S := by
    have mP : MeasurableSet {p | φ (readKids M Φ.start p) ∈ S} := (mφ.comp hK) mS
    rw [Measure.ae_prod_iff_ae_ae mP]
    filter_upwards [g1] with p ⟨p1, p2⟩
    exact hS M.N M.law (fun i => M.fan (kidStart Φ.start p.1 i)) (fun i => ⟨hM.2.2.2.1 _ (p1 i), rfl⟩) p.1 p2
  have g3 := (ae_map_iff hK.aemeasurable (mφ mS)).2 g2
  rw [← q2] at g3
  have hr' := hr
  rw [← q1] at hr'
  have g4 := ae_of_ae_map ((hr'.comp_measurable measurable_fst).prodMk measurable_snd.aemeasurable) g3
  have g5 : ∀ᵐ q ∂Q, (Φ.path q.1 [], fun i b => Φ.node q.1 (i :: b)) ∈ S := by
    filter_upwards [g4, q3] with q h1 h2
    have e : (fun i b => Φ.node q.1 (i :: b)) = fun i => (q.2 i).1 := by
      funext i b; exact (h2 i).1 b
    rw [e]; exact h1
  have mp : Measurable fun z => (Φ.path z [], fun i b => Φ.node z (i :: b)) :=
    (h.1.2.2.1.comp (h.2.2.2.2.1 _)).prodMk (Measurable.of_eval fun i => Measurable.of_eval fun b => h.2.2.2.2.1 _)
  rw [← q1]
  exact (ae_map_iff measurable_fst.aemeasurable (mp mS)).2 g5

end branch

/-- **Different nodes have different sizes.** -/
theorem walk_apart [StandardBorelSpace Ω] : ∀ (a b : List ℕ), a ≠ b → ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (Φ : FanSpace T Z), IsFan Φ →
    ∀ᵐ z ∂Φ.law, walk T (Φ.node z) a ≠ walk T (Φ.node z) b
  | [], [], h => absurd rfl h
  | [], i :: b, _ => fun Z _ _ Φ hΦ => (walk_avoids hΦ (by simp) 1).mono fun z h => h.symm
  | i :: a, [], _ => fun Z _ _ Φ hΦ => walk_avoids hΦ (by simp) 1
  | i :: a, k :: b, hab => by
    intro Z _ _ Φ hΦ
    have hT := hΦ.1
    by_cases h0 : i ≠ k ∧ a = [] ∧ b = []
    · obtain ⟨h1, rfl, rfl⟩ := h0
      filter_upwards [fan_good hΦ, P910.ranks_ae hΦ] with z g1 g2
      simp only [walk, mul_one]
      change jumpSize (Φ.path z []) (P908.rankM (Φ.path z []) i) ≠ jumpSize (Φ.path z []) (P908.rankM (Φ.path z []) k)
      rw [← P908.bySize_eq (g2 []), ← P908.bySize_eq (g2 [])]
      obtain ⟨b1, b2, -⟩ := P910.bySize_spec (g1 []).1.2.2.1.1.2.1 (g2 [])
      exact fun he => h1 (b1 ((g2 []).1 _ _ (b2 i) (b2 k) he))
    let S : Set (CornerPath × (ℕ → List ℕ → Ω)) := {q | hop q.1 i * walk T (q.2 i) a ≠ hop q.1 k * walk T (q.2 k) b}
    have mw : ∀ i a, Measurable fun q : CornerPath × (ℕ → List ℕ → Ω) => hop q.1 i * walk T (q.2 i) a := fun i a =>
      ((hop_measurable i).comp measurable_fst).mul ((walk_measurable hT a).comp ((measurable_pi_apply i).comp measurable_snd))
    refine branch_ae hΦ (S := S) (measurableSet_eq_fun (mw i a) (mw k b)).compl fun N _ _ ν _ Ψ hΨ v hv => ?_
    have hind : iIndepFun (fun i (x : ℕ → N) => x i) (Measure.infinitePi fun _ : ℕ => ν) := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    have hev : ∀ i, (Measure.infinitePi fun _ : ℕ => ν).map (fun x => x i) = ν := fun i => Measure.infinitePi_map_eval _ i
    have mN : ∀ i a, Measurable fun y => hop v i * walk T ((Ψ i).node y) a := fun i a =>
      measurable_const.mul ((walk_measurable hT a).comp (Measurable.of_eval fun c => (hΨ i).1.2.2.2.2.1 c))
    have av : ∀ i {a}, a ≠ [] → ∀ c, ∀ᵐ y ∂ν, hop v i * walk T ((Ψ i).node y) a ≠ c := fun i a ha c => by
      have := walk_avoids (hΨ i).1 ha (c / hop v i)
      rw [(hΨ i).2] at this
      filter_upwards [this] with y hy he
      exact hy ((eq_div_iff (hv i).ne').2 ((mul_comm _ _).trans he))
    by_cases hik : i = k
    · subst hik
      have h2 := walk_apart a b (fun e => hab (by rw [e])) N (Ψ i) (hΨ i).1
      rw [(hΨ i).2, ← hev i] at h2
      filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h2] with x hx he
      exact hx (mul_left_cancel₀ (hv i).ne' he)
    · rcases not_and_or.1 (not_and.1 h0 hik) with h1 | h1
      · exact pair_avoids hind hev hik (mN i a) (mN k b) (av i h1)
      · exact (pair_avoids hind hev (Ne.symm hik) (mN k b) (mN i a) (av k h1)).mono fun x hx => hx.symm

/-- **Nodes of two independent fans have different sizes**, except for the roots. -/
theorem walk_cross {Φ : FanSpace T Z} (h : IsFan Φ) (a b : List ℕ) (hab : ¬ (a = [] ∧ b = [])) :
    ∀ᵐ q ∂Measure.pi (fun _ : Bool => Φ.law), walk T (Φ.node (q false)) a ≠ walk T (Φ.node (q true)) b := by
  have hp := h.2.2.2.1
  have hind : iIndepFun (fun i (x : Bool → Z) => x i) (Measure.pi fun _ : Bool => Φ.law) := iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hev : ∀ i, (Measure.pi fun _ : Bool => Φ.law).map (fun x => x i) = Φ.law := fun i => (measurePreserving_eval (μ := fun _ : Bool => Φ.law) i).map_eq
  have mN : ∀ a, Measurable fun y => walk T (Φ.node y) a := fun a => (walk_measurable h.1 a).comp (Measurable.of_eval fun c => h.2.2.2.2.1 c)
  rcases not_and_or.1 hab with h1 | h1
  · exact pair_avoids hind hev (by simp) (mN a) (mN b) (walk_avoids h h1)
  · exact (pair_avoids hind hev (by simp) (mN b) (mN a) (walk_avoids h h1)).mono fun x hx => hx.symm

end CriticalFK.P1691
