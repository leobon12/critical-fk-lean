import CriticalFK.P2030Rel
import CriticalFK.P1995Use
import CriticalFK.P1836Facts
import CriticalFK.P1992

/-! P2030: **the supply of tied links** (`family_from`). The coupling is the one of `P1899.linked_family` (`P1899.Gap1`, `Gap2`: explored inputs which are alike off small balls). `EndsSupply`: then the ends are shared in the sense of
`P1998.MovedEnds`, so the proved comparisons `P1998.Gap5` to `Gap7` give `P1995.RootedLink`. `RingsSupply`: the rings around the first m addresses are the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S15 I01 P701 P557 P598 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P1868 (Full IsTidy)
open K13 (Data IsExploration)
open P1622 (Couples)

/-- `P1899.Forces` for a relation of explored inputs. -/
def ForcesAll (Λ : Measure Full) (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℕ → ℝ) (A : Full → Full → Prop) : Prop :=
  ∃ (B : ℕ → Set Full) (G : Set Full), (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ r ∂Λ, ∀ᶠ n in atTop, r ∈ B n) ∧ (∀ᵐ r ∂Λ, r ∈ G) ∧
    ∀ n, ∀ r ∈ B n, ∀ r' ∈ G, ExploredAlike c i S (ρ n) r r' → A r r'

/-- For small balls: the rings around the first m addresses are the same. -/
def RingsSupply : Prop := ForShellLaws fun _ Λ c i => ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, Off S (ρ n)) → Tendsto ρ atTop (𝓝 0) → ∀ m, ForcesAll Λ c i S ρ fun r r' => SameRings c m r.1.1 r'.1.1

/-- For small balls: the first k callers, and all callers in O or crossing from V out of O, have the same ends. -/
def EndsSupply : Prop := ForShellLaws fun _ Λ c i => ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, Off S (ρ n)) → Tendsto ρ atTop (𝓝 0) →
  ∀ O V : Window, Inside O (disk 4) → Inside V O → ∀ k, ForcesAll Λ c i S ρ fun r r' => P1998.MovedEnds (shellShift c) (size c) V O k r.2 r'.2

/-- **The family of tied links**: `P1899.linked_family` with `TiedLink`, in the setting of `P1899.StandardSlices`. The balls are chosen before m. -/
def TiedFamily : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
      (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x₀ x → SameInput x₀ y →
      (∃ V : P1621.ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) → (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) →
    ∃ (S : Finset ℂ) (ρ : ℝ), Off S ρ ∧ ∃ Δ : ℕ → ℕ → Measure (Full × Full),
      (∀ m n, Couples (K13.jointInput x₀ q) (K13.jointInput x₀ q) (Δ m n) ∧
        ∀ᵐ r ∂Δ m n, TiedLink c i S ρ m r.1.1 r.2.1 ∧ P1868.SliceAlike c i r.1 r.2 ∧ (onRed r.1.1 → onRed r.2.1)) ∧
      ∀ m, K13.jointInput x₀ q ≪ Measure.sum fun n => (Δ m n).map Prod.fst

theorem fields_mono {t : ℝ} {z a : ℂ} {U : Window} {S : Finset ℂ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') {p : Fields × Fields} (H : P1998.MovedFields t z a U S ρ p) : P1998.MovedFields t z a U S ρ' p :=
  ⟨H.1,H.2.imp fun _ h1 => ⟨h1.1,fun W hW => h1.2 W fun s hs => (hW s hs).mono_left (Metric.closedBall_subset_closedBall h)⟩⟩

/-- A positive sequence with limit 0 attains its maximum. -/
theorem exists_max {ρ : ℕ → ℝ} (h : ∀ n, 0 < ρ n) (h0 : Tendsto ρ atTop (𝓝 0)) : ∃ k, ∀ n, ρ n ≤ ρ k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h0.eventually_lt_const (h 0))
  obtain ⟨k,-,hk⟩ := (Finset.range (N + 1)).exists_max_image ρ ⟨0,by simp⟩
  refine ⟨k,fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact hk n (Finset.mem_range.2 hn)
  · exact (hN n (by omega)).le.trans (hk 0 (by simp))

theorem disks (R : ℝ) (R' : ℝ) (h : R < R') : Inside (disk R) (disk R') := by
  have h1 : closure (Metric.ball (10 : ℂ) R) ⊆ Metric.closedBall 10 R := Metric.closure_ball_subset_closedBall
  exact ⟨(isCompact_closedBall (10 : ℂ) R).of_isClosed_subset isClosed_closure h1,h1.trans fun w hw => (Metric.mem_closedBall.1 hw).trans_lt h⟩

theorem inner_disk3 : Inside innerWindow (disk 3) := by
  refine ⟨inner_compact,fun w hw => ?_⟩
  change dist w 10 < 3
  rw [dist_eq_norm]
  linarith [(inner_closure hw).2]

/-- **The supply**, from the finished pieces of P1899 and P1998 and the two new ones. -/
theorem family_from (hi : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) (g1 : CriticalFK.P1899.Gap1) (g2 : CriticalFK.P1899.Gap2) (g3 : CriticalFK.P1899.Gap3)
    (g4 : CriticalFK.P1899.Gap4) (a5 : CriticalFK.P1998.Gap5) (a6 : CriticalFK.P1998.Gap6) (a7 : CriticalFK.P1998.Gap7) (k1 : RingsSupply) (k2 : EndsSupply) : TiedFamily := by
  intro Ω₀ _ x₀ hx q hq ht c i hc hl Ω Ω' _ _ _ _ x y T T' F F' L N bx bY s1 s2 hv hs
  have iq := hq.markov
  have ha : size c ≠ 0 := size_ne c
  obtain ⟨S,ρ,hρ,hρ0,hS,P,hP⟩ := P1627.Gap8_of (shellShift c) (size c) (ratio i) 10 4 ha (by positivity) (disk_off hc)
  obtain ⟨c1,c2⟩ := fieldsLaw_class hC hU hi hB hx
  rw [realLaw_free] at c1 c2
  have off : ∀ n, Off S (ρ n) := fun n => ⟨hρ n,hS n⟩
  choose Γ hΓ using fun n => g1 Ω₀ x₀ hx q hq ht c i hc hl S (ρ n) (off n) (P n) (hP n).1 ((hP n).2.1 ▸ c2) ((hP n).2.1 ▸ c1) ((hP n).2.2.1.trans c2) (hP n).2.2.2
  choose Γ' hΓ' using fun n => g2 Ω₀ x₀ hx q hq ht c i hc hl S (ρ n) (off n) (Γ n) (hΓ n)
  choose B G b1 b2 b3 b4 using fun m => g3 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0 m
  obtain ⟨B',G',b1',b2',b3',b4'⟩ := g4 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0
  choose R H r1 r2 r3 r4 using fun m => k1 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0 m
  choose R' H' r1' r2' r3' r4' using fun k => k2 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0 (disk (7/2)) (disk 3) (disks _ _ (by norm_num)) (disks _ _ (by norm_num)) k
  -- the comparisons of P1998 for x and y
  have ex : K13.IsExploration q (I01.inputLaw x) := by rw [show I01.inputLaw x = I01.inputLaw x₀ from s1]; exact hq
  have ey : K13.IsExploration q (I01.inputLaw y) := by rw [show I01.inputLaw y = I01.inputLaw x₀ from s2]; exact hq
  have jx : K13.jointInput x q = K13.jointInput x₀ q := by unfold K13.jointInput; rw [P1602.sameInput_field hi hx bx.1 s1 .marks (by decide)]
  have jy : K13.jointInput y q = K13.jointInput x₀ q := by unfold K13.jointInput; rw [P1602.sameInput_field hi hx bY.1 s2 .marks (by decide)]
  have ry : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 (ratio i)) :=
    tendsto_const_nhds.congr' (((P1836.scale_atTop bx.1).eventually_gt_atTop 0).mono fun j hj => by dsimp only; rw [hs j]; unfold ratio; field_simp)
  have hr : 0 < ratio i := by positivity
  choose C2 S2 e1 e2 e3 e4 using fun m => a5 m .free .free Ω Ω' x y T T' F F' L N (ratio i) bx bY ⟨q,ex⟩ ⟨q,ey⟩ hv hr ry q q ex ey (shellShift c) (size c) S ha (disk 4) (disk (7/2)) (disk 3) innerWindow
    (disks _ _ (by norm_num)) (disks _ _ (by norm_num)) inner_disk3
  obtain ⟨C3,S3,f1,f2,f3,f4⟩ := P1992.both a6 a7 .free .free Ω Ω' x y T T' F F' L N (ratio i) bx bY ⟨q,ex⟩ ⟨q,ey⟩ hv hr ry q q ex ey (shellShift c) (size c) S ha (disk 4) (disk (7/2)) (disk 3) innerWindow
    (disks _ _ (by norm_num)) (disks _ _ (by norm_num)) inner_disk3
  rw [jx] at f2
  rw [jy] at f3
  replace e2 : ∀ m, ∀ᵐ r ∂K13.jointInput x₀ q, ∃ n, r ∈ C2 m n := fun m => jx ▸ e2 m
  replace e3 : ∀ m, ∀ᵐ r ∂K13.jointInput x₀ q, r ∈ S2 m := fun m => jy ▸ e3 m
  have fin := fun n => (hΓ' n).finite
  obtain ⟨k,hk⟩ := exists_max hρ hρ0
  -- first members: all sets of the pieces at the balls n₁, and the numbers n₂, n₃ of P1998
  let D : ℕ → ℕ → Set Full := fun m p => ((B m p.unpair.1 ∩ B' p.unpair.1) ∩ (R m p.unpair.1 ∩ (R' p.unpair.2.unpair.1 p.unpair.1 ∩ R' p.unpair.2.unpair.2 p.unpair.1))) ∩ (C2 m p.unpair.2.unpair.1 ∩ C3 p.unpair.2.unpair.2)
  have hD : ∀ m p, MeasurableSet (D m p) := fun m p => (((b1 _ _).inter (b1' _)).inter ((r1 _ _).inter ((r1' _ _).inter (r1' _ _)))).inter ((e1 _ _).inter (f1 _))
  have cD : ∀ m, ∀ᵐ r ∂K13.jointInput x₀ q, ∃ p, r ∈ D m p := fun m => by
    filter_upwards [b2 m,b2',r2 m,ae_all_iff.2 r2',e2 m,f2] with r h1 h2 h3 h4 ⟨n2,h5⟩ ⟨n3,h6⟩
    obtain ⟨n,⟨⟨⟨h1,h2⟩,h3⟩,h7⟩,h8⟩ := ((((h1.and h2).and h3).and (h4 n2)).and (h4 n3)).exists
    refine ⟨Nat.pair n (Nat.pair n2 n3),?_⟩
    simp only [D, Nat.unpair_pair]
    exact ⟨⟨⟨h1,h2⟩,h3,h7,h8⟩,h5,h6⟩
  refine ⟨S,ρ k,off k,fun m p => (Γ' p.unpair.1).restrict (Prod.fst ⁻¹' D m p),fun m p => ⟨?_,?_⟩,fun m => ?_⟩
  · exact P1622.Couples.restrict ⟨inferInstance,(hΓ' _).left,(hΓ' _).right⟩ _
  · have snd : ∀ {A : Full → Prop}, (∀ᵐ r ∂K13.jointInput x₀ q, A r) → ∀ᵐ r ∂(Γ' p.unpair.1).restrict (Prod.fst ⁻¹' D m p), A r.2 := fun h =>
      ae_restrict_of_ae (ae_of_ae_map measurable_snd.aemeasurable ((hΓ' _).right.ae_le h))
    filter_upwards [ae_restrict_mem (μ := Γ' p.unpair.1) (measurable_fst (β := Full) (hD m p)),ae_restrict_of_ae (hΓ' _).alike,snd (b3 m),snd b3',snd (r3 m),snd (r3' p.unpair.2.unpair.1),snd (r3' p.unpair.2.unpair.2),
      snd (e3 m),snd f3] with r h1 h2 h3 h4 h5 h6 h6' h7 h8
    obtain ⟨⟨⟨m1,m2⟩,m3,m4,m5⟩,m6,m7⟩ := h1
    have F0 : P1998.MovedFields (ratio i) (shellShift c) (size c) (disk 4) S (ρ p.unpair.1) (fieldsAt r.1,fieldsAt r.2) := P1998.moved_of_ball h2.base.fields
    have R0 := r4 m _ _ m3 _ h5 h2
    have l1 := e4 m _ (hρ _) (hS _) _ _ m6 _ h7 F0 (r4' _ _ _ m4 _ h6 h2)
    have l2 := f4 _ (hρ _) (hS _) _ _ m7 _ h8 F0 (r4' _ _ _ m5 _ h6' h2)
    have h9 := h2.base.fields
    rw [BallChange, ratio_log] at h9
    refine ⟨⟨⟨h9.2 (disk 4) (hS _),h9.1,b4 m _ _ m1 _ h3 h2,b4' _ _ m2 _ h4 h2⟩,⟨⟨fields_mono (hk _) F0,l1,l2.1,l2.2⟩,?_⟩,R0⟩,h2.slices,h2.base.red⟩
    obtain ⟨E,E',V,V',t1,t2,t3,-⟩ := R0
    exact ⟨E,E',t1.shown,t2.shown,t1.nice,t2.nice,t3⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.sum_apply_eq_zero' hA] at h0
    have h1 : ∀ p, ∀ᵐ r ∂K13.jointInput x₀ q, r ∈ D m p → r ∉ A := fun p => by
      have hm : MeasurableSet {r : Full | r ∈ D m p → r ∉ A} := (hD m p).imp hA.compl
      refine (hΓ' p.unpair.1).reach.ae_le ((ae_map_iff measurable_fst.aemeasurable hm).2 ?_)
      have h2 := h0 p
      rw [Measure.map_apply measurable_fst hA] at h2
      exact (ae_restrict_iff' (measurable_fst (hD m p))).1 (measure_eq_zero_iff_ae_notMem.1 h2)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 h1,cD m] with r h2 ⟨p,h3⟩
    exact h2 p h3

end CriticalFK.P2030
#print axioms CriticalFK.P2030.family_from
