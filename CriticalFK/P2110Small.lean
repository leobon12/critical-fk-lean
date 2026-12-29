import CriticalFK.P2110Fall
import CriticalFK.P2110Names
import CriticalFK.P1996Plan
import CriticalFK.P1587Outside

/-! P2110, part 3: **a selector with a cutoff ≤ 0 designates nothing of positive size.** Jumps of both signs lie densely at time 0, so for every rank the selected step comes before every fixed time σ > 0. The disk of the step lies in the window
from 0 to σ, and these windows shrink to a point. So the limit of the disks has at most one point. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open S08 I01 P1153 P1374
open P594 (perimOf)
open P2036 (nd)
open P1587 (rawCore)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- `P1587.core_fill` at one good sample. -/
theorem core_near (S : P1860.Fit x ω) (a : S12.Address) {z : ST1.Sphere} (hz : z ∈ rawCore (surfaceInput x ω) a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε := by
  obtain ⟨A,hA⟩ := S.mesh (ε/4) (by positivity)
  have hfin : {e : S12.Address | P598.below' a e ∈ A}.Finite := (A.finite_toSet).preimage (P1587.below_injective a).injOn
  obtain ⟨n,hn⟩ := (hfin.image (Encodable.encode (α := S12.Address))).bddAbove
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (n+1)) (ε/4) (by positivity)
  obtain ⟨e,⟨he,hs⟩,hwe⟩ := mem_iUnion₂.1 hw
  rw [P1587.placed_closure] at hwe
  obtain ⟨y,hy,hwy⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
  have hnA : P598.below' a e ∉ A := fun h => by
    have := hn (mem_image_of_mem _ (show e ∈ {e : S12.Address | P598.below' a e ∈ A} from h))
    omega
  have hsmall := hA (P598.below' a e) ⟨hnA,_,(P2066.facts_of S).tree.node _⟩
  filter_upwards [S.cells (P598.below' a e) (ε/4) (by positivity), S.sam.fine.full (P598.below' a e)] with j hj1 hj2
  obtain ⟨d,hd,-⟩ := hj2
  obtain ⟨q,hq⟩ := P1374.cell_nonempty d.disk
  have hq' : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j (P598.below' a e) := by
    unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hq
  obtain ⟨u,hu,hqu⟩ := hj1 _ hq'
  refine ⟨_,P1587.cell_below _ _ _ _ _ hq',?_⟩
  have h1 := hsmall y hy u hu
  calc dist z _ ≤ dist z w + dist w y + dist y u + dist u _ := by
        have := dist_triangle4 z w y u
        have := dist_triangle z u (x.primary.placement ω j q)
        linarith
    _ < ε := by rw [dist_comm u]; linarith

/-- The step of every birth. -/
theorem born_step (S : P1860.Fit x ω) {b : S12.Address} {n l τ} (h : P598.BornAt (surfaceInput x ω) b n l τ) : ∃ I, At x.primary ω b (nd (surfaceInput x ω) b) I τ ∧
    ∀ᶠ j in atTop, ∃ e, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧ finitePrimaryCell x.primary ω j (P598.kid b n) = x.primary.placement ω j '' e.child.cell := by
  have F := P2066.facts_of S
  have hv := F.tree.node b
  have H := S.sam.fine
  obtain ⟨g1,g2⟩ := F.jump_of h
  obtain ⟨I,σ,h1,h2,h3⟩ := P1483.kid_step H.base H.full hv n
  have h4 := P1848.kid_perim H hv h2 h3
  obtain rfl : τ = σ := F.tree.ties b τ σ g1 (g2.symm.trans h4.symm)
  refine ⟨I,h2,h3.mono fun j ⟨e,c,q1,q2,q3⟩ => ⟨e,q1,?_⟩⟩
  unfold finitePrimaryCell
  rw [P2066.kid_child, q3]
  simp only [P505.detachedCaller_disk]

/-- **Windows at time 0 are small.** -/
theorem window_small (S : P1860.Fit x ω) (b : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∃ σ : ℝ≥0, 0 < σ ∧ ∀ n l τ n' l' τ', P598.BornAt (surfaceInput x ω) b n l τ → τ < σ →
    P598.BornAt (surfaceInput x ω) b n' l' τ' → τ' < σ → ∀ z ∈ rawCore (surfaceInput x ω) (P598.kid b n), ∀ z' ∈ rawCore (surfaceInput x ω) (P598.kid b n'), dist z z' ≤ ε := by
  have H := S.sam.fine
  have hb := H.base
  have hv := (P2066.facts_of S).tree.node b
  have hT := P1153.T_atTop hb.scale
  obtain ⟨δ,hδ,h⟩ := run_small hb hv H.sweep hε 0
  refine ⟨(δ/2).toNNReal,Real.toNNReal_pos.2 (half_pos hδ),fun n l τ n' l' τ' h1 h2 h3 h4 z hz z' hz' => ?_⟩
  set σ := (δ/2).toNNReal
  have hσ : (σ : ℝ) = δ/2 := Real.coe_toNNReal _ (half_pos hδ).le
  have hs := h σ (by simp only [NNReal.coe_zero, sub_zero, hσ, abs_of_pos (half_pos hδ)]; linarith) atTop id (fun _ => 0) (fun j => ⌊T x.primary j * σ⌋₊) (fun _ => 0) tendsto_id
    (by simp) ((tendsto_nat_floor_mul_div_atTop (R := ℝ) σ.2).comp hT |>.congr fun j => by simp [mul_comm]) (fun h0 => absurd (G_zero _) h0) (.of_forall fun N h0 => absurd (G_zero _) h0)
  have hk : Tendsto (fun j => (⌊T x.primary j * σ⌋₊ : ℝ) / T x.primary j) atTop (𝓝 (σ:ℝ)) := (tendsto_nat_floor_mul_div_atTop (R := ℝ) σ.2).comp hT |>.congr fun j => by simp [mul_comm]
  have near : ∀ {n l τ}, P598.BornAt (surfaceInput x ω) b n l τ → τ < σ → ∀ᶠ j in atTop, finitePrimaryCell x.primary ω j (P598.kid b n) ⊆
      x.primary.placement ω j '' exploredCell (x.primary.finite j ω) b (min 0 ⌊T x.primary j * σ⌋₊) (max 0 ⌊T x.primary j * σ⌋₊ + 1) := fun {n l τ} h1 h2 => by
    obtain ⟨I,q1,q2⟩ := born_step S h1
    filter_upwards [q2,lt_ev hb tendsto_id (at_tendsto hb hv q1) hk (by exact_mod_cast h2)] with j ⟨e,r1,r2⟩ r3
    rw [r2]
    exact image_mono fun p hp => ⟨I j,e,by simp,by have := le_max_right 0 ⌊T x.primary j * σ⌋₊; omega,r1,.inl hp⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨j,q1,q2,q3,⟨w,w1,w2⟩,⟨w',w3,w4⟩⟩ := (hs.and ((near h1 h2).and ((near h3 h4).and ((core_near S _ hz (half_pos hη)).and (core_near S _ hz' (half_pos hη)))))).exists
  have := q1 w (q2 w1) w' (q3 w3)
  have := dist_triangle4 z w w' z'
  rw [dist_comm w' z'] at this
  linarith

theorem dist_closure {X : Type*} [PseudoMetricSpace X] {U : Set X} {ε : ℝ} (h : ∀ p ∈ U, ∀ p' ∈ U, dist p p' ≤ ε) {z z' : X} (hz : z ∈ closure U) (hz' : z' ∈ closure U) : dist z z' ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨p,hp,h1⟩ := Metric.mem_closure_iff.1 hz (η/2) (half_pos hη)
  obtain ⟨p',hp',h2⟩ := Metric.mem_closure_iff.1 hz' (η/2) (half_pos hη)
  have := h p hp p' hp'
  have := dist_triangle4 z p p' z'
  rw [dist_comm p' z'] at this
  linarith

/-- Two points which lie in all windows at time 0 are equal. -/
theorem window_point (S : P1860.Fit x ω) (b : S12.Address) {z z' : ST1.Sphere} (h : ∀ σ₀ : ℝ≥0, 0 < σ₀ → ∃ σ ≤ σ₀, z ∈ P1996.span (surfaceInput x ω) b 0 σ ∧ z' ∈ P1996.span (surfaceInput x ω) b 0 σ) : z = z' := by
  set Φ := gaugeMap .marks (surfaceInput x ω).2.1.1.1 with hΦ
  have hd : ∀ ε : ℝ, 0 < ε → dist (Φ.symm z) (Φ.symm z') ≤ ε := fun ε hε => by
    obtain ⟨σ₀,h0,h1⟩ := window_small S b hε
    obtain ⟨σ,h2,h3,h4⟩ := h σ₀ h0
    set U := ⋃ n ∈ {n | ∃ k τ, P598.BornAt (surfaceInput x ω) b n k τ ∧ 0 < τ ∧ τ < σ}, rawCore (surfaceInput x ω) (P598.kid b n) with hU
    have e : P1996.span (surfaceInput x ω) b 0 σ = Φ '' closure U := by
      rw [Φ.image_closure, hU, image_iUnion₂]
      rfl
    have mem : ∀ {z}, z ∈ P1996.span (surfaceInput x ω) b 0 σ → Φ.symm z ∈ closure U := fun {z} hz => by
      rw [e] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      rwa [Φ.symm_apply_apply]
    refine dist_closure ?_ (mem h3) (mem h4)
    intro p hp p' hp'
    obtain ⟨n,⟨l,τ,a1,-,a2⟩,a3⟩ := mem_iUnion₂.1 hp
    obtain ⟨n',⟨l',τ',b1,-,b2⟩,b3⟩ := mem_iUnion₂.1 hp'
    exact h1 n l τ n' l' τ' a1 (a2.trans_le h2) b1 (b2.trans_le h2) p a3 p' b3
  exact Φ.symm.injective (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact hd ε hε))

end CriticalFK.P2110
