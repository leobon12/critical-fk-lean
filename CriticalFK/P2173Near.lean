import CriticalFK.P1629Core
import CriticalFK.P1867One

/-! P2173, part 2: near every point of the limit of a slice there are, at every late size, as many inner slots of the slice as one likes (`slots_near`): short slices are small (`RingMesh`), and the numbers of inner and outer
bases of a slice agree in the unit of the scale (`SliceBalance`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2173
open I01 P965
open P1867 (Seen RingRun panelAt)
open P1481 (FaceLike)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Many inner bases in every slice, up to a small part of the scale. -/
def Rich (p : PrimaryData Ω) (ω : Ω) (R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ a b : ℕ, a ≤ b → b ≤ (R j).outer → (b : ℝ) - a - η * p.scale j ≤ (((R j).interface a b false).length : ℕ)

theorem many (hP : Tendsto p.scale atTop atTop) {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)} (hR : Rich p ω R) {lo hi : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hlo : ∀ᶠ j in atTop, (lo j : ℝ) + w * p.scale j ≤ hi j) (hhi : ∀ᶠ j in atTop, hi j ≤ (R j).outer)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j → Small ε (p.placement ω j '' (R j).slice lo hi)) {u : ST1.Sphere}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ (R j).slice (lo j) (hi j), dist (p.placement ω j y) u < ε) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ j in atTop, ∃ a b, lo j ≤ a ∧ b ≤ hi j ∧ K < ((R j).interface a b false).length ∧ ∀ y ∈ (R j).slice a b, dist (p.placement ω j y) u < ε := by
  obtain ⟨s,hs,h1⟩ := hm (ε / 2) (half_pos hε)
  have ht : 0 < min s w / 4 := by have := lt_min hs hw; positivity
  set t := min s w / 4 with htd
  have t1 : 4 * t ≤ s := by have := min_le_left s w; linarith
  have t2 : 4 * t ≤ w := by have := min_le_right s w; linarith
  filter_upwards [h1,hu (ε / 2) (half_pos hε),hR (t / 2) (half_pos ht),hlo,hhi,hP.eventually_gt_atTop (1 / t),hP.eventually_gt_atTop (2 * K / t)] with j j1 ⟨y,j2,j3⟩ j4 j5 j6 j7 j8
  rw [div_lt_iff₀ ht] at j7 j8
  obtain ⟨o,o1,o2,o3⟩ := P1480.slice_point j2
  set N := ⌊t * p.scale j⌋₊ with hN
  have hPt : 0 < t * p.scale j := by linarith
  have n1 : (N : ℝ) ≤ t * p.scale j := Nat.floor_le hPt.le
  have n2 : t * p.scale j < N + 1 := Nat.lt_floor_add_one _
  have hPj : 0 < p.scale j := pos_of_mul_pos_right hPt ht.le
  have t1' := mul_le_mul_of_nonneg_right t1 hPj.le
  have t2' := mul_le_mul_of_nonneg_right t2 hPj.le
  have n3 : lo j + (N + 1) ≤ hi j := by
    have : (lo j : ℝ) + (N + 1) ≤ hi j := by linarith
    exact_mod_cast this
  obtain ⟨a,a1,a2,a3,a4⟩ : ∃ a, lo j ≤ a ∧ a + (N + 1) ≤ hi j ∧ a ≤ o ∧ o < a + (N + 1) := by
    by_cases h : o + (N + 1) ≤ hi j
    · exact ⟨o,o1,h,le_rfl,by omega⟩
    · exact ⟨hi j - (N + 1),by omega,by omega,by omega,by omega⟩
  refine ⟨a,a + (N + 1),a1,a2,?_,fun y' hy' => ?_⟩
  · have h2 := j4 a (a + (N + 1)) (by omega) (a2.trans j6)
    push_cast at h2
    have : (K : ℝ) < (((R j).interface a (a + (N + 1)) false).length : ℕ) := by linarith
    exact_mod_cast this
  · have h2 := j1 a (a + (N + 1)) (by push_cast; linarith) _ (mem_image_of_mem _ hy') _ (mem_image_of_mem _ (P1480.slice_mono a3 (by omega) o3))
    linarith [dist_triangle (p.placement ω j y') (p.placement ω j y) u]

theorem arc_length (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ) : (P965.arc B f u v).length = v - u := by simp [P965.arc]

/-- The rings of one caller are rich. -/
theorem rich_face (hS : SliceBalance p ω) {a b : S12.Address} {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)} (hF : ∀ᶠ j in atTop, P1867.StepAt (p.finite j ω) a b (R j)) : Rich p ω R := by
  intro η hη
  filter_upwards [hF,(hS η hη).2 a] with j ⟨l,z,e,s,runs,h1,h2,h3,_,h5,h6,_⟩ h7 lo hi hl hh
  rw [h6] at hh
  have h8 := (abs_lt.1 (h7 e (List.mem_of_getElem? h2) s runs h3 lo hi hl hh)).1
  have h9 : ((R j).interface lo hi false).length = ((runs.drop lo).take (hi - lo)).sum := by
    have e1 : (runs.take hi).sum = (runs.take lo).sum + ((runs.drop lo).take (hi - lo)).sum := by
      rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' hl]
    have e2 := P1629.take_le runs hi
    rw [← List.length_map (f := Prod.fst), h5, P1629.face_inner h1 h2 h3 lo hi (hl.trans hh) hh]
    split_ifs <;> rw [arc_length] <;> omega
  rw [h9]
  linarith

theorem rich_central (hS : SliceBalance p ω) (hcut : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) : Rich p ω fun j => centralPanel (p.finite j ω) := by
  intro η hη
  filter_upwards [hcut,(hS (η / 2) (half_pos hη)).1] with j ⟨pair,hp⟩ h7 lo hi hl hh
  rw [P1867.outer_blue hp] at hh
  have key : ∀ o ≤ palmBlue (p.finite j ω), |((innerBefore (centralPanel (p.finite j ω)) o : ℕ) : ℝ) - o| < η / 2 * p.scale j := fun o ho => by
    have h3 := h7 0 o (Nat.zero_le _) ho
    rw [P1681.inner_central hp ho] at h3
    push_cast at h3
    convert h3 using 2; ring
  have k1 := (abs_lt.1 (key lo (hl.trans hh))).2
  have k2 := (abs_lt.1 (key hi hh)).1
  rw [← List.length_map (f := Prod.fst), ((P1646.Gap5_of.1 _ pair hp).1 lo hi hl hh).2, arc_length, Nat.cast_sub (P1648.inner_mono _ hl)]
  linarith

/-- The ends of a slice of a ring whose length grows stay apart. -/
theorem wide {R : ℕ → ℕ} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ρ c c' : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ c) (hc : c < c') (hR : Tendsto (fun j => (R j : ℝ) / P j) atTop (𝓝 ρ)) :
    ∀ᶠ j in atTop, (⌊(R j : ℝ) * c⌋₊ : ℝ) + (c' - c) * ρ / 4 * P j ≤ ⌊(R j : ℝ) * c'⌋₊ := by
  have hd : 0 < (c' - c) * ρ := mul_pos (sub_pos.2 hc) hρ
  filter_upwards [hR.eventually_const_lt (half_lt_self hρ),hP.eventually_gt_atTop (4 / ((c' - c) * ρ)),hP.eventually_gt_atTop 0] with j j1 j2 j3
  rw [lt_div_iff₀ j3] at j1
  rw [div_lt_iff₀ hd] at j2
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (R j)) h0)
  have h2 := Nat.lt_floor_add_one ((R j : ℝ) * c')
  have h3 := mul_lt_mul_of_pos_left j1 (sub_pos.2 hc)
  nlinarith

/-- **Inner slots near a point of a slice.** -/
theorem slots_near {m : MosaicMarks} (S : Seen p ω) (g : P1819.Fit p ω m) {h i : ℕ} (hl : P1311.Legal p ω m h) {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {u : ST1.Sphere}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell, dist (p.placement ω j y) u < ε) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ j in atTop, ∃ a b, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerStart ≤ a ∧ b ≤ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerStop ∧
      K < ((panelAt p ω m h i r j).interface a b false).length ∧ ∀ y ∈ (panelAt p ω m h i r j).slice a b, dist (p.placement ω j y) u < ε := by
  have hv := hl.at hi
  have hring : P1823.isRing r = true := by cases r <;> simp_all [MosaicRequest.isChunk, P1823.isRing]
  rcases P1867.ring_cases hring with ⟨n,κ,hF⟩ | ⟨T,U,rfl⟩
  · obtain ⟨a,d,ρ,h1,-,h3,h4⟩ := P1867.child_ev g hl hi hF
    have H := S.face_run h1 h4 h3
    have hout := P1867.outer_ends hl hi hF
    obtain ⟨j₀,hj₀⟩ := hv.exists
    obtain ⟨-,-,⟨c1,c2,c3⟩,-⟩ := P1481.face_read hF hj₀
    have ec : P1514.cuts m r = P1481.ends m r := by rcases hF with rfl | ⟨t,t',rfl⟩ <;> rfl
    rw [ec] at hout
    refine many H.scale (rich_face S.slice h3) (w := ((P1481.ends m r).2 - (P1481.ends m r).1) * ρ / 4) (by have := mul_pos (sub_pos.2 c2) h1; positivity) ?_ ?_ H.mesh ?_ hε K
    · filter_upwards [hout,wide H.scale h1 c1 c2 h4] with j k1 k2
      rw [k1.1, k1.2]; exact k2
    · filter_upwards [hout] with j k1
      rw [k1.2]
      exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) c3)
    · intro δ hδ
      filter_upwards [hu δ hδ,hout] with j ⟨y,k1,k2⟩ k3
      refine ⟨y,?_,k2⟩
      rcases hF with rfl | ⟨t,t',rfl⟩
      · rw [k3.1, k3.2]
        unfold MosaicPiece.cell at k1
        rw [P865.request_eq] at k1
        simpa [P1481.ends] using k1
      · unfold MosaicPiece.cell at k1
        rw [P865.request_eq] at k1
        exact k1
  · have H := S.central_run
    have eP : ∀ j, panelAt p ω m h i (.central T U) j = centralPanel (p.finite j ω) := fun j => rfl
    have hcut : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair := by
      filter_upwards [S.typ.conv.caller []] with j ⟨c,hc,_⟩
      unfold finiteCaller at hc
      obtain ⟨pair,h1,-⟩ := Option.bind_eq_some_iff.mp hc
      exact ⟨pair,h1⟩
    obtain ⟨j₀,-,-,-,-,-,-,-,c1,c3,c2,-⟩ := hv.exists
    have c2 : mosaicTime m T < mosaicTime m U := P1867.lt_of_floor (Nat.cast_nonneg (palmBlue (p.finite j₀ ω))) c2
    refine many H.scale (rich_central S.slice hcut) (w := (mosaicTime m U - mosaicTime m T) * (p.limit ω).perimeter [] / 4) (by have := mul_pos (sub_pos.2 c2) H.pos; positivity) ?_ ?_ H.mesh ?_ hε K
    · filter_upwards [hcut,wide H.scale H.pos c1 c2 H.outer] with j ⟨pair,k1⟩ k2
      rw [P1867.outer_blue k1] at k2
      exact k2
    · filter_upwards [hcut] with j ⟨pair,k1⟩
      rw [P1867.outer_blue k1]
      exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) c3)
    · exact hu

end CriticalFK.P2173
#print axioms CriticalFK.P2173.slots_near
