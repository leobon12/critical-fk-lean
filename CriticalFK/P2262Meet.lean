import CriticalFK.P2262Core

/-! P2262, part 16: **a slice and a bridge at one good block**, both directions (`meets`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 P1548 P2153 P2179
open P2067 (ringPath)
open P1480 (turnTo)
open P598 (kid BornAt)
open P2148 (Fine point tt)
open P2181 (Hit Trace Land)
open P2178 (trace)
open P2082 (loop)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {V : S12.Address → K13.Visit}

theorem meets (S : Scene y b V) {s p jj i m : ℕ} {P : Part} {c : S12.Address} (hs : b.Spot s jj (.bridge c m)) (hp : b.Spot p i P) (hc : b.isChunk i = true) {k l : ℕ} (hk : k < 2) (hl : l < 2) :
    (∀ᶠ n in atTop, ∀ d e d' e', Hit (b.face y (i,true,k) n) (b.face y (jj,false,l) n) d e → Hit (b.face y (i,true,k) n) (b.face y (jj,false,l) n) d' e' → d = d' ∧ e = e') ∧
    ∀ φ v, Trace y.primary.scale (b.face y (i,true,k)) (b.face y (jj,false,l)) φ v ↔ v = 0 ∧ Land y b i k l P (.bridge c m) φ := by
  obtain ⟨κ, τ, g₁, r, ℓ, B⟩ := landing S hs hp hc hk
  have hP := S.read hp
  obtain ⟨g, f, f', hA⟩ := arc_of hP hc
  have hcuts : ∃ q, (mosaicRequests b.h)[i]? = some q ∧ P1681.Cuts q := P2181.chunk_cuts (S.same ▸ hP) hc
  obtain ⟨q, hq, hcut⟩ := hcuts
  have hone := P2181.slice_one S.env hq hcut hk
  have hfull := (P2181.slice_full S.env S.balance hq hcut hk).1
  have hscale := S.scale
  have G := S.fine.good
  have Z := slab_of S.site S.legal S.same S.reads G.tour hp hA hk
  obtain ⟨rev, K, M, κ₀, L, N⟩ := Z.line
  obtain ⟨R, lo, hi, ρ, α, β, δ, H, l1, l2, St, a0, a1, a2, e1, e2⟩ := Z.seat
  set vv := surfaceInput y b.ω with hvv
  have hpG : (V g).positive = true := P2082.own_positive G (P2252.own_side N.side)
  have hpB : (V g₁).positive = true := P2082.own_positive G (P2252.own_side B.side)
  set x := point (surfaceInput y b.ω, b.r.2) V c τ with hx
  obtain ⟨t, ht⟩ := P2252.side_path S.site.fit S.site.seen G B.side
  have X1 : ringPath vv b.r.2 V g₁ (turnTo t (r / size vv g₁ (roof vv c))) = x := ring_lim G B.side ht B.pos B.lt fun u w _ h1 h2 _ => B.at_.ring hscale B.ring h1 h2
  have T1 := P2252.turn_open (t := t) B.pos B.lt
  have mem1 : x ∈ loop (vv, b.r.2) (V g₁) := by
    have := P2082.ring_mem G hpB (turnTo t (r / size vv g₁ (roof vv c)))
    rwa [show ringPath (vv, b.r.2).1 (vv, b.r.2).2 V g₁ _ = x from X1] at this
  have hρ := H.pos
  have hL : L = ρ * (β - α) := tendsto_nhds_unique N.reach (St.reach H l1 l2 a1)
  have noEnd : ∀ z, End b.u z → turnTo t (r / size vv g₁ (roof vv c)) ≠ z := by
    rintro z (rfl | rfl | ⟨lo, hi, k, hlt, rfl⟩) h
    · exact absurd T1.1 (by rw [h]; exact lt_irrefl _)
    · exact absurd T1.2 (by rw [h]; exact lt_irrefl _)
    · exact S.free c m κ τ g₁ _ B.born hpB T1 X1 lo hi k hlt h.symm
  have rimIn : ∀ {n : ℕ → ℕ} {φ α' β' : ℝ}, (∀ᶠ j in atTop, (ℓ j, n j) ∈ b.face y (i,true,k) j) → Tendsto (fun j => (n j : ℝ) / y.primary.scale j) atTop (𝓝 φ) → α' < φ → φ < β' → x ∈ b.rim y (i,true,k) α' β' := by
    intro n φ α' β' h1 h2 h3 h4
    refine B.at_.mem ?_
    filter_upwards [h1, h2.eventually_const_lt h3, h2.eventually_lt_const h4, hscale.eventually_gt_atTop 0] with j k1 k2 k3 k4
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, mem_iUnion₂.2 ⟨(ℓ j, n j), ⟨k1, ((lt_div_iff₀ k4).1 k2).le, ((div_lt_iff₀ k4).1 k3).le⟩, hz⟩, rfl⟩
  refine ⟨?_, fun φ v => ⟨?_, ?_⟩⟩
  · filter_upwards [B.hit, hone] with j h1 h2 d e d' e' h3 h4
    obtain ⟨rfl, -, w1⟩ := h1 l hl _ _ h3
    obtain ⟨rfl, -, w2⟩ := h1 l hl _ _ h4
    exact ⟨h2 _ _ _ w1 w2, rfl⟩
  · rintro ⟨d, e, h, hd, he⟩
    have h' : ∀ᶠ j in atTop, e j = 0 ∧ l = κ.val ∧ (ℓ j, d j) ∈ b.face y (i,true,k) j := by
      filter_upwards [h, B.hit] with j h1 h2 using h2 l hl _ _ h1
    obtain ⟨-, -, hlκ, -⟩ := h'.exists
    have hF : ∀ᶠ j in atTop, (ℓ j, d j) ∈ b.face y (i,true,k) j := h'.mono fun j h => h.2.2
    have hv0 : v = 0 := tendsto_nhds_unique he (tendsto_const_nhds.congr' (h'.mono fun j h => by simp [h.1]))
    have φ0 : 0 ≤ φ := ge_of_tendsto hd (by
      filter_upwards [hscale.eventually_gt_atTop 0] with j hj using div_nonneg (Nat.cast_nonneg _) hj.le)
    have φL : φ ≤ L := le_of_tendsto_of_tendsto hd N.reach (by
      filter_upwards [hF, hfull.2, hscale.eventually_gt_atTop 0] with j h1 h2 h3
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2.2 _ _ h1) h3.le)
    have φρ : 0 ≤ φ / ρ ∧ φ / ρ ≤ β - α := ⟨div_nonneg φ0 hρ.le, by rw [div_le_iff₀ hρ, mul_comm, ← hL]; exact φL⟩
    have X0 := seat_lim B.at_ S.site.fit G.tour H (P2148.ring_cont G hpG) St l1 l2 hF hd
    have hm : frac δ ρ α β φ ∈ Icc (0 : ℝ) 1 := by
      unfold frac; split_ifs <;> constructor <;> linarith [φρ.1, φρ.2]
    obtain rfl : g = g₁ := by
      refine P2252.same_ring G N.side B.side ?_ mem1
      have := P2082.ring_mem G hpG (frac δ ρ α β φ)
      rwa [show ringPath (vv, b.r.2).1 (vv, b.r.2).2 V g _ = x from X0] at this
    have eT := P2082.ring_once G hpG _ T1 _ hm (X1.trans X0.symm)
    have φ1 : φ ≠ 0 := by
      rintro rfl
      unfold frac at eT
      rw [zero_div, add_zero, sub_zero] at eT
      split_ifs at eT
      · exact noEnd _ e1 eT
      · exact noEnd _ e2 eT
    have φ2 : φ ≠ L := by
      rintro rfl
      have : φ / ρ = β - α := by rw [hL]; field_simp
      unfold frac at eT
      rw [this] at eT
      split_ifs at eT
      · exact noEnd _ e2 (eT.trans (by ring))
      · exact noEnd _ e1 (eT.trans (by ring))
    have φ0 := lt_of_le_of_ne φ0 (Ne.symm φ1)
    have φL := lt_of_le_of_ne φL φ2
    refine ⟨hv0, c, m, κ, τ, rfl, S.same ▸ B.born, hlκ, (side_iff hA hk B.side).1 ?_, L, N.reach, φ0, φL, fun α' β' _ h2 h3 _ => ⟨x, by rw [B.body]; exact mem_singleton _, rimIn hF hd h2 h3⟩⟩
    by_contra hne
    obtain ⟨η, n0, n1⟩ := exists_between (show 0 < min (φ / 4) ((L - φ) / 4) from lt_min (by linarith) (by linarith))
    rw [lt_min_iff] at n1
    obtain ⟨j, ⟨k1, k2, k3⟩, k4, k5, k6, k7, n, k8, -⟩ := ((N.wide hscale (φ := φ) n0 (by linarith) (by linarith)).and (N.num.and ((P2223.near_of hscale hd n0).and (hF.and ((S.labels.two _ _ _ N.side B.side hne).and (B.ring 1 one_pos)))))).exists
    have m0 : 0 < η * y.primary.scale j := mul_pos n0 k1
    obtain ⟨w1, w2⟩ := k3 (d j) (k5.trans (by linarith))
    obtain ⟨ℓ', X, ⟨-, w3⟩, w4, -⟩ := k4 (d j) w1 w2
    have : ℓ j = ℓ' := w3 _ k6 rfl
    exact k7 _ _ _ w4 (this ▸ k8)
  · rintro ⟨rfl, c', m', κ', τ', hQ, hB', hlκ, hin, L', hL', φ0, φL, hW⟩
    cases hQ
    obtain rfl := tendsto_nhds_unique N.reach hL'
    rw [← S.same] at hB'
    obtain rfl := S.fine.tree.once _ _ _ _ _ _ B.born hB'
    obtain rfl := P2114.born_side S.site.fit B.born hB'
    have hW' : ∀ α β, 0 ≤ α → α < φ → φ < β → β < L → x ∈ b.rim y (i,true,k) α β := fun α β h1 h2 h3 h4 => by
      obtain ⟨z, z1, z2⟩ := hW α β h1 h2 h3 h4
      rw [B.body, mem_singleton_iff] at z1
      have z1 : z = x := z1
      exact z1 ▸ z2
    obtain ⟨q0, q1⟩ := N.spot_in φ0 φL
    have hr : ∀ {u w : ℝ}, u < spot rev κ₀ φ → spot rev κ₀ φ < w → x ∈ ringRim y b.ω g (Under vv P k) u w := fun h1 h2 => N.rim hscale φ0 φL hW' h1 h2
    obtain rfl : g = g₁ := by
      obtain ⟨t', ht'⟩ := P2252.side_path S.site.fit S.site.seen G N.side
      have X2 := ring_lim G N.side ht' q0 q1 fun u w _ h1 h2 _ => hr h1 h2
      refine P2252.same_ring G N.side B.side ?_ mem1
      have := P2082.ring_mem G hpG (turnTo t' (spot rev κ₀ φ / size vv g (Under vv P k)))
      rwa [show ringPath (vv, b.r.2).1 (vv, b.r.2).2 V g _ = x from X2] at this
    have hU : Under vv P k = roof vv c := (side_iff hA hk B.side).2 hin
    rw [hU] at hr q1 N
    have X2 := ring_lim G B.side ht q0 q1 fun u w _ h1 h2 _ => hr h1 h2
    have eT := P2082.ring_once G hpG _ T1 _ (Ioo_subset_Icc_self (P2252.turn_open (t := t) q0 q1)) (X1.trans X2.symm)
    have hz : 0 < size vv g (roof vv c) := B.pos.trans B.lt
    have er : r = spot rev κ₀ φ := by
      have : r / size vv g (roof vv c) = spot rev κ₀ φ / size vv g (roof vv c) := by
        cases t <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at eT <;> linarith
      exact (div_left_inj' hz.ne').1 this
    have back := fun {ε : ℝ} (hε : 0 < ε) => N.back hscale S.labels φ0 φL (ℓ := ℓ) (er ▸ B.ring) hε
    obtain ⟨d, hd⟩ := Filter.skolem.1 ((back one_pos).mono fun j ⟨n, h, _⟩ => (⟨n, h⟩ : ∃ n, (ℓ j, n) ∈ b.face y (i,true,k) j))
    refine ⟨d, fun _ => 0, ?_, P1311.tendsto_of_close fun ε hε => ?_, by simp⟩
    · filter_upwards [hd, B.slot] with j h1 h2
      exact ⟨ℓ j, h1, hlκ ▸ h2⟩
    · filter_upwards [hd, back hε, hone, hscale.eventually_gt_atTop 0] with j h1 ⟨n, h2, h3⟩ h4 h5
      rw [h4 _ _ _ h1 h2]
      have e : (n : ℝ) / y.primary.scale j - φ = ((n : ℝ) - φ * y.primary.scale j) / y.primary.scale j := by field_simp
      rw [e, abs_div, abs_of_pos h5, div_le_iff₀ h5]
      exact h3

end CriticalFK.P2262
