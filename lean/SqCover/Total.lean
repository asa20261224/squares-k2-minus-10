import SqCover.Large
/-! The total mass of the pattern in the container of side `K ≥ 2 L + 2` is less than `K² - c`. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

/-- the mass of the container as a sum over the cells -/
theorem mass_inner_le {T : Tab} (hs : T.s = 24 * T.K + 96) :
    T.mass (inner T.K) ≤ 2097152 ^ 2 * (∑ a ∈ Finset.range (24 * T.K), ∑ b ∈ Finset.range (24 * T.K), T.dens (48 + a) (48 + b)
      + 2 * ∑ I ∈ Finset.range T.K, ∑ b ∈ Finset.range (24 * T.K), (at' T.ld T.s I (48 + b) : ℝ)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((48 : ℕ) : ℝ) * 2097152 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((48 + 24 * T.K : ℕ) : ℝ) * 2097152 := ⟨_, rfl⟩
  have hab : a ≤ b := by rw [ha, hb]; push_cast; have : (0:ℝ) ≤ T.K := Nat.cast_nonneg _; linarith
  have hin : inner T.K = Ioo a b ×ˢ Ioo a b := by unfold inner; rw [ha, hb]; push_cast; congr 1 <;> congr 1 <;> ring
  -- area
  have e1 : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ (MM T.s T.dens b b - MM T.s T.dens b a) - (MM T.s T.dens a b - MM T.s T.dens a a) := by
    obtain ⟨i1, i2⟩ := strip_v (n := T.s) (g := T.dens) (u := fun _ => a) (v := fun _ => b) measurable_const measurable_const hab
    have hm : MeasurableSet (inner T.K) := by rw [hin]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ ∫ q : ℝ × ℝ, (if a < q.2 ∧ q.2 ≤ b then sg a b q.1 else 0) * gd T.s T.dens q.1 q.2 := by
      rw [← integral_indicator hm]
      apply integral_mono ((integrable_gd _ _).indicator hm) i1
      intro q
      have g0 := gd_nonneg (n := T.s) T.dens_nonneg q.1 q.2
      have sg1 : ∀ x : ℝ, sg a b x = if a < x ∧ x ≤ b then 1 else 0 := by
        intro x; unfold sg
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : b < x ∧ x ≤ a => by linarith [h.1, h.2])), sub_zero]
      simp only [sg1]
      by_cases hq : q ∈ inner T.K
      · rw [indicator_of_mem hq]
        rw [hin] at hq
        simp only [hq.1.1, hq.1.2.le, hq.2.1, hq.2.2.le, and_self, ite_true, one_mul]; exact le_rfl
      · rw [indicator_of_notMem hq]
        split_ifs <;> simp [g0]
    refine this.trans (le_of_eq ?_)
    rw [i2]
    simp only [GG_sub]
    rw [intervalIntegral.integral_sub (ii_GG measurable_const _ _) (ii_GG measurable_const _ _), MM_sub, MM_sub]
  have grid : ∀ p q : ℕ, p ≤ T.s → q ≤ T.s → MM T.s T.dens ((p : ℝ) * 2097152) ((q : ℝ) * 2097152) = 2097152 ^ 2 * ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range q, T.dens i k := by
    intro p q hp hq
    have e : ∀ y, GG T.s T.dens ((p : ℝ) * 2097152) y = ∑ i ∈ Finset.range p, 2097152 * stp T.s (T.dens i) y := by
      intro y
      change Stp T.s (fun i => stp T.s (T.dens i) y) _ = _
      rw [Stp_grid _ _ p hp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    unfold MM
    simp only [e]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (intervalIntegrable_stp _ _ _ _).const_mul _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    change 2097152 * Stp T.s (T.dens i) _ = _
    rw [Stp_grid _ _ q hq]; ring
  have e1' : (MM T.s T.dens b b - MM T.s T.dens b a) - (MM T.s T.dens a b - MM T.s T.dens a a) =
      2097152 ^ 2 * ∑ x ∈ Finset.range (24 * T.K), ∑ y ∈ Finset.range (24 * T.K), T.dens (48 + x) (48 + y) := by
    rw [ha, hb, grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega)]
    simp only [Finset.sum_range_add _ 48 (24 * T.K), Finset.sum_add_distrib]
    ring
  -- lines
  have line : ∀ (I : ℕ) (S : Set ℝ), S ⊆ Ioo a b → ∫ y in S, T.lnd I y ≤ 2097152 * ∑ k ∈ Finset.range (24 * T.K), (at' T.ld T.s I (48 + k) : ℝ) := by
    intro I S hS
    have h1 : Stp T.s (fun k => (at' T.ld T.s I k : ℝ)) b - Stp T.s (fun k => (at' T.ld T.s I k : ℝ)) a = 2097152 * ∑ k ∈ Finset.range (24 * T.K), (at' T.ld T.s I (48 + k) : ℝ) := by
      rw [ha, hb, Stp_grid _ _ _ (by omega), Stp_grid _ _ _ (by omega), Finset.sum_range_add]; ring
    rw [← h1, Stp_sub, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (integrable_lnd I).integrableOn (Filter.Eventually.of_forall fun _ => lnd_nonneg _ _)
      (Filter.Eventually.of_forall fun y hy => Ioo_subset_Ioc_self (hS hy))
  have e2 : ∑ I ∈ Finset.range T.K, T.vert (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, 2097152 * ∑ k ∈ Finset.range (24 * T.K), (at' T.ld T.s I (48 + k) : ℝ) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.2)
  have e3 : ∑ I ∈ Finset.range T.K, T.hori (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, 2097152 * ∑ k ∈ Finset.range (24 * T.K), (at' T.ld T.s I (48 + k) : ℝ) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.1)
  rw [← Finset.mul_sum] at e2 e3
  unfold Tab.mass
  rw [e1'] at e1
  linarith

/-- a sum over all cells of a row -/
theorem sum_phi {L : ℕ} {F : ℕ → ℕ} (hF : ∀ u < 24, F (24 * L + 48 + (23 - u)) = F (24 * L + 48 + u)) (x : ℕ) :
    ∑ a ∈ Finset.range (24 * (2 * L + x)), F (phi L (2 * L + x) (48 + a)) = 2 * ∑ p ∈ Finset.range (24 * L), F (48 + p) + x * ∑ u ∈ Finset.range 24, F (24 * L + 48 + u) := by
  rw [show 24 * (2 * L + x) = 24 * L + (24 * x + 24 * L) by ring, Finset.sum_range_add, Finset.sum_range_add]
  have p1 : ∑ a ∈ Finset.range (24 * L), F (phi L (2 * L + x) (48 + a)) = ∑ p ∈ Finset.range (24 * L), F (48 + p) := by
    apply Finset.sum_congr rfl; intro a ha; have ha := Finset.mem_range.1 ha
    refine congrArg F ?_
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega
  have p3 : ∑ r ∈ Finset.range (24 * L), F (phi L (2 * L + x) (48 + (24 * L + (24 * x + r)))) = ∑ p ∈ Finset.range (24 * L), F (48 + p) := by
    rw [← Finset.sum_range_reflect (fun p => F (48 + p))]
    apply Finset.sum_congr rfl; intro r hr; have hr := Finset.mem_range.1 hr
    refine congrArg F ?_
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega
  have p2 : ∑ b ∈ Finset.range (24 * x), F (phi L (2 * L + x) (48 + (24 * L + b))) = ∑ b ∈ Finset.range (24 * x), F (24 * L + 48 + b % 24) := by
    apply Finset.sum_congr rfl; intro b hb; have hb := Finset.mem_range.1 hb
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rcases le_total (48 + (24 * L + b) - 48) (24 * (2 * L + x) + 47 - (48 + (24 * L + b))) with h | h
    · rw [min_eq_left h]; exact congrArg F (by omega)
    · rw [min_eq_right h, ← hF _ (Nat.mod_lt _ (by norm_num))]; exact congrArg F (by omega)
  have p4 : ∀ x : ℕ, ∑ b ∈ Finset.range (24 * x), F (24 * L + 48 + b % 24) = x * ∑ u ∈ Finset.range 24, F (24 * L + 48 + u) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      have e : ∑ u ∈ Finset.range 24, F (24 * L + 48 + (24 * x + u) % 24) = ∑ u ∈ Finset.range 24, F (24 * L + 48 + u) := by
        apply Finset.sum_congr rfl; intro u hu; have hu := Finset.mem_range.1 hu
        rw [show (24 * x + u) % 24 = u by omega]
      rw [show 24 * (x + 1) = 24 * x + 24 by ring, Finset.sum_range_add, ih, e]; ring
  rw [p1, p2, p3, p4]; ring

/-- a sum over all lines -/
theorem sum_psi (l : ℕ) (H : ℕ → ℕ) (x : ℕ) :
    ∑ I ∈ Finset.range (2 * (l + 1) + x), (if I = 0 then 0 else H (psi (l + 1) (2 * (l + 1) + x) I)) = 2 * ∑ J ∈ Finset.range l, H (J + 1) + (x + 1) * H (l + 1) := by
  rw [show 2 * (l + 1) + x = (l + 1) + ((x + 1) + l) by ring, Finset.sum_range_add _ (l + 1) ((x + 1) + l), Finset.sum_range_add _ (x + 1) l]
  have p1 : ∑ I ∈ Finset.range (l + 1), (if I = 0 then 0 else H (psi (l + 1) ((l + 1) + ((x + 1) + l)) I)) = ∑ J ∈ Finset.range l, H (J + 1) := by
    rw [Finset.sum_range_succ']
    simp only [ite_true, add_zero]
    apply Finset.sum_congr rfl; intro J hJ; have hJ := Finset.mem_range.1 hJ
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact congrArg H (by unfold psi; omega)
  have p2 : ∑ I ∈ Finset.range (x + 1), (if (l + 1) + I = 0 then 0 else H (psi (l + 1) ((l + 1) + ((x + 1) + l)) ((l + 1) + I))) = (x + 1) * H (l + 1) := by
    have : ∀ I ∈ Finset.range (x + 1), (if (l + 1) + I = 0 then 0 else H (psi (l + 1) ((l + 1) + ((x + 1) + l)) ((l + 1) + I))) = H (l + 1) := by
      intro I hI; have hI := Finset.mem_range.1 hI
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact congrArg H (by unfold psi; omega)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have p3 : ∑ r ∈ Finset.range l, (if (l + 1) + ((x + 1) + r) = 0 then 0 else H (psi (l + 1) ((l + 1) + ((x + 1) + l)) ((l + 1) + ((x + 1) + r)))) = ∑ J ∈ Finset.range l, H (J + 1) := by
    rw [← Finset.sum_range_reflect (fun J => H (J + 1))]
    apply Finset.sum_congr rfl; intro r hr; have hr := Finset.mem_range.1 hr
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact congrArg H (by unfold psi; omega)
  rw [p1, p2, p3]; ring

theorem list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

/-- the total mass is less than `K² - c` -/
theorem totalK {L c : ℕ} (hL : 1 ≤ L) (hy : TabSym T) (hT : T.K = 2 * L + 3) (M : Mid L T) (h : totOK T L c = true) {K : ℕ} (hK : 2 * L + 2 ≤ K) :
    (tabK L T K).mass (inner K) < ((K ^ 2 - c : ℕ) : ℝ) * (576 * T.sc * 2097152 ^ 2) := by
  have hs : T.s = 48 * L + 168 := by rw [hy.s, hT]; ring
  obtain ⟨x, rfl⟩ : ∃ x, K = 2 * L + x := ⟨K - 2 * L, by omega⟩
  have le := mass_inner_le (T := tabK L T (2 * L + x)) rfl
  change (tabK L T (2 * L + x)).mass (inner (2 * L + x)) ≤ 2097152 ^ 2 * (∑ a ∈ Finset.range (24 * (2 * L + x)), ∑ b ∈ Finset.range (24 * (2 * L + x)), (tabK L T (2 * L + x)).dens (48 + a) (48 + b)
      + 2 * ∑ I ∈ Finset.range (2 * L + x), ∑ b ∈ Finset.range (24 * (2 * L + x)), (at' (tabK L T (2 * L + x)).ld (tabK L T (2 * L + x)).s I (48 + b) : ℝ)) at le
  -- the area
  have a1 : ∑ a ∈ Finset.range (24 * (2 * L + x)), ∑ b ∈ Finset.range (24 * (2 * L + x)), (tabK L T (2 * L + x)).dens (48 + a) (48 + b) =
      ((∑ a ∈ Finset.range (24 * (2 * L + x)), ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.g T.s (phi L (2 * L + x) (48 + a)) (phi L (2 * L + x) (48 + b)) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
    have ha := Finset.mem_range.1 ha; have hb := Finset.mem_range.1 hb
    unfold Tab.dens
    rw [g_tabK L T (2 * L + x) (by change _ < 24 * (2 * L + x) + 96; omega) (by change _ < 24 * (2 * L + x) + 96; omega)]
  have a2 : ∀ i < 24 * L + 120, ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.g T.s i (phi L (2 * L + x) (48 + b))
      = 2 * ∑ q ∈ Finset.range (24 * L), at' T.g T.s i (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.g T.s i (24 * L + 48 + v) := by
    intro i hi
    refine sum_phi (F := fun k => at' T.g T.s i k) (fun u hu => ?_) x
    rw [hy.sym i (by omega) _ (by omega), hy.sym i (by omega) _ (by omega)]
    exact M.F2 u hu i hi
  have a3 : ∑ a ∈ Finset.range (24 * (2 * L + x)), ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.g T.s (phi L (2 * L + x) (48 + a)) (phi L (2 * L + x) (48 + b))
      = 2 * ∑ p ∈ Finset.range (24 * L), (2 * ∑ q ∈ Finset.range (24 * L), at' T.g T.s (48 + p) (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.g T.s (48 + p) (24 * L + 48 + v))
        + x * ∑ u ∈ Finset.range 24, (2 * ∑ q ∈ Finset.range (24 * L), at' T.g T.s (24 * L + 48 + u) (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.g T.s (24 * L + 48 + u) (24 * L + 48 + v)) := by
    rw [Finset.sum_congr rfl fun a _ => a2 _ (by have := phi_lt L (2 * L + x) (48 + a); omega)]
    refine sum_phi (F := fun i => 2 * ∑ q ∈ Finset.range (24 * L), at' T.g T.s i (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.g T.s i (24 * L + 48 + v)) (fun u hu => ?_) x
    rw [Finset.sum_congr rfl fun q hq => M.F2 u hu (48 + q) (by have := Finset.mem_range.1 hq; omega),
      Finset.sum_congr rfl fun v hv => M.F2 u hu (24 * L + 48 + v) (by have := Finset.mem_range.1 hv; omega)]
  -- the lines
  have l1 : ∑ I ∈ Finset.range (2 * L + x), ∑ b ∈ Finset.range (24 * (2 * L + x)), (at' (tabK L T (2 * L + x)).ld (tabK L T (2 * L + x)).s I (48 + b) : ℝ) =
      ((∑ I ∈ Finset.range (2 * L + x), (if I = 0 then 0 else ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.ld T.s (psi L (2 * L + x) I) (phi L (2 * L + x) (48 + b))) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro I hI
    have hI := Finset.mem_range.1 hI
    rw [Finset.sum_congr rfl fun b hb => by rw [ld_tabK L T (2 * L + x) hI (by have := Finset.mem_range.1 hb; change _ < 24 * (2 * L + x) + 96; omega)]]
    split_ifs <;> simp
  have l2 : ∑ I ∈ Finset.range (2 * L + x), (if I = 0 then 0 else ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.ld T.s (psi L (2 * L + x) I) (phi L (2 * L + x) (48 + b)))
      = 2 * ∑ J ∈ Finset.range (L - 1), (2 * ∑ q ∈ Finset.range (24 * L), at' T.ld T.s (J + 1) (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.ld T.s (J + 1) (24 * L + 48 + v))
        + (x + 1) * (2 * ∑ q ∈ Finset.range (24 * L), at' T.ld T.s L (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.ld T.s L (24 * L + 48 + v)) := by
    have e : ∀ J ≤ L, ∑ b ∈ Finset.range (24 * (2 * L + x)), at' T.ld T.s J (phi L (2 * L + x) (48 + b))
        = 2 * ∑ q ∈ Finset.range (24 * L), at' T.ld T.s J (48 + q) + x * ∑ v ∈ Finset.range 24, at' T.ld T.s J (24 * L + 48 + v) := fun J hJ =>
      sum_phi (F := fun k => at' T.ld T.s J k) (fun u hu => M.L2 J hJ u hu) x
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    rw [sum_psi l (fun J => ∑ b ∈ Finset.range (24 * (2 * (l + 1) + x)), at' T.ld T.s J (phi (l + 1) (2 * (l + 1) + x) (48 + b))) x]
    rw [e (l + 1) le_rfl, Finset.sum_congr rfl fun J hJ => e (J + 1) (by have := Finset.mem_range.1 hJ; omega), Nat.add_sub_cancel]
  rw [a1, a3, l1, l2] at le
  unfold totOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, list_sum] at h
  obtain ⟨⟨⟨hc, h0⟩, h1⟩, h2⟩ := h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at le
  generalize (∑ p ∈ Finset.range (24 * L), ∑ q ∈ Finset.range (24 * L), at' T.g T.s (48 + p) (48 + q)) = Scc at *
  generalize (∑ p ∈ Finset.range (24 * L), ∑ v ∈ Finset.range 24, at' T.g T.s (48 + p) (24 * L + 48 + v)) = Scp at *
  generalize (∑ u ∈ Finset.range 24, ∑ q ∈ Finset.range (24 * L), at' T.g T.s (24 * L + 48 + u) (48 + q)) = Spc at *
  generalize (∑ u ∈ Finset.range 24, ∑ v ∈ Finset.range 24, at' T.g T.s (24 * L + 48 + u) (24 * L + 48 + v)) = Spp at *
  generalize (∑ J ∈ Finset.range (L - 1), ∑ q ∈ Finset.range (24 * L), at' T.ld T.s (J + 1) (48 + q)) = SA at *
  generalize (∑ J ∈ Finset.range (L - 1), ∑ v ∈ Finset.range 24, at' T.ld T.s (J + 1) (24 * L + 48 + v)) = SB at *
  generalize (∑ q ∈ Finset.range (24 * L), at' T.ld T.s L (48 + q)) = AL at *
  generalize (∑ v ∈ Finset.range 24, at' T.ld T.s L (24 * L + 48 + v)) = BL at *
  obtain ⟨r, hr⟩ : ∃ r, 4 * L ^ 2 = r + c := ⟨4 * L ^ 2 - c, by omega⟩
  rw [show 4 * L ^ 2 - c = r by omega] at h0
  have hN : (2 * L + x) ^ 2 - c = x ^ 2 + 4 * L * x + r := by
    have : (2 * L + x) ^ 2 = x ^ 2 + 4 * L * x + 4 * L ^ 2 := by ring
    omega
  rw [hN]
  have key : 2 * (2 * Scc + x * Scp) + x * (2 * Spc + x * Spp) + 2 * (2 * (2 * SA + x * SB) + (x + 1) * (2 * AL + x * BL)) < (x ^ 2 + 4 * L * x + r) * (576 * T.sc) := by
    have k1 := Nat.mul_le_mul_left x h1
    have k2 := Nat.mul_le_mul_left (x ^ 2) h2
    nlinarith
  have key' : ((2 * (2 * Scc + x * Scp) + x * (2 * Spc + x * Spp) + 2 * (2 * (2 * SA + x * SB) + (x + 1) * (2 * AL + x * BL)) : ℕ) : ℝ) < (((x ^ 2 + 4 * L * x + r) * (576 * T.sc) : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at le key' ⊢
  nlinarith
end SqCover
