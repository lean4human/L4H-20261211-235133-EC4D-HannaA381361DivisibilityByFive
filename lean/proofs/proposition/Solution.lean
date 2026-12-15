-- trureturing-ref: 999a57778bf361c88e0252a5f29e1da97bfd7766
import Target
import D5.S1.Recurrence.Parity.HannaA381361AllOdd


open PowerSeries Finset

open D5.S1.Recurrence.Residue.IntegralEGFComposition
open D5.S1.Recurrence.Residue.QuarticEGFFixedPoint
open D5.S1.Recurrence.Parity.ExponentialImplicitParityPeriodThree (egfMul)

open D5.S1.Recurrence.Algebraic.HannaAbsoluteCubicCongruence (absSeries)

lemma smallChoose {n k : ℕ} (hn : 5 ≤ n) (hk : k < 5) (hl : n-k < 5) :
    (5 : ℤ) ∣ (n.choose k : ℤ) := by
  have h : n ≤ 8 := by omega
  interval_cases n <;> interval_cases k <;> first | omega | decide

lemma fiveMul {f g : ℕ → ℤ} {n : ℕ} (hn : 5 ≤ n)
    (hf : ∀ i, 5 ≤ i → i ≤ n → 5 ∣ f i)
    (hg : ∀ i, 5 ≤ i → i ≤ n → 5 ∣ g i) :
    5 ∣ egfMul f g n := by
  apply Finset.dvd_sum
  intro i hi
  have h := mem_range.mp hi
  by_cases a : 5 ≤ i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hf i a (by omega)) _) _
  by_cases b : 5 ≤ n-i
  · exact dvd_mul_of_dvd_right (hg _ b (by omega)) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (smallChoose hn (by omega) (by omega)) _) _

lemma invSquareODE (A B : PowerSeries ℚ) (mul : A^2 * B = 1)
    (da : derivative A = A * absSeries B) :
    derivative B = -(B * absSeries B + B * absSeries B) := by
  have h := congrArg (derivative (R := ℚ)) mul
  rw [pow_two, Derivation.leibniz, Derivation.leibniz, da, Derivation.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  calc
    derivative B = (A^2 * B) * derivative B := by rw [mul,one_mul]
    _ = B * ((A*A) * derivative B + B * (A * (A * absSeries B) + A * (A * absSeries B))) -
        (A^2 * B) * (B * absSeries B + B * absSeries B) := by ring
    _ = _ := by rw [h,mul]; ring

lemma fiveCoeff (A B : PowerSeries ℚ) (n : ℕ) :
    eCoeff (A * absSeries B) n = egfMul (eCoeff A) (fun i => |eCoeff B i|) n := by
  rw [eCoeff_mul,egfMul]
  apply sum_congr rfl
  intro i _
  simp only [absSeries,eCoeff,coeff_mk,abs_mul,
    abs_of_nonneg (show (0 : ℚ) ≤ (n-i).factorial by positivity)]

lemma liftConv {f g : ℕ → ℚ} {n : ℕ}
    (hf : ∀ i ≤ n, ∃ z : ℤ, f i = z)
    (hg : ∀ i ≤ n, ∃ z : ℤ, g i = z) :
    ∃ z : ℤ, egfMul f (fun i => |g i|) n = z := by
  choose! a ha using hf
  choose! b hb using hg
  refine ⟨egfMul a (fun i => |b i|) n,?_⟩
  unfold egfMul
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [ha i (Nat.le_of_lt_succ (mem_range.mp hi)),hb _ (Nat.sub_le _ _)]
  simp

def pairRec {R : Type} [CommRing R] [LinearOrder R] (a b : ℕ → R) :=
  a 0 = 1 ∧ b 0 = 1 ∧ ∀ n,
    a (n+1) = egfMul a (fun i => |b i|) n ∧
    b (n+1) = -(egfMul b (fun i => |b i|) n + egfMul b (fun i => |b i|) n)

lemma pairIntegral {a b : ℕ → ℚ} (h : pairRec a b) (n : ℕ) :
    (∃ z : ℤ, a n = z) ∧ (∃ z : ℤ, b n = z) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨⟨1,by simp [h.1]⟩,⟨1,by simp [h.2.1]⟩⟩
    | succ n =>
      have ha := fun i (hi : i ≤ n) => (ih i (by omega)).1
      have hb := fun i (hi : i ≤ n) => (ih i (by omega)).2
      obtain ⟨z,eq⟩ := liftConv hb hb
      rw [(h.2.2 n).1,(h.2.2 n).2,eq]
      exact ⟨liftConv ha hb,⟨-(z+z),by push_cast; rfl⟩⟩

lemma fiveBase {a b : ℕ → ℤ} (h : pairRec a b) : 5 ∣ a 5 ∧ 5 ∣ b 5 := by
  obtain ⟨a0,b0,recAB⟩ := h
  obtain ⟨a1,b1⟩ := recAB 0
  norm_num [egfMul,sum_range_succ,Nat.choose,a0,b0] at a1 b1
  obtain ⟨a2,b2⟩ := recAB 1
  norm_num [egfMul,sum_range_succ,Nat.choose,a0,b0,a1,b1] at a2 b2
  obtain ⟨a3,b3⟩ := recAB 2
  norm_num [egfMul,sum_range_succ,Nat.choose,a0,b0,a1,b1,a2,b2] at a3 b3
  obtain ⟨a4,b4⟩ := recAB 3
  norm_num [egfMul,sum_range_succ,Nat.choose,a0,b0,a1,b1,a2,b2,a3,b3] at a4 b4
  obtain ⟨a5,b5⟩ := recAB 4
  norm_num [egfMul,sum_range_succ,Nat.choose,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4] at a5 b5
  rw [a5,b5]
  decide

lemma fiveBoth {a b : ℕ → ℤ} (h : pairRec a b) (n : ℕ) (hn : 5 ≤ n) :
    5 ∣ a n ∧ 5 ∣ b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 5
    · subst n
      exact fiveBase h
    obtain _ | n := n
    · omega
    have ha := fun i (p : 5 ≤ i) (q : i ≤ n) => (ih i (by omega) p).1
    have hb := fun i (p : 5 ≤ i) (q : i ≤ n) => (ih i (by omega) p).2
    have hc (i : ℕ) (p : 5 ≤ i) (q : i ≤ n) : 5 ∣ |b i| := by
      rcases le_total 0 (b i) with t | t
      · rw [abs_of_nonneg t]; exact hb i p q
      · rw [abs_of_nonpos t,dvd_neg]
        exact hb i p q
    rw [(h.2.2 n).1,(h.2.2 n).2,dvd_neg]
    have hi := fiveMul (by omega : 5 ≤ n) hb (g := fun i => |b i|) hc
    exact ⟨fiveMul (by omega) ha hc,dvd_add hi hi⟩

lemma convCast (a b : ℕ → ℤ) (n : ℕ) :
    ((egfMul a (fun i => |b i|) n : ℤ) : ℚ) =
      egfMul (fun i => (a i : ℚ)) (fun i => |(b i : ℚ)|) n := by
  simp [egfMul]

lemma fiveRat {a b : ℕ → ℚ} (h : pairRec a b) (n : ℕ) (hn : 5 ≤ n) :
    ∃ k : ℤ, a n = 5 * (k : ℚ) := by
  choose f hf using fun j => (pairIntegral h j).1
  choose g hg using fun j => (pairIntegral h j).2
  have recZ : pairRec f g := by
    rw [funext hf,funext hg] at h
    obtain ⟨ha,hb,recAB⟩ := h
    dsimp only at ha hb recAB
    refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
    intro i
    obtain ⟨u,v⟩ := recAB i
    rw [← convCast] at u v
    exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩
  obtain ⟨k,hk⟩ := (fiveBoth recZ n hn).1
  exact ⟨k,by rw [hf,hk]; simp⟩

lemma seriesPair (A B : PowerSeries ℚ) (a : constantCoeff A = 1)
    (b : constantCoeff B = 1) (mul : A^2 * B = 1)
    (da : derivative A = A * absSeries B) : pairRec (eCoeff A) (eCoeff B) := by
  refine ⟨by simpa using a,by simpa using b,?_⟩
  intro n
  rw [← eCoeff_derivative, ← eCoeff_derivative,da,invSquareODE A B mul da,
      fiveCoeff,← fiveCoeff B B]
  simp [eCoeff,mul_add]

lemma fromSource (A I : PowerSeries ℚ) (a : constantCoeff A = 1)
    (i : constantCoeff I = 0) (di : derivative I = absSeries ((A^2)⁻¹))
    (h : A = (PowerSeries.exp ℚ).subst I) (n : ℕ) (hn : 4 < n) :
    ∃ k : ℤ, (Nat.factorial n : ℚ) * PowerSeries.coeff n A = 5 * (k : ℚ) := by
  have da : derivative A = A * absSeries ((A^2)⁻¹) := by
    conv_lhs => rw [h]
    rw [derivative_subst (.of_constantCoeff_zero i),derivative_exp,di,← h]
  exact fiveRat (seriesPair A ((A^2)⁻¹) a (by simp [a])
    (PowerSeries.mul_inv_cancel _ (by simp [a])) da) n hn

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · exact D5.S1.Recurrence.Parity.HannaA381361AllOdd.result.1
  · rintro A ⟨a,I,i,di,h⟩ n hn
    exact fromSource A I a i di h n hn
