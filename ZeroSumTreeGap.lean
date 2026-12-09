/-
  Unbounded Zero-Sum vs. 2-Color Ramsey Separation for Subdivided Stars T_{a,b}
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).

  Main results:
  1. Multi-apex zero-sum lower bound:
       For all b >= 5, a > b, and k with 6*k <= b + 1,
       R(T_{a,b}, Z_{a+b}) >= 2*a - 1 + k.
       In particular, R(T_{a,b}, Z_{a+b}) >= 2*a - 1 + floor((b+1)/6).
  2. Sharpness of the multi-apex threshold:
       For b >= 5, k = floor((b+1)/6) + 1, and a >= 5*k + 1,
       the multi-apex labeling on 2*a - 2 + k vertices DOES contain a zero-sum T_{a,b}.
  3. Exact 2-color Ramsey number (self-contained, including Konig's theorem):
       For all b >= 5 and even a >= 2*(b-1)^2 + 2,
       R(T_{a,b}, 2) = 2*a - 1.
  4. Unbounded separation theorem:
       For every C >= 1, there exist infinitely many trees T_{a,b} with m = a + b edges
       such that R(T_{a,b}, Z_m) - R(T_{a,b}, 2) >= C.
-/

namespace ZeroSumTreeGap

/-! ## Section 1: Finite Sums and Counting Utilities -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFin_le_sumFin (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_const (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.mul_add]

theorem sumFin_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨n, Nat.lt_succ_self n⟩]

def countPred (n : Nat) (P : Fin n → Bool) : Nat :=
  sumFin n (fun i => if P i then 1 else 0)

theorem countPred_le (n : Nat) (P : Fin n → Bool) : countPred n P ≤ n := by
  unfold countPred
  have h := sumFin_le_sumFin n (fun i => if P i then 1 else 0) (fun _ => 1) (fun i => by
    cases P i <;> decide)
  rw [sumFin_const, Nat.mul_one] at h
  exact h

theorem countPred_mono (n : Nat) (P Q : Fin n → Bool)
    (h : ∀ i, P i = true → Q i = true) : countPred n P ≤ countPred n Q := by
  unfold countPred
  apply sumFin_le_sumFin
  intro i
  cases hpi : P i
  · simp
  · have hqi := h i hpi
    simp [hqi]

theorem countPred_add_compl (n : Nat) (P : Fin n → Bool) :
    countPred n P + countPred n (fun i => !P i) = n := by
  unfold countPred
  rw [← sumFin_add]
  have h : sumFin n (fun i => (if P i then 1 else 0) + (if !P i then 1 else 0)) =
           sumFin n (fun _ => 1) := by
    apply sumFin_congr
    intro i
    cases P i <;> decide
  rw [h, sumFin_const, Nat.mul_one]

/-- Pigeonhole on injective maps into a predicate of bounded count. -/
theorem countPred_inj_le {m n : Nat} (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j)
    (P : Fin n → Bool) :
    countPred m (fun i => P (f i)) ≤ countPred n P := by
  induction m generalizing P with
  | zero =>
    simp [countPred, sumFin]
  | succ m ih =>
    let f' : Fin m → Fin n := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hf' : ∀ i j, f' i = f' j → i = j := by
      intro i j hij
      have h := hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    let xlast : Fin n := f ⟨m, Nat.lt_succ_self m⟩
    have hnot : ∀ i : Fin m, f' i ≠ xlast := by
      intro i hi
      have h := hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ hi
      have hv : i.val = m := congrArg Fin.val h
      exact Nat.ne_of_lt i.isLt hv
    let P' : Fin n → Bool := fun y => P y && !(decide (y = xlast))
    have hstep : countPred (m + 1) (fun i => P (f i)) =
        countPred m (fun i => P' (f' i)) + (if P xlast then 1 else 0) := by
      unfold countPred
      simp only [sumFin]
      have hc : sumFin m (fun i => if P (f' i) then 1 else 0) =
                sumFin m (fun i => if P' (f' i) then 1 else 0) := by
        apply sumFin_congr
        intro i
        have hne := hnot i
        simp [P', hne]
      rw [hc]
    have hih := ih f' hf' P'
    have hsplit : countPred n P = countPred n P' + (if P xlast then 1 else 0) := by
      unfold countPred
      have hsum : sumFin n (fun y => if P y then 1 else 0) =
          sumFin n (fun y => (if P' y then 1 else 0) + (if y = xlast then (if P y then 1 else 0) else 0)) := by
        apply sumFin_congr
        intro y
        by_cases hy : y = xlast
        · subst hy
          simp [P']
        · simp [P', hy]
      rw [hsum, sumFin_add]
      have hsingle : sumFin n (fun y => if y = xlast then (if P y then 1 else 0) else 0) =
          (if P xlast then 1 else 0) := by
        have hgen : ∀ (k : Nat) (hk : k ≤ n) (g : Fin n → Nat) (a : Fin n),
            (∀ y : Fin n, y ≠ a → g y = 0) →
            sumFin k (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
              if a.val < k then g a else 0 := by
          intro k
          induction k with
          | zero =>
            intro _ _ _ _
            simp [sumFin]
          | succ k ihk =>
            intro hk g a hga
            simp only [sumFin]
            have h1 := ihk (Nat.le_of_succ_le hk) g a hga
            rw [h1]
            by_cases hlt : a.val < k
            · have hne : (⟨k, hk⟩ : Fin n) ≠ a := by
                intro heq
                have hv : k = a.val := congrArg Fin.val heq
                omega
              have hlt' : a.val < k + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt', hga ⟨k, hk⟩ hne]
            · by_cases heq : a.val = k
              · have ha : (⟨k, hk⟩ : Fin n) = a := Fin.ext heq.symm
                have hlt' : a.val < k + 1 := by omega
                simp [hlt, hlt', ha]
              · have hne : (⟨k, hk⟩ : Fin n) ≠ a := by
                  intro h
                  have hv : k = a.val := congrArg Fin.val h
                  omega
                have hlt' : ¬(a.val < k + 1) := by omega
                simp [hlt, hlt', hga ⟨k, hk⟩ hne]
        have hres := hgen n (Nat.le_refl n)
          (fun y => if y = xlast then (if P y then 1 else 0) else 0)
          xlast (fun y hy => by simp [hy])
        simpa [xlast.isLt] using hres
      rw [hsingle]
    omega

/-! ## Section 2: Subdivided Star T_{a,b} and Ramsey Definitions -/

/-- An embedding of the subdivided star T_{a,b} (with a >= b) into K_N.
    Vertices: center c, b middle vertices u_i, b outer leaves w_i, (a-b) direct leaves l_j.
    Edges: (c, u_i), (u_i, w_i) for i < b, and (c, l_j) for j < a - b. -/
structure Emb (N a b : Nat) where
  c : Fin N
  u : Fin b → Fin N
  w : Fin b → Fin N
  l : Fin (a - b) → Fin N
  c_ne_u : ∀ i, c ≠ u i
  c_ne_w : ∀ i, c ≠ w i
  c_ne_l : ∀ j, c ≠ l j
  u_inj : ∀ i₁ i₂, u i₁ = u i₂ → i₁ = i₂
  w_inj : ∀ i₁ i₂, w i₁ = w i₂ → i₁ = i₂
  l_inj : ∀ j₁ j₂, l j₁ = l j₂ → j₁ = j₂
  u_ne_w : ∀ i₁ i₂, u i₁ ≠ w i₂
  u_ne_l : ∀ i j, u i ≠ l j
  w_ne_l : ∀ i j, w i ≠ l j

/-- The sum of edge labels of an embedding E under a symmetric labeling f. -/
def embSum {N a b : Nat} (f : Fin N → Fin N → Nat) (E : Emb N a b) : Nat :=
  sumFin b (fun i => f E.c (E.u i) + f (E.u i) (E.w i)) +
  sumFin (a - b) (fun j => f E.c (E.l j))

def HasZeroSumCopy (N a b m : Nat) (f : Fin N → Fin N → Nat) : Prop :=
  ∃ E : Emb N a b, embSum f E % m = 0

/-- ZeroSumRamseyLower N a b m states R(T_{a,b}, Z_m) > N, i.e., >= N + 1. -/
def ZeroSumRamseyLower (N a b m : Nat) : Prop :=
  ∃ f : Fin N → Fin N → Nat, (∀ x y, f x y = f y x) ∧ ¬ HasZeroSumCopy N a b m f

def IsMonoCopy {N a b : Nat} (col : Fin N → Fin N → Bool) (color : Bool) (E : Emb N a b) : Prop :=
  (∀ i : Fin b, col E.c (E.u i) = color ∧ col (E.u i) (E.w i) = color) ∧
  (∀ j : Fin (a - b), col E.c (E.l j) = color)

def HasMonoCopy (N a b : Nat) (col : Fin N → Fin N → Bool) : Prop :=
  ∃ color : Bool, ∃ E : Emb N a b, IsMonoCopy col color E

/-- Ramsey2Upper N a b states R(T_{a,b}, 2) <= N. -/
def Ramsey2Upper (N a b : Nat) : Prop :=
  ∀ col : Fin N → Fin N → Bool, (∀ x y, col x y = col y x) → HasMonoCopy N a b col

/-- Ramsey2Lower N a b states R(T_{a,b}, 2) > N, i.e., >= N + 1. -/
def Ramsey2Lower (N a b : Nat) : Prop :=
  ∃ col : Fin N → Fin N → Bool, (∀ x y, col x y = col y x) ∧ ¬ HasMonoCopy N a b col

/-- Packing all a + b + 1 vertices of an Emb into an injective map Fin (a + b + 1) -> Fin N. -/
def Emb.toInj {N a b : Nat} (hab : b ≤ a) (E : Emb N a b) : Fin (a + b + 1) → Fin N :=
  fun idx =>
    if h0 : idx.val = 0 then E.c
    else if h1 : idx.val ≤ b then E.u ⟨idx.val - 1, by omega⟩
    else if h2 : idx.val ≤ 2 * b then E.w ⟨idx.val - b - 1, by omega⟩
    else E.l ⟨idx.val - 2 * b - 1, by omega⟩

theorem Emb.toInj_injective {N a b : Nat} (hab : b ≤ a) (E : Emb N a b) :
    ∀ x y, E.toInj hab x = E.toInj hab y → x = y := by
  intro x y hxy
  apply Fin.ext
  unfold Emb.toInj at hxy
  split at hxy
  · split at hxy
    · omega
    · split at hxy
      · exact False.elim (E.c_ne_u _ hxy)
      · split at hxy
        · exact False.elim (E.c_ne_w _ hxy)
        · exact False.elim (E.c_ne_l _ hxy)
  · split at hxy
    · split at hxy
      · exact False.elim (E.c_ne_u _ hxy.symm)
      · split at hxy
        · have := E.u_inj _ _ hxy
          have hv := congrArg Fin.val this
          dsimp at hv
          omega
        · split at hxy
          · exact False.elim (E.u_ne_w _ _ hxy)
          · exact False.elim (E.u_ne_l _ _ hxy)
    · split at hxy
      · split at hxy
        · exact False.elim (E.c_ne_w _ hxy.symm)
        · split at hxy
          · exact False.elim (E.u_ne_w _ _ hxy.symm)
          · split at hxy
            · have := E.w_inj _ _ hxy
              have hv := congrArg Fin.val this
              dsimp at hv
              omega
            · exact False.elim (E.w_ne_l _ _ hxy)
      · split at hxy
        · exact False.elim (E.c_ne_l _ hxy.symm)
        · split at hxy
          · exact False.elim (E.u_ne_l _ _ hxy.symm)
          · split at hxy
            · exact False.elim (E.w_ne_l _ _ hxy.symm)
            · have := E.l_inj _ _ hxy
              have hv := congrArg Fin.val this
              dsimp at hv
              omega

/-- Counting vertices of E in any subset P : Fin N -> Bool via its four components. -/
theorem Emb.count_in_pred {N a b : Nat} (hab : b ≤ a) (E : Emb N a b) (P : Fin N → Bool) :
    (if P E.c then 1 else 0) +
    countPred b (fun i => P (E.u i)) +
    countPred b (fun i => P (E.w i)) +
    countPred (a - b) (fun j => P (E.l j)) ≤ countPred N P := by
  have hinj := countPred_inj_le (E.toInj hab) (E.toInj_injective hab) P
  suffices h : countPred (a + b + 1) (fun idx => P (E.toInj hab idx)) =
      (if P E.c then 1 else 0) +
      countPred b (fun i => P (E.u i)) +
      countPred b (fun i => P (E.w i)) +
      countPred (a - b) (fun j => P (E.l j)) by
    omega
  -- Split sumFin (a + b + 1) into 1 + b + b + (a - b)
  have hsplit : ∀ (m n : Nat) (g : Fin (m + n) → Nat),
      sumFin (m + n) g =
      sumFin m (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      sumFin n (fun j => g ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
    intro m n
    induction n with
    | zero =>
      intro g
      simp [sumFin]
    | succ n ih =>
      intro g
      change sumFin ((m + n) + 1) g = _
      simp only [sumFin]
      rw [ih (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
      dsimp only
      omega
  unfold countPred
  have hlen : a + b + 1 = ((1 + b) + b) + (a - b) := by omega
  have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (g₁ : Fin n₁ → Nat) (g₂ : Fin n₂ → Nat),
      (∀ (i : Nat) (h₁ : i < n₁) (h₂ : i < n₂), g₁ ⟨i, h₁⟩ = g₂ ⟨i, h₂⟩) →
      sumFin n₁ g₁ = sumFin n₂ g₂ := by
    intro n₁ n₂ heq
    subst heq
    intro g₁ g₂ h
    apply sumFin_congr
    intro i
    exact h i.val i.isLt i.isLt
  rw [hcast (a + b + 1) (((1 + b) + b) + (a - b)) hlen
      (fun idx => if P (E.toInj hab idx) then 1 else 0)
      (fun idx => if P (E.toInj hab ⟨idx.val, by omega⟩) then 1 else 0)
      (fun i _ _ => rfl)]
  rw [hsplit ((1 + b) + b) (a - b)]
  rw [hsplit (1 + b) b]
  rw [hsplit 1 b]
  have h0 : sumFin 1 (fun i => if P (E.toInj hab ⟨i.val, by omega⟩) then 1 else 0) =
      (if P E.c then 1 else 0) := by
    simp [sumFin, Emb.toInj]
  have h1 : sumFin b (fun i => if P (E.toInj hab ⟨1 + i.val, by omega⟩) then 1 else 0) =
      sumFin b (fun i => if P (E.u i) then 1 else 0) := by
    apply sumFin_congr
    intro i
    have hle : 1 + i.val ≤ b := by omega
    simp [Emb.toInj, hle]
  have h2 : sumFin b (fun i => if P (E.toInj hab ⟨1 + b + i.val, by omega⟩) then 1 else 0) =
      sumFin b (fun i => if P (E.w i) then 1 else 0) := by
    apply sumFin_congr
    intro i
    have hnle1 : ¬(1 + b + i.val ≤ b) := by omega
    have hle2 : 1 + b + i.val ≤ 2 * b := by omega
    have hsub : 1 + b + i.val - b - 1 = i.val := by omega
    simp [Emb.toInj, hnle1, hle2, hsub]
  have h3 : sumFin (a - b) (fun j => if P (E.toInj hab ⟨1 + b + b + j.val, by omega⟩) then 1 else 0) =
      sumFin (a - b) (fun j => if P (E.l j) then 1 else 0) := by
    apply sumFin_congr
    intro j
    have hnle1 : ¬(1 + b + b + j.val ≤ b) := by omega
    have hnle2 : ¬(1 + b + b + j.val ≤ 2 * b) := by omega
    have hsub : 1 + b + b + j.val - 2 * b - 1 = j.val := by omega
    simp [Emb.toInj, hnle1, hnle2, hsub]
  rw [h0, h1, h2, h3]

/-! ## Section 3: Multi-Apex Zero-Sum Lower Bound (NEW) -/

/-- Partition of Fin (2*a - 2 + k) into:
    - P: [0, a - 1)             (size a - 1)
    - Q: [a - 1, 2*a - 2)       (size a - 1)
    - Z: [2*a - 2, 2*a - 2 + k) (size k) -/
def isP (a : Nat) {N : Nat} (x : Fin N) : Bool := decide (x.val < a - 1)
def isQ (a : Nat) {N : Nat} (x : Fin N) : Bool := decide (a - 1 ≤ x.val ∧ x.val < 2 * a - 2)
def isZ (a : Nat) {N : Nat} (x : Fin N) : Bool := decide (2 * a - 2 ≤ x.val)

/-- Edge labeling on K_{2*a - 2 + k} over Z_{a+b}:
    - 1 on every edge incident to Z (i.e., E(Z, P ∪ Q) ∪ E(Z, Z))
    - a + b - 1 on E(P, Q)
    - 0 on E(P, P) and E(Q, Q). -/
def multiApexLabel (a b k : Nat) (x y : Fin (2 * a - 2 + k)) : Nat :=
  let m := a + b
  if isZ a x || isZ a y then 1
  else if (isP a x && isQ a y) || (isQ a x && isP a y) then m - 1
  else 0

theorem multiApexLabel_symm (a b k : Nat) (x y : Fin (2 * a - 2 + k)) :
    multiApexLabel a b k x y = multiApexLabel a b k y x := by
  unfold multiApexLabel
  cases isZ a x <;> cases isZ a y <;> cases isP a x <;> cases isP a y <;>
    cases isQ a x <;> cases isQ a y <;> rfl

theorem countPred_isP (a k : Nat) (ha : a ≥ 1) :
    countPred (2 * a - 2 + k) (isP a) = a - 1 := by
  have hgen : ∀ (n t : Nat), t ≤ n →
      countPred n (fun x : Fin n => decide (x.val < t)) = t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : t = 0 := by omega
      subst this
      simp [countPred, sumFin]
    | succ n ih =>
      intro t ht
      unfold countPred
      simp only [sumFin]
      by_cases htn : t ≤ n
      · have h1 := ih t htn
        unfold countPred at h1
        rw [h1]
        have hnot : ¬(n < t) := by omega
        simp [hnot]
      · have heq : t = n + 1 := by omega
        subst heq
        have h1 : sumFin n (fun i : Fin n => if decide (i.val < n + 1) then 1 else 0) =
                  sumFin n (fun _ => 1) := by
          apply sumFin_congr
          intro i
          have : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
          simp [this]
        rw [h1, sumFin_const, Nat.mul_one]
        simp
  exact hgen (2 * a - 2 + k) (a - 1) (by omega)

theorem countPred_isQ (a k : Nat) (ha : a ≥ 1) :
    countPred (2 * a - 2 + k) (isQ a) = a - 1 := by
  have hgen : ∀ (n lo hi : Nat), lo ≤ hi → hi ≤ n →
      countPred n (fun x : Fin n => decide (lo ≤ x.val ∧ x.val < hi)) = hi - lo := by
    intro n
    induction n with
    | zero =>
      intro lo hi _ h2
      have : hi = 0 := by omega
      have : lo = 0 := by omega
      simp [countPred, sumFin, *]
    | succ n ih =>
      intro lo hi h1 h2
      unfold countPred
      simp only [sumFin]
      by_cases hhin : hi ≤ n
      · have hr := ih lo hi h1 hhin
        unfold countPred at hr
        rw [hr]
        have hnot : ¬(lo ≤ n ∧ n < hi) := by omega
        simp [hnot]
      · have heq : hi = n + 1 := by omega
        subst heq
        by_cases hlon : lo ≤ n
        · have hsub : sumFin n (fun i : Fin n => if decide (lo ≤ i.val ∧ i.val < n + 1) then 1 else 0) =
                      countPred n (fun i : Fin n => decide (lo ≤ i.val ∧ i.val < n)) := by
            unfold countPred
            apply sumFin_congr
            intro i
            have hi1 : i.val < n := i.isLt
            have hi2 : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
            simp [hi1, hi2]
          rw [hsub, ih lo n hlon (Nat.le_refl n)]
          have hyes : lo ≤ n ∧ n < n + 1 := ⟨hlon, Nat.lt_succ_self n⟩
          simp [hyes]
          omega
        · have hlo : lo = n + 1 := by omega
          subst hlo
          have hsub : sumFin n (fun i : Fin n => if decide (n + 1 ≤ i.val ∧ i.val < n + 1) then 1 else 0) = 0 := by
            have h0 : sumFin n (fun i : Fin n => if decide (n + 1 ≤ i.val ∧ i.val < n + 1) then 1 else 0) =
                      sumFin n (fun _ => 0) := by
              apply sumFin_congr
              intro i
              have : ¬(n + 1 ≤ i.val) := by omega
              simp [this]
            rw [h0, sumFin_const, Nat.mul_zero]
          rw [hsub]
          simp
  have h := hgen (2 * a - 2 + k) (a - 1) (2 * a - 2) (by omega) (by omega)
  have hsub : 2 * a - 2 - (a - 1) = a - 1 := by omega
  rw [hsub] at h
  exact h

theorem countPred_isZ (a k : Nat) :
    countPred (2 * a - 2 + k) (isZ a) = k := by
  have h1 := countPred_add_compl (2 * a - 2 + k) (isZ a)
  have hcompl : countPred (2 * a - 2 + k) (fun x => !isZ a x) = 2 * a - 2 := by
    have hgen : ∀ (n t : Nat), t ≤ n →
        countPred n (fun x : Fin n => decide (x.val < t)) = t := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have : t = 0 := by omega
        subst this
        simp [countPred, sumFin]
      | succ n ih =>
        intro t ht
        unfold countPred
        simp only [sumFin]
        by_cases htn : t ≤ n
        · have hr := ih t htn
          unfold countPred at hr
          rw [hr]
          have hnot : ¬(n < t) := by omega
          simp [hnot]
        · have heq : t = n + 1 := by omega
          subst heq
          have hr : sumFin n (fun i : Fin n => if decide (i.val < n + 1) then 1 else 0) =
                    sumFin n (fun _ => 1) := by
            apply sumFin_congr
            intro i
            have : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
            simp [this]
          rw [hr, sumFin_const, Nat.mul_one]
          simp
    have hcongr : countPred (2 * a - 2 + k) (fun x => !isZ a x) =
        countPred (2 * a - 2 + k) (fun x => decide (x.val < 2 * a - 2)) := by
      unfold countPred
      apply sumFin_congr
      intro x
      unfold isZ
      by_cases hx : 2 * a - 2 ≤ x.val
      · have hnot : ¬(x.val < 2 * a - 2) := by omega
        simp [hx, hnot]
      · have hlt : x.val < 2 * a - 2 := by omega
        simp [hx, hlt]
    rw [hcongr]
    exact hgen (2 * a - 2 + k) (2 * a - 2) (by omega)
  omega

/-- Indicator for an edge of label 1 (incident to Z). -/
def isE1 (a : Nat) {N : Nat} (x y : Fin N) : Nat :=
  if isZ a x || isZ a y then 1 else 0

/-- Indicator for an edge of label m - 1 (between P and Q). -/
def isR0 (a : Nat) {N : Nat} (x y : Fin N) : Nat :=
  if (isP a x && isQ a y) || (isQ a x && isP a y) then 1 else 0

theorem isZ_not_isP {a N : Nat} (x : Fin N) (hz : isZ a x = true) : isP a x = false := by
  unfold isZ isP at *
  have : 2 * a - 2 ≤ x.val := by simpa using hz
  apply decide_eq_false
  omega

theorem isZ_not_isQ {a N : Nat} (x : Fin N) (hz : isZ a x = true) : isQ a x = false := by
  unfold isZ isQ at *
  have : 2 * a - 2 ≤ x.val := by simpa using hz
  apply decide_eq_false
  omega

theorem isP_not_isQ {a N : Nat} (x : Fin N) (hp : isP a x = true) : isQ a x = false := by
  unfold isP isQ at *
  have : x.val < a - 1 := by simpa using hp
  apply decide_eq_false
  omega

theorem isQ_not_isP {a N : Nat} (x : Fin N) (hq : isQ a x = true) : isP a x = false := by
  unfold isP isQ at *
  have : a - 1 ≤ x.val ∧ x.val < 2 * a - 2 := by simpa using hq
  apply decide_eq_false
  omega

theorem label_decomp (a b k : Nat) (x y : Fin (2 * a - 2 + k)) :
    multiApexLabel a b k x y = isE1 a x y + (a + b - 1) * isR0 a x y := by
  unfold multiApexLabel isE1 isR0
  cases hzx : isZ a x <;> cases hzy : isZ a y
  · cases hpx : isP a x <;> cases hpy : isP a y <;> cases hqx : isQ a x <;> cases hqy : isQ a y <;> simp
  · rw [isZ_not_isP y hzy, isZ_not_isQ y hzy]; simp
  · rw [isZ_not_isP x hzx, isZ_not_isQ x hzx]; simp
  · rw [isZ_not_isP x hzx, isZ_not_isQ x hzx]; simp

theorem embSum_decomp (a b k : Nat) (E : Emb (2 * a - 2 + k) a b) :
    let e1 := sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
              sumFin (a - b) (fun j => isE1 a E.c (E.l j))
    let r0 := sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) +
              sumFin (a - b) (fun j => isR0 a E.c (E.l j))
    embSum (multiApexLabel a b k) E = e1 + (a + b - 1) * r0 := by
  dsimp only
  unfold embSum
  have h1 : sumFin b (fun i => multiApexLabel a b k E.c (E.u i) + multiApexLabel a b k (E.u i) (E.w i)) =
      sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
      (a + b - 1) * sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) := by
    have hcon : sumFin b (fun i => multiApexLabel a b k E.c (E.u i) + multiApexLabel a b k (E.u i) (E.w i)) =
        sumFin b (fun i => (isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
                           (a + b - 1) * (isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i))) := by
      apply sumFin_congr
      intro i
      rw [label_decomp, label_decomp, Nat.mul_add]
      omega
    rw [hcon, sumFin_add, sumFin_mul_const]
  have h2 : sumFin (a - b) (fun j => multiApexLabel a b k E.c (E.l j)) =
      sumFin (a - b) (fun j => isE1 a E.c (E.l j)) +
      (a + b - 1) * sumFin (a - b) (fun j => isR0 a E.c (E.l j)) := by
    have hcon : sumFin (a - b) (fun j => multiApexLabel a b k E.c (E.l j)) =
        sumFin (a - b) (fun j => isE1 a E.c (E.l j) + (a + b - 1) * isR0 a E.c (E.l j)) := by
      apply sumFin_congr
      intro j
      exact label_decomp a b k E.c (E.l j)
    rw [hcon, sumFin_add, sumFin_mul_const]
  rw [h1, h2, Nat.mul_add]
  omega

theorem isE1_add_isR0_le_one (a : Nat) {N : Nat} (x y : Fin N) :
    isE1 a x y + isR0 a x y ≤ 1 := by
  unfold isE1 isR0
  cases hzx : isZ a x <;> cases hzy : isZ a y
  · cases isP a x <;> cases isP a y <;> cases isQ a x <;> cases isQ a y <;> decide
  · rw [isZ_not_isP y hzy, isZ_not_isQ y hzy]; simp
  · rw [isZ_not_isP x hzx, isZ_not_isQ x hzx]; simp
  · rw [isZ_not_isP x hzx, isZ_not_isQ x hzx]; simp

/-- Key modular arithmetic lemma: if e1 + r0 <= m and (e1 + (m-1)*r0) % m = 0,
    then either (e1 = r0), or (e1 = 0 ∧ r0 = m), or (e1 = m ∧ r0 = 0). -/
theorem mod_zero_cases (m e1 r0 : Nat) (hm : m ≥ 1) (hsum : e1 + r0 ≤ m)
    (hmod : (e1 + (m - 1) * r0) % m = 0) :
    e1 = r0 ∨ (e1 = 0 ∧ r0 = m) ∨ (e1 = m ∧ r0 = 0) := by
  have h1 : e1 + (m - 1) * r0 + r0 = e1 + m * r0 := by
    have : (m - 1) * r0 + r0 = m * r0 := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]
    omega
  have hdiv : m ∣ (e1 + (m - 1) * r0) := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := hdiv
  by_cases hle : r0 ≤ e1
  · have hdiff : (e1 - r0) + m * r0 = m * q := by omega
    have hrq : r0 ≤ q := by
      by_cases h : r0 ≤ q
      · exact h
      · have h1' : q + 1 ≤ r0 := by omega
        have h2' : m * (q + 1) ≤ m * r0 := Nat.mul_le_mul_left m h1'
        rw [Nat.mul_succ] at h2'
        omega
    have hdvd : m ∣ (e1 - r0) := by
      refine ⟨q - r0, ?_⟩
      rw [Nat.mul_sub]
      omega
    obtain ⟨t, ht⟩ := hdvd
    cases t with
    | zero =>
      left; omega
    | succ t' =>
      have : m ≤ e1 - r0 := by
        rw [ht, Nat.mul_succ]
        omega
      right; right; omega
  · have hdiff : (r0 - e1) + m * q = m * r0 := by omega
    have hqr : q ≤ r0 := by
      by_cases h : q ≤ r0
      · exact h
      · have h1' : r0 + 1 ≤ q := by omega
        have h2' : m * (r0 + 1) ≤ m * q := Nat.mul_le_mul_left m h1'
        rw [Nat.mul_succ] at h2'
        omega
    have hdvd : m ∣ (r0 - e1) := by
      refine ⟨r0 - q, ?_⟩
      rw [Nat.mul_sub]
      omega
    obtain ⟨t, ht⟩ := hdvd
    cases t with
    | zero =>
      left; omega
    | succ t' =>
      have : m ≤ r0 - e1 := by
        rw [ht, Nat.mul_succ]
        omega
      right; left; omega

/-- Helper: if a sum of terms each <= 1 equals n, then every term equals 1. -/
theorem sumFin_eq_len_imp {n : Nat} (f : Fin n → Nat) (hle : ∀ i, f i ≤ 1)
    (heq : sumFin n f = n) : ∀ i, f i = 1 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at heq
    have hrest : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ n := by
      have := sumFin_le_sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun _ => 1)
        (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [sumFin_const, Nat.mul_one] at this
      exact this
    have hlast := hle ⟨n, Nat.lt_succ_self n⟩
    have hrest_eq : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = n := by omega
    have hlast_eq : f ⟨n, Nat.lt_succ_self n⟩ = 1 := by omega
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
               (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hrest_eq ⟨i.val, hi⟩
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
      rw [this]
      exact hlast_eq

/-- Helper: if a sum of terms each <= 2 equals 2*n, then every term equals 2. -/
theorem sumFin_eq_two_len_imp {n : Nat} (f : Fin n → Nat) (hle : ∀ i, f i ≤ 2)
    (heq : sumFin n f = 2 * n) : ∀ i, f i = 2 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at heq
    have hrest : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ 2 * n := by
      have := sumFin_le_sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun _ => 2)
        (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [sumFin_const] at this
      omega
    have hlast := hle ⟨n, Nat.lt_succ_self n⟩
    have hrest_eq : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 2 * n := by omega
    have hlast_eq : f ⟨n, Nat.lt_succ_self n⟩ = 2 := by omega
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
               (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hrest_eq ⟨i.val, hi⟩
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
      rw [this]
      exact hlast_eq

/-- Helper: if a sum of Nat terms is 0, then every term is 0. -/
theorem sumFin_eq_zero_imp {n : Nat} (f : Fin n → Nat) (heq : sumFin n f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at heq
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (by omega) ⟨i.val, hi⟩
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
      rw [this]; omega

theorem part_trichotomy {a N : Nat} (x : Fin N) :
    (isP a x = true ∧ isQ a x = false ∧ isZ a x = false) ∨
    (isP a x = false ∧ isQ a x = true ∧ isZ a x = false) ∨
    (isP a x = false ∧ isQ a x = false ∧ isZ a x = true) := by
  unfold isP isQ isZ
  by_cases h1 : x.val < a - 1
  · left
    refine ⟨by simp [h1], ?_, ?_⟩
    · apply decide_eq_false; omega
    · apply decide_eq_false; omega
  · by_cases h2 : x.val < 2 * a - 2
    · right; left
      refine ⟨by apply decide_eq_false; omega, ?_, ?_⟩
      · apply decide_eq_true; omega
      · apply decide_eq_false; omega
    · right; right
      refine ⟨by apply decide_eq_false; omega, ?_, ?_⟩
      · apply decide_eq_false; omega
      · apply decide_eq_true; omega

/-- Core arm-by-arm inequality when center c is in P (or symmetrically Q). -/
theorem arm_bound_P {a N : Nat} (c u w : Fin N) (hc : isP a c = true) :
    ((if !isP a u then 1 else 0) + (if !isP a w then 1 else 0) ≤
      2 * ((if isZ a u then 1 else 0) + (if isZ a w then 1 else 0)) +
      2 * (isR0 a c u + isR0 a u w)) ∧
    (isE1 a c u + isE1 a u w ≤
      2 * ((if isZ a u then 1 else 0) + (if isZ a w then 1 else 0))) := by
  have hcq : isQ a c = false := isP_not_isQ c hc
  have hcz : isZ a c = false := by
    rcases part_trichotomy (a := a) c with ⟨_, _, hz⟩ | ⟨hp, _, _⟩ | ⟨hp, _, _⟩
    · exact hz
    · rw [hc] at hp; cases hp
    · rw [hc] at hp; cases hp
  unfold isR0 isE1
  rcases part_trichotomy (a := a) u with ⟨hup, huq, huz⟩ | ⟨hup, huq, huz⟩ | ⟨hup, huq, huz⟩ <;>
  rcases part_trichotomy (a := a) w with ⟨hwp, hwq, hwz⟩ | ⟨hwp, hwq, hwz⟩ | ⟨hwp, hwq, hwz⟩ <;>
  simp [hc, hcq, hcz, hup, huq, huz, hwp, hwq, hwz]

theorem arm_bound_Q {a N : Nat} (c u w : Fin N) (hc : isQ a c = true) :
    ((if !isQ a u then 1 else 0) + (if !isQ a w then 1 else 0) ≤
      2 * ((if isZ a u then 1 else 0) + (if isZ a w then 1 else 0)) +
      2 * (isR0 a c u + isR0 a u w)) ∧
    (isE1 a c u + isE1 a u w ≤
      2 * ((if isZ a u then 1 else 0) + (if isZ a w then 1 else 0))) := by
  have hcp : isP a c = false := isQ_not_isP c hc
  have hcz : isZ a c = false := by
    rcases part_trichotomy (a := a) c with ⟨_, hq, _⟩ | ⟨_, _, hz⟩ | ⟨_, hq, _⟩
    · rw [hc] at hq; cases hq
    · exact hz
    · rw [hc] at hq; cases hq
  unfold isR0 isE1
  rcases part_trichotomy (a := a) u with ⟨hup, huq, huz⟩ | ⟨hup, huq, huz⟩ | ⟨hup, huq, huz⟩ <;>
  rcases part_trichotomy (a := a) w with ⟨hwp, hwq, hwz⟩ | ⟨hwp, hwq, hwz⟩ | ⟨hwp, hwq, hwz⟩ <;>
  simp [hc, hcp, hcz, hup, huq, huz, hwp, hwq, hwz]

theorem leaf_bound_P {a N : Nat} (c l : Fin N) (hc : isP a c = true) :
    ((if !isP a l then 1 else 0) ≤
      2 * (if isZ a l then 1 else 0) + 2 * isR0 a c l) ∧
    (isE1 a c l ≤ 2 * (if isZ a l then 1 else 0)) := by
  have hcq : isQ a c = false := isP_not_isQ c hc
  have hcz : isZ a c = false := by
    rcases part_trichotomy (a := a) c with ⟨_, _, hz⟩ | ⟨hp, _, _⟩ | ⟨hp, _, _⟩
    · exact hz
    · rw [hc] at hp; cases hp
    · rw [hc] at hp; cases hp
  unfold isR0 isE1
  rcases part_trichotomy (a := a) l with ⟨hlp, hlq, hlz⟩ | ⟨hlp, hlq, hlz⟩ | ⟨hlp, hlq, hlz⟩ <;>
  simp [hc, hcq, hcz, hlp, hlq, hlz]

theorem leaf_bound_Q {a N : Nat} (c l : Fin N) (hc : isQ a c = true) :
    ((if !isQ a l then 1 else 0) ≤
      2 * (if isZ a l then 1 else 0) + 2 * isR0 a c l) ∧
    (isE1 a c l ≤ 2 * (if isZ a l then 1 else 0)) := by
  have hcp : isP a c = false := isQ_not_isP c hc
  have hcz : isZ a c = false := by
    rcases part_trichotomy (a := a) c with ⟨_, hq, _⟩ | ⟨_, _, hz⟩ | ⟨_, hq, _⟩
    · rw [hc] at hq; cases hq
    · exact hz
    · rw [hc] at hq; cases hq
  unfold isR0 isE1
  rcases part_trichotomy (a := a) l with ⟨hlp, hlq, hlz⟩ | ⟨hlp, hlq, hlz⟩ | ⟨hlp, hlq, hlz⟩ <;>
  simp [hc, hcp, hcz, hlp, hlq, hlz]

/-- Theorem 1 (Multi-Apex Zero-Sum Lower Bound):
    For all b >= 5, a > b, and k with 6*k <= b + 1,
    R(T_{a,b}, Z_{a+b}) >= 2*a - 1 + k. -/
theorem zeroSum_lower_bound (a b k : Nat)
    (hb : b ≥ 5) (hab : a > b) (hk : 6 * k ≤ b + 1) :
    ZeroSumRamseyLower (2 * a - 2 + k) a b (a + b) := by
  refine ⟨multiApexLabel a b k, multiApexLabel_symm a b k, ?_⟩
  intro ⟨E, hzero⟩
  have ha1 : a ≥ 1 := by omega
  have hba : b ≤ a := by omega
  let N := 2 * a - 2 + k
  let e1 := sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
            sumFin (a - b) (fun j => isE1 a E.c (E.l j))
  let r0 := sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) +
            sumFin (a - b) (fun j => isR0 a E.c (E.l j))
  have hdecomp := embSum_decomp a b k E
  dsimp only at hdecomp
  rw [hdecomp] at hzero
  have hsum_le : e1 + r0 ≤ a + b := by
    have h1 : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
              sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) ≤ 2 * b := by
      rw [← sumFin_add]
      have := sumFin_le_sumFin b
        (fun i => (isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) +
                  (isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)))
        (fun _ => 2)
        (fun i => by
          have ha' := isE1_add_isR0_le_one a E.c (E.u i)
          have hb' := isE1_add_isR0_le_one a (E.u i) (E.w i)
          omega)
      rw [sumFin_const] at this
      omega
    have h2 : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) +
              sumFin (a - b) (fun j => isR0 a E.c (E.l j)) ≤ a - b := by
      rw [← sumFin_add]
      have := sumFin_le_sumFin (a - b)
        (fun j => isE1 a E.c (E.l j) + isR0 a E.c (E.l j))
        (fun _ => 1)
        (fun j => isE1_add_isR0_le_one a E.c (E.l j))
      rw [sumFin_const, Nat.mul_one] at this
      exact this
    omega
  have hcases := mod_zero_cases (a + b) e1 r0 (by omega) hsum_le hzero
  have hcntP := E.count_in_pred hba (isP a)
  have hcntQ := E.count_in_pred hba (isQ a)
  have hcntZ := E.count_in_pred hba (isZ a)
  rw [countPred_isP a k ha1] at hcntP
  rw [countPred_isQ a k ha1] at hcntQ
  rw [countPred_isZ a k] at hcntZ
  rcases hcases with heq | ⟨he1_0, hr0_m⟩ | ⟨he1_m, hr0_0⟩
  · -- Case 1: e1 = r0
    by_cases hcz : isZ a E.c = true
    · -- Subcase 1a: c in Z.
      -- Then every edge incident to c has label 1, so e1 >= a,
      -- while every edge of E(P, Q) must be an outer edge (u_i, w_i), so r0 <= b.
      have hr0_le_b : r0 ≤ b := by
        have h1 : sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) ≤ b := by
          have := sumFin_le_sumFin b
            (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i))
            (fun _ => 1)
            (fun i => by
              have h0 : isR0 a E.c (E.u i) = 0 := by
                unfold isR0
                rw [isZ_not_isP E.c hcz, isZ_not_isQ E.c hcz]
                simp
              have hle := isE1_add_isR0_le_one a (E.u i) (E.w i)
              omega)
          rw [sumFin_const, Nat.mul_one] at this
          exact this
        have h2 : sumFin (a - b) (fun j => isR0 a E.c (E.l j)) = 0 := by
          have := sumFin_congr (a - b) (fun j => isR0 a E.c (E.l j)) (fun _ => 0) (fun j => by
            unfold isR0
            rw [isZ_not_isP E.c hcz, isZ_not_isQ E.c hcz]
            simp)
          rw [this, sumFin_const, Nat.mul_zero]
        omega
      have he1_ge : e1 ≥ a := by
        have h1 : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) ≥ b := by
          have := sumFin_le_sumFin b (fun _ => 1)
            (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i))
            (fun i => by unfold isE1; simp [hcz])
          rw [sumFin_const, Nat.mul_one] at this
          exact this
        have h2 : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) ≥ a - b := by
          have := sumFin_le_sumFin (a - b) (fun _ => 1)
            (fun j => isE1 a E.c (E.l j))
            (fun j => by unfold isE1; simp [hcz])
          rw [sumFin_const, Nat.mul_one] at this
          exact this
        omega
      omega
    · -- Subcase 1b: c not in Z, so either c in P or c in Q.
      have hcpq : isP a E.c = true ∨ isQ a E.c = true := by
        unfold isP isQ isZ at *
        have : ¬(2 * a - 2 ≤ E.c.val) := by simpa using hcz
        by_cases hp : E.c.val < a - 1
        · left; simp [hp]
        · right; simp; omega
      have hZ_sum : countPred b (fun i => isZ a (E.u i)) +
          countPred b (fun i => isZ a (E.w i)) +
          countPred (a - b) (fun j => isZ a (E.l j)) ≤ k := by
        have hczf : isZ a E.c = false := by
          cases h : isZ a E.c
          · rfl
          · exact False.elim (hcz h)
        simp [hczf] at hcntZ
        omega
      rcases hcpq with hcp | hcq
      · -- c in P
        have hnotP_sub : countPred b (fun i => !isP a (E.u i)) +
            countPred b (fun i => !isP a (E.w i)) ≤
            2 * (countPred b (fun i => isZ a (E.u i)) + countPred b (fun i => isZ a (E.w i))) +
            2 * sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) := by
          unfold countPred
          rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_const, ← sumFin_mul_const, ← sumFin_add]
          apply sumFin_le_sumFin
          intro i
          exact (arm_bound_P E.c (E.u i) (E.w i) hcp).1
        have hnotP_leaf : countPred (a - b) (fun j => !isP a (E.l j)) ≤
            2 * countPred (a - b) (fun j => isZ a (E.l j)) +
            2 * sumFin (a - b) (fun j => isR0 a E.c (E.l j)) := by
          unfold countPred
          rw [← sumFin_mul_const, ← sumFin_mul_const, ← sumFin_add]
          apply sumFin_le_sumFin
          intro j
          exact (leaf_bound_P E.c (E.l j) hcp).1
        have he1_sub : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) ≤
            2 * (countPred b (fun i => isZ a (E.u i)) + countPred b (fun i => isZ a (E.w i))) := by
          unfold countPred
          rw [← sumFin_add, ← sumFin_mul_const]
          apply sumFin_le_sumFin
          intro i
          exact (arm_bound_P E.c (E.u i) (E.w i) hcp).2
        have he1_leaf : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) ≤
            2 * countPred (a - b) (fun j => isZ a (E.l j)) := by
          unfold countPred
          rw [← sumFin_mul_const]
          apply sumFin_le_sumFin
          intro j
          exact (leaf_bound_P E.c (E.l j) hcp).2
        have hc1 := countPred_add_compl b (fun i => isP a (E.u i))
        have hc2 := countPred_add_compl b (fun i => isP a (E.w i))
        have hc3 := countPred_add_compl (a - b) (fun j => isP a (E.l j))
        simp [hcp] at hcntP
        omega
      · -- c in Q (symmetric)
        have hnotQ_sub : countPred b (fun i => !isQ a (E.u i)) +
            countPred b (fun i => !isQ a (E.w i)) ≤
            2 * (countPred b (fun i => isZ a (E.u i)) + countPred b (fun i => isZ a (E.w i))) +
            2 * sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) := by
          unfold countPred
          rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_const, ← sumFin_mul_const, ← sumFin_add]
          apply sumFin_le_sumFin
          intro i
          exact (arm_bound_Q E.c (E.u i) (E.w i) hcq).1
        have hnotQ_leaf : countPred (a - b) (fun j => !isQ a (E.l j)) ≤
            2 * countPred (a - b) (fun j => isZ a (E.l j)) +
            2 * sumFin (a - b) (fun j => isR0 a E.c (E.l j)) := by
          unfold countPred
          rw [← sumFin_mul_const, ← sumFin_mul_const, ← sumFin_add]
          apply sumFin_le_sumFin
          intro j
          exact (leaf_bound_Q E.c (E.l j) hcq).1
        have he1_sub : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) ≤
            2 * (countPred b (fun i => isZ a (E.u i)) + countPred b (fun i => isZ a (E.w i))) := by
          unfold countPred
          rw [← sumFin_add, ← sumFin_mul_const]
          apply sumFin_le_sumFin
          intro i
          exact (arm_bound_Q E.c (E.u i) (E.w i) hcq).2
        have he1_leaf : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) ≤
            2 * countPred (a - b) (fun j => isZ a (E.l j)) := by
          unfold countPred
          rw [← sumFin_mul_const]
          apply sumFin_le_sumFin
          intro j
          exact (leaf_bound_Q E.c (E.l j) hcq).2
        have hc1 := countPred_add_compl b (fun i => isQ a (E.u i))
        have hc2 := countPred_add_compl b (fun i => isQ a (E.w i))
        have hc3 := countPred_add_compl (a - b) (fun j => isQ a (E.l j))
        simp [hcq] at hcntQ
        omega
  · -- Case 2: e1 = 0 and r0 = a + b.
    -- Then every edge is in E(P, Q), so all a neighbors of c lie in the opposite part of c,
    -- giving a vertices in P or Q, contradicting |P| = |Q| = a - 1.
    have hr0_sub_le : sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) ≤ 2 * b := by
      have := sumFin_le_sumFin b
        (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i))
        (fun _ => 2)
        (fun i => by
          have := isE1_add_isR0_le_one a E.c (E.u i)
          have := isE1_add_isR0_le_one a (E.u i) (E.w i)
          omega)
      rw [sumFin_const] at this; omega
    have hr0_leaf_le : sumFin (a - b) (fun j => isR0 a E.c (E.l j)) ≤ a - b := by
      have := sumFin_le_sumFin (a - b)
        (fun j => isR0 a E.c (E.l j))
        (fun _ => 1)
        (fun j => by have := isE1_add_isR0_le_one a E.c (E.l j); omega)
      rw [sumFin_const, Nat.mul_one] at this; exact this
    have hr0_sub_eq : sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) = 2 * b := by omega
    have hr0_leaf_eq : sumFin (a - b) (fun j => isR0 a E.c (E.l j)) = a - b := by omega
    have hall_u := sumFin_eq_two_len_imp (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i))
      (fun i => by
        have := isE1_add_isR0_le_one a E.c (E.u i)
        have := isE1_add_isR0_le_one a (E.u i) (E.w i)
        omega) hr0_sub_eq
    have hall_l := sumFin_eq_len_imp (fun j => isR0 a E.c (E.l j))
      (fun j => by have := isE1_add_isR0_le_one a E.c (E.l j); omega) hr0_leaf_eq
    have h0_u : isR0 a E.c (E.u ⟨0, by omega⟩) = 1 := by
      have h2 := hall_u ⟨0, by omega⟩
      have := isE1_add_isR0_le_one a E.c (E.u ⟨0, by omega⟩)
      have := isE1_add_isR0_le_one a (E.u ⟨0, by omega⟩) (E.w ⟨0, by omega⟩)
      omega
    have hcpq : isP a E.c = true ∨ isQ a E.c = true := by
      unfold isR0 at h0_u
      cases hp : isP a E.c <;> cases hq : isQ a E.c <;> simp [hp, hq] at h0_u ⊢
    rcases hcpq with hcp | hcq
    · -- c in P => all u_i and l_j are in Q => a vertices in Q!
      have hnq : isQ a E.c = false := isP_not_isQ E.c hcp
      have huQ : countPred b (fun i => isQ a (E.u i)) = b := by
        unfold countPred
        have hcon : sumFin b (fun i => if isQ a (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
          apply sumFin_congr
          intro i
          have h2 := hall_u i
          have hle1 := isE1_add_isR0_le_one a E.c (E.u i)
          have hle2 := isE1_add_isR0_le_one a (E.u i) (E.w i)
          have h1 : isR0 a E.c (E.u i) = 1 := by omega
          unfold isR0 at h1
          cases hqu : isQ a (E.u i) <;> simp [hcp, hnq, hqu] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      have hlQ : countPred (a - b) (fun j => isQ a (E.l j)) = a - b := by
        unfold countPred
        have hcon : sumFin (a - b) (fun j => if isQ a (E.l j) then 1 else 0) =
            sumFin (a - b) (fun _ => 1) := by
          apply sumFin_congr
          intro j
          have h1 := hall_l j
          unfold isR0 at h1
          cases hql : isQ a (E.l j) <;> simp [hcp, hnq, hql] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      omega
    · -- c in Q => all u_i and l_j are in P => a vertices in P!
      have hnp : isP a E.c = false := isQ_not_isP E.c hcq
      have huP : countPred b (fun i => isP a (E.u i)) = b := by
        unfold countPred
        have hcon : sumFin b (fun i => if isP a (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
          apply sumFin_congr
          intro i
          have h2 := hall_u i
          have hle1 := isE1_add_isR0_le_one a E.c (E.u i)
          have hle2 := isE1_add_isR0_le_one a (E.u i) (E.w i)
          have h1 : isR0 a E.c (E.u i) = 1 := by omega
          unfold isR0 at h1
          cases hpu : isP a (E.u i) <;> simp [hcq, hnp, hpu] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      have hlP : countPred (a - b) (fun j => isP a (E.l j)) = a - b := by
        unfold countPred
        have hcon : sumFin (a - b) (fun j => if isP a (E.l j) then 1 else 0) =
            sumFin (a - b) (fun _ => 1) := by
          apply sumFin_congr
          intro j
          have h1 := hall_l j
          unfold isR0 at h1
          cases hpl : isP a (E.l j) <;> simp [hcq, hnp, hpl] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      omega
  · -- Case 3: e1 = a + b and r0 = 0.
    -- Then every edge is between Z and P ∪ Q, so either c ∈ Z (forcing all w_i ∈ Z, hence b + 1 <= k)
    -- or c ∉ Z (forcing all u_i, l_j ∈ Z, hence a <= k). Both contradict 6*k <= b + 1.
    have he1_sub_le : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) ≤ 2 * b := by
      have := sumFin_le_sumFin b
        (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i))
        (fun _ => 2)
        (fun i => by
          have := isE1_add_isR0_le_one a E.c (E.u i)
          have := isE1_add_isR0_le_one a (E.u i) (E.w i)
          omega)
      rw [sumFin_const] at this; omega
    have he1_leaf_le : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) ≤ a - b := by
      have := sumFin_le_sumFin (a - b)
        (fun j => isE1 a E.c (E.l j))
        (fun _ => 1)
        (fun j => by have := isE1_add_isR0_le_one a E.c (E.l j); omega)
      rw [sumFin_const, Nat.mul_one] at this; exact this
    have he1_sub_eq : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) = 2 * b := by omega
    have he1_leaf_eq : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) = a - b := by omega
    have hall_u := sumFin_eq_two_len_imp (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i))
      (fun i => by
        have := isE1_add_isR0_le_one a E.c (E.u i)
        have := isE1_add_isR0_le_one a (E.u i) (E.w i)
        omega) he1_sub_eq
    have hall_l := sumFin_eq_len_imp (fun j => isE1 a E.c (E.l j))
      (fun j => by have := isE1_add_isR0_le_one a E.c (E.l j); omega) he1_leaf_eq
    by_cases hcz : isZ a E.c = true
    · -- c in Z => for every i, isE1 (u i) (w i) = 1 => at least one of u i, w i is in Z => b + 1 <= k
      have huwZ : countPred b (fun i => isZ a (E.u i)) + countPred b (fun i => isZ a (E.w i)) ≥ b := by
        unfold countPred
        rw [← sumFin_add]
        have := sumFin_le_sumFin b (fun _ => 1)
          (fun i => (if isZ a (E.u i) then 1 else 0) + (if isZ a (E.w i) then 1 else 0))
          (fun i => by
            have h2 := hall_u i
            have hle1 := isE1_add_isR0_le_one a E.c (E.u i)
            have hle2 := isE1_add_isR0_le_one a (E.u i) (E.w i)
            have h1' : isE1 a (E.u i) (E.w i) = 1 := by omega
            unfold isE1 at h1'
            cases hzu : isZ a (E.u i) <;> cases hzw : isZ a (E.w i) <;> simp [hzu, hzw] at h1' ⊢)
        rw [sumFin_const, Nat.mul_one] at this
        exact this
      simp [hcz] at hcntZ
      omega
    · -- c not in Z => all u_i and l_j in Z => a <= k
      have hczf : isZ a E.c = false := by
        cases h : isZ a E.c
        · rfl
        · exact False.elim (hcz h)
      have huZ : countPred b (fun i => isZ a (E.u i)) = b := by
        unfold countPred
        have hcon : sumFin b (fun i => if isZ a (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
          apply sumFin_congr
          intro i
          have h2 := hall_u i
          have hle1 := isE1_add_isR0_le_one a E.c (E.u i)
          have hle2 := isE1_add_isR0_le_one a (E.u i) (E.w i)
          have h1 : isE1 a E.c (E.u i) = 1 := by omega
          unfold isE1 at h1
          cases hzu : isZ a (E.u i) <;> simp [hczf, hzu] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      have hlZ : countPred (a - b) (fun j => isZ a (E.l j)) = a - b := by
        unfold countPred
        have hcon : sumFin (a - b) (fun j => if isZ a (E.l j) then 1 else 0) =
            sumFin (a - b) (fun _ => 1) := by
          apply sumFin_congr
          intro j
          have h1 := hall_l j
          unfold isE1 at h1
          cases hzl : isZ a (E.l j) <;> simp [hczf, hzl] at h1 ⊢
        rw [hcon, sumFin_const, Nat.mul_one]
      omega

/-! ## Section 4: Sharpness of the Multi-Apex Threshold (NEW) -/

/-- Theorem 2 (Sharpness of k = floor((b+1)/6) for multiApexLabel):
    For b >= 5, k = (b + 1) / 6 + 1 (so 6*k >= b + 2), and a >= 2*b + 1,
    multiApexLabel a b k on 2*a - 2 + k vertices DOES contain a zero-sum copy of T_{a,b}. -/
theorem zeroSum_multiApex_sharp (a b : Nat)
    (hb : b ≥ 5) (ha : a ≥ 2 * b + 1) :
    HasZeroSumCopy (2 * a - 2 + ((b + 1) / 6 + 1)) a b (a + b)
      (multiApexLabel a b ((b + 1) / 6 + 1)) := by
  let k := (b + 1) / 6 + 1
  have hk_ge : k ≥ 2 := by omega
  have hk_6 : 6 * k ≥ b + 2 := by omega
  have hk_le_b : k ≤ b := by omega
  have ha_ge : a ≥ 5 * k + 1 := by omega
  have hab : b ≤ a := by omega
  let N := 2 * a - 2 + k
  let q2 := min (2 * k) (b - k)
  let q1 := 2 * k - q2
  have hq2_le1 : q2 ≤ 2 * k := Nat.min_le_left _ _
  have hq2_le2 : q2 ≤ b - k := Nat.min_le_right _ _
  have hq1_le : q1 ≤ a - b := by omega
  have hQ_bound : k + 2 * q2 + q1 ≤ a - 1 := by omega
  have hP_bound : 1 + 2 * (b - k - q2) + (a - b - q1) ≤ a - 1 := by
    by_cases hcase : 2 * k ≤ b - k
    · have hq2_eq : q2 = 2 * k := Nat.min_eq_left hcase
      omega
    · have hq2_eq : q2 = b - k := Nat.min_eq_right (by omega)
      omega
  let cV : Fin N := ⟨0, by omega⟩
  let uV : Fin b → Fin N := fun i =>
    if hi1 : i.val < k then ⟨2 * a - 2 + i.val, by omega⟩
    else if hi2 : i.val < k + q2 then ⟨(a - 1) + k + 2 * (i.val - k), by omega⟩
    else ⟨1 + 2 * (i.val - k - q2), by have := i.isLt; omega⟩
  let wV : Fin b → Fin N := fun i =>
    if hi1 : i.val < k then ⟨(a - 1) + i.val, by omega⟩
    else if hi2 : i.val < k + q2 then ⟨(a - 1) + k + 2 * (i.val - k) + 1, by omega⟩
    else ⟨1 + 2 * (i.val - k - q2) + 1, by have := i.isLt; omega⟩
  let lV : Fin (a - b) → Fin N := fun j =>
    if hj : j.val < q1 then ⟨(a - 1) + k + 2 * q2 + j.val, by omega⟩
    else ⟨1 + 2 * (b - k - q2) + (j.val - q1), by have := j.isLt; omega⟩
  let E : Emb N a b := {
    c := cV
    u := uV
    w := wV
    l := lV
    c_ne_u := by
      intro i h
      have hv := congrArg Fin.val h
      dsimp only [cV, uV] at hv
      by_cases h1 : i.val < k
      · simp [h1] at hv; omega
      · by_cases h2 : i.val < k + q2 <;> simp [h1, h2] at hv <;> omega
    c_ne_w := by
      intro i h
      have hv := congrArg Fin.val h
      dsimp only [cV, wV] at hv
      by_cases h1 : i.val < k
      · simp [h1] at hv; omega
      · by_cases h2 : i.val < k + q2 <;> simp [h1, h2] at hv <;> omega
    c_ne_l := by
      intro j h
      have hv := congrArg Fin.val h
      dsimp only [cV, lV] at hv
      by_cases h1 : j.val < q1 <;> simp [h1] at hv <;> omega
    u_inj := by
      intro i₁ i₂ h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only [uV] at hv
      by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
      · simp [h1, h2] at hv; omega
      · by_cases h2' : i₂.val < k + q2 <;> simp [h1, h2, h2'] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> by_cases h2' : i₂.val < k + q2 <;>
        simp [h1, h1', h2, h2'] at hv <;> omega
    w_inj := by
      intro i₁ i₂ h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only [wV] at hv
      by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
      · simp [h1, h2] at hv; omega
      · by_cases h2' : i₂.val < k + q2 <;> simp [h1, h2, h2'] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> by_cases h2' : i₂.val < k + q2 <;>
        simp [h1, h1', h2, h2'] at hv <;> omega
    l_inj := by
      intro j₁ j₂ h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only [lV] at hv
      by_cases h1 : j₁.val < q1 <;> by_cases h2 : j₂.val < q1 <;> simp [h1, h2] at hv <;> omega
    u_ne_w := by
      intro i₁ i₂ h
      have hv := congrArg Fin.val h
      dsimp only [uV, wV] at hv
      by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
      · simp [h1, h2] at hv; omega
      · by_cases h2' : i₂.val < k + q2 <;> simp [h1, h2, h2'] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
      · by_cases h1' : i₁.val < k + q2 <;> by_cases h2' : i₂.val < k + q2 <;>
        simp [h1, h1', h2, h2'] at hv <;> omega
    u_ne_l := by
      intro i j h
      have hv := congrArg Fin.val h
      dsimp only [uV, lV] at hv
      by_cases h1 : i.val < k <;> by_cases h2 : j.val < q1
      · simp [h1, h2] at hv; omega
      · simp [h1, h2] at hv; omega
      · by_cases h1' : i.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
      · by_cases h1' : i.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
    w_ne_l := by
      intro i j h
      have hv := congrArg Fin.val h
      dsimp only [wV, lV] at hv
      by_cases h1 : i.val < k <;> by_cases h2 : j.val < q1
      · simp [h1, h2] at hv; omega
      · simp [h1, h2] at hv; omega
      · by_cases h1' : i.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
      · by_cases h1' : i.val < k + q2 <;> simp [h1, h1', h2] at hv <;> omega
  }
  refine ⟨E, ?_⟩
  rw [embSum_decomp]
  -- Compute e1 = 2*k and r0 = 2*k
  have he1_sub : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) = 2 * k := by
    have hcon : sumFin b (fun i => isE1 a E.c (E.u i) + isE1 a (E.u i) (E.w i)) =
        sumFin b (fun i => if i.val < k then 2 else 0) := by
      apply sumFin_congr
      intro i
      dsimp only [E, cV, uV, wV]
      unfold isE1 isZ
      split
      · simp
      · split
        · have h1 : ¬(2 * a - 2 ≤ 0) := by omega
          have h2 : ¬(2 * a - 2 ≤ (a - 1) + k + 2 * (i.val - k)) := by omega
          have h3 : ¬(2 * a - 2 ≤ (a - 1) + k + 2 * (i.val - k) + 1) := by omega
          simp [h1, h2, h3]
        · have h1 : ¬(2 * a - 2 ≤ 0) := by omega
          have h2 : ¬(2 * a - 2 ≤ 1 + 2 * (i.val - k - q2)) := by have := i.isLt; omega
          have h3 : ¬(2 * a - 2 ≤ 1 + 2 * (i.val - k - q2) + 1) := by have := i.isLt; omega
          simp [h1, h2, h3]
    rw [hcon]
    have hsum_ind : ∀ (n t : Nat), t ≤ n →
        sumFin n (fun i : Fin n => if i.val < t then 2 else 0) = 2 * t := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp [sumFin]
      | succ n ih =>
        intro t ht
        simp only [sumFin]
        by_cases htn : t ≤ n
        · rw [ih t htn]
          have : ¬(n < t) := by omega
          simp [this]
        · have heq : t = n + 1 := by omega
          subst heq
          have h1 : sumFin n (fun i : Fin n => if i.val < n + 1 then 2 else 0) =
              sumFin n (fun _ => 2) := by
            apply sumFin_congr; intro i
            have : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
            simp [this]
          rw [h1, sumFin_const]; simp; omega
    exact hsum_ind b k hk_le_b
  have he1_leaf : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) = 0 := by
    have hcon : sumFin (a - b) (fun j => isE1 a E.c (E.l j)) = sumFin (a - b) (fun _ => 0) := by
      apply sumFin_congr
      intro j
      dsimp only [E, cV, lV]
      unfold isE1 isZ
      split
      · have h1 : ¬(2 * a - 2 ≤ 0) := by omega
        have h2 : ¬(2 * a - 2 ≤ (a - 1) + k + 2 * q2 + j.val) := by omega
        simp [h1, h2]
      · have h1 : ¬(2 * a - 2 ≤ 0) := by omega
        have h2 : ¬(2 * a - 2 ≤ 1 + 2 * (b - k - q2) + (j.val - q1)) := by have := j.isLt; omega
        simp [h1, h2]
    rw [hcon, sumFin_const, Nat.mul_zero]
  have hr0_sub : sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) = q2 := by
    have hcon : sumFin b (fun i => isR0 a E.c (E.u i) + isR0 a (E.u i) (E.w i)) =
        sumFin b (fun i => if k ≤ i.val ∧ i.val < k + q2 then 1 else 0) := by
      apply sumFin_congr
      intro i
      dsimp only [E, uV, wV]
      have hcP : isP a cV = true := by unfold isP; apply decide_eq_true; dsimp [cV]; omega
      have hcQ : isQ a cV = false := isP_not_isQ _ hcP
      by_cases hi1 : i.val < k
      · simp only [hi1, dite_true]
        have huZ : isZ a (⟨2 * a - 2 + i.val, by omega⟩ : Fin N) = true := by
          unfold isZ; apply decide_eq_true; dsimp; omega
        have huP : isP a (⟨2 * a - 2 + i.val, by omega⟩ : Fin N) = false := isZ_not_isP _ huZ
        have huQ : isQ a (⟨2 * a - 2 + i.val, by omega⟩ : Fin N) = false := isZ_not_isQ _ huZ
        have hnot : ¬(k ≤ i.val ∧ i.val < k + q2) := by omega
        simp [isR0, huP, huQ, hnot]
      · by_cases hi2 : i.val < k + q2
        · simp only [hi1, hi2, dite_false, dite_true]
          have huQ : isQ a (⟨(a - 1) + k + 2 * (i.val - k), by omega⟩ : Fin N) = true := by
            unfold isQ; apply decide_eq_true; dsimp; omega
          have huP : isP a (⟨(a - 1) + k + 2 * (i.val - k), by omega⟩ : Fin N) = false := isQ_not_isP _ huQ
          have hwQ : isQ a (⟨(a - 1) + k + 2 * (i.val - k) + 1, by omega⟩ : Fin N) = true := by
            unfold isQ; apply decide_eq_true; dsimp; omega
          have hwP : isP a (⟨(a - 1) + k + 2 * (i.val - k) + 1, by omega⟩ : Fin N) = false := isQ_not_isP _ hwQ
          have hyes : k ≤ i.val ∧ i.val < k + q2 := by omega
          simp [isR0, hcP, hcQ, huP, huQ, hwP, hwQ, hyes]
        · simp only [hi1, hi2, dite_false]
          have huP : isP a (⟨1 + 2 * (i.val - k - q2), by have := i.isLt; omega⟩ : Fin N) = true := by
            unfold isP; apply decide_eq_true; dsimp; have := i.isLt; omega
          have huQ : isQ a (⟨1 + 2 * (i.val - k - q2), by have := i.isLt; omega⟩ : Fin N) = false := isP_not_isQ _ huP
          have hwP : isP a (⟨1 + 2 * (i.val - k - q2) + 1, by have := i.isLt; omega⟩ : Fin N) = true := by
            unfold isP; apply decide_eq_true; dsimp; have := i.isLt; omega
          have hwQ : isQ a (⟨1 + 2 * (i.val - k - q2) + 1, by have := i.isLt; omega⟩ : Fin N) = false := isP_not_isQ _ hwP
          have hnot : ¬(k ≤ i.val ∧ i.val < k + q2) := by omega
          simp [isR0, hcP, hcQ, huP, huQ, hwP, hwQ]
    rw [hcon]
    have hsum_rng : ∀ (n lo hi : Nat), lo ≤ hi → hi ≤ n →
        sumFin n (fun i : Fin n => if lo ≤ i.val ∧ i.val < hi then 1 else 0) = hi - lo := by
      intro n
      induction n with
      | zero =>
        intro lo hi _ h2
        have hhi0 : hi = 0 := by omega
        have hlo0 : lo = 0 := by omega
        subst hhi0; subst hlo0
        simp [sumFin]
      | succ n ih =>
        intro lo hi h1 h2
        simp only [sumFin]
        by_cases hhin : hi ≤ n
        · rw [ih lo hi h1 hhin]
          have : ¬(lo ≤ n ∧ n < hi) := by omega
          simp [this]
        · have heq : hi = n + 1 := by omega
          subst heq
          by_cases hlon : lo ≤ n
          · have hsub : sumFin n (fun i : Fin n => if lo ≤ i.val ∧ i.val < n + 1 then 1 else 0) =
                sumFin n (fun i : Fin n => if lo ≤ i.val ∧ i.val < n then 1 else 0) := by
              apply sumFin_congr; intro i
              have hi1 : i.val < n := i.isLt
              have hi2 : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
              simp [hi1, hi2]
            rw [hsub, ih lo n hlon (Nat.le_refl n)]
            have : lo ≤ n ∧ n < n + 1 := ⟨hlon, Nat.lt_succ_self n⟩
            simp [this]; omega
          · have hlo : lo = n + 1 := by omega
            subst hlo
            have hsub : sumFin n (fun i : Fin n => if n + 1 ≤ i.val ∧ i.val < n + 1 then 1 else 0) = 0 := by
              have h0 : sumFin n (fun i : Fin n => if n + 1 ≤ i.val ∧ i.val < n + 1 then 1 else 0) =
                  sumFin n (fun _ => 0) := by
                apply sumFin_congr; intro i
                have : ¬(n + 1 ≤ i.val) := by omega
                simp [this]
              rw [h0, sumFin_const, Nat.mul_zero]
            rw [hsub]; simp
    have hr := hsum_rng b k (k + q2) (by omega) (by omega)
    omega
  have hr0_leaf : sumFin (a - b) (fun j => isR0 a E.c (E.l j)) = q1 := by
    have hcon : sumFin (a - b) (fun j => isR0 a E.c (E.l j)) =
        sumFin (a - b) (fun j => if j.val < q1 then 1 else 0) := by
      apply sumFin_congr
      intro j
      dsimp only [E, lV]
      have hcP : isP a cV = true := by unfold isP; apply decide_eq_true; dsimp [cV]; omega
      have hcQ : isQ a cV = false := isP_not_isQ _ hcP
      by_cases hj : j.val < q1
      · simp only [hj, dite_true]
        have hlQ : isQ a (⟨(a - 1) + k + 2 * q2 + j.val, by omega⟩ : Fin N) = true := by
          unfold isQ; apply decide_eq_true; dsimp; omega
        have hlP : isP a (⟨(a - 1) + k + 2 * q2 + j.val, by omega⟩ : Fin N) = false := isQ_not_isP _ hlQ
        simp [isR0, hcP, hcQ, hlP, hlQ]
      · simp only [hj, dite_false]
        have hlP : isP a (⟨1 + 2 * (b - k - q2) + (j.val - q1), by have := j.isLt; omega⟩ : Fin N) = true := by
          unfold isP; apply decide_eq_true; dsimp; have := j.isLt; omega
        have hlQ : isQ a (⟨1 + 2 * (b - k - q2) + (j.val - q1), by have := j.isLt; omega⟩ : Fin N) = false := isP_not_isQ _ hlP
        simp [isR0, hcP, hcQ, hlP, hlQ]
    rw [hcon]
    have hsum_lt : ∀ (n t : Nat), t ≤ n →
        sumFin n (fun i : Fin n => if i.val < t then 1 else 0) = t := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp [sumFin]
      | succ n ih =>
        intro t ht
        simp only [sumFin]
        by_cases htn : t ≤ n
        · rw [ih t htn]
          have : ¬(n < t) := by omega
          simp [this]
        · have heq : t = n + 1 := by omega
          subst heq
          have h1 : sumFin n (fun i : Fin n => if i.val < n + 1 then 1 else 0) =
              sumFin n (fun _ => 1) := by
            apply sumFin_congr; intro i
            have : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
            simp [this]
          rw [h1, sumFin_const, Nat.mul_one]; simp
    exact hsum_lt (a - b) q1 hq1_le
  rw [he1_sub, he1_leaf, hr0_sub, hr0_leaf]
  have hq : q2 + q1 = 2 * k := by omega
  rw [hq]
  have hmul : 2 * k + 0 + (a + b - 1) * (2 * k) = (a + b) * (2 * k) := by
    have hm1 : (a + b - 1) + 1 = a + b := by omega
    have h2 : (a + b - 1) * (2 * k) + 1 * (2 * k) = ((a + b - 1) + 1) * (2 * k) :=
      (Nat.add_mul (a + b - 1) 1 (2 * k)).symm
    rw [hm1, Nat.one_mul] at h2
    omega
  rw [hmul, Nat.mul_mod_right]

/-! ## Section 5: 2-Color Ramsey Lower Bound R(T_{a,b}, 2) >= 2*a - 1 -/

/-- Standard 2-coloring of K_{2*a - 2}: two red cliques of size a - 1, blue K_{a-1, a-1} between them. -/
def twoCliqueCol (a : Nat) (x y : Fin (2 * a - 2)) : Bool :=
  decide (x.val < a - 1) == decide (y.val < a - 1)

theorem ramsey2_lower_bound (a b : Nat) (hb : b ≥ 1) (hab : b ≤ a) :
    Ramsey2Lower (2 * a - 2) a b := by
  refine ⟨twoCliqueCol a, ?_, ?_⟩
  · intro x y
    unfold twoCliqueCol
    cases decide (x.val < a - 1) <;> cases decide (y.val < a - 1) <;> rfl
  · intro ⟨color, E, hmono⟩
    have ha1 : a ≥ 1 := by omega
    let H : Fin (2 * a - 2) → Bool := fun x => decide (x.val < a - 1)
    have hH_cnt : countPred (2 * a - 2) H = a - 1 := by
      exact countPred_isP a 0 ha1
    have hH_compl : countPred (2 * a - 2) (fun x => !H x) = a - 1 := by
      have := countPred_add_compl (2 * a - 2) H
      omega
    have hcntT := E.count_in_pred hab H
    have hcntF := E.count_in_pred hab (fun x => !H x)
    rw [hH_cnt] at hcntT
    rw [hH_compl] at hcntF
    cases color
    · -- Blue (false): all a neighbors of E.c have opposite H value from E.c
      cases hc : H E.c
      · -- E.c has H = false => all u_i, l_j have H = true => a <= a - 1
        have hu : countPred b (fun i => H (E.u i)) = b := by
          unfold countPred
          have hcon : sumFin b (fun i => if H (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
            apply sumFin_congr; intro i
            have hcol := (hmono.1 i).1
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hu' : (E.u i).val < a - 1 <;> simp [hu'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        have hl : countPred (a - b) (fun j => H (E.l j)) = a - b := by
          unfold countPred
          have hcon : sumFin (a - b) (fun j => if H (E.l j) then 1 else 0) = sumFin (a - b) (fun _ => 1) := by
            apply sumFin_congr; intro j
            have hcol := hmono.2 j
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hl' : (E.l j).val < a - 1 <;> simp [hl'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        omega
      · -- E.c has H = true => all u_i, l_j have H = false => a <= a - 1
        have hu : countPred b (fun i => !H (E.u i)) = b := by
          unfold countPred
          have hcon : sumFin b (fun i => if !H (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
            apply sumFin_congr; intro i
            have hcol := (hmono.1 i).1
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hu' : (E.u i).val < a - 1 <;> simp [hu'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        have hl : countPred (a - b) (fun j => !H (E.l j)) = a - b := by
          unfold countPred
          have hcon : sumFin (a - b) (fun j => if !H (E.l j) then 1 else 0) = sumFin (a - b) (fun _ => 1) := by
            apply sumFin_congr; intro j
            have hcol := hmono.2 j
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hl' : (E.l j).val < a - 1 <;> simp [hl'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        omega
    · -- Red (true): all vertices of E have same H value as E.c => a + b + 1 <= a - 1
      cases hc : H E.c
      · have hu : countPred b (fun i => !H (E.u i)) = b := by
          unfold countPred
          have hcon : sumFin b (fun i => if !H (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
            apply sumFin_congr; intro i
            have hcol := (hmono.1 i).1
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hu' : (E.u i).val < a - 1 <;> simp [hu'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        have hl : countPred (a - b) (fun j => !H (E.l j)) = a - b := by
          unfold countPred
          have hcon : sumFin (a - b) (fun j => if !H (E.l j) then 1 else 0) = sumFin (a - b) (fun _ => 1) := by
            apply sumFin_congr; intro j
            have hcol := hmono.2 j
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hl' : (E.l j).val < a - 1 <;> simp [hl'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        omega
      · have hu : countPred b (fun i => H (E.u i)) = b := by
          unfold countPred
          have hcon : sumFin b (fun i => if H (E.u i) then 1 else 0) = sumFin b (fun _ => 1) := by
            apply sumFin_congr; intro i
            have hcol := (hmono.1 i).1
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hu' : (E.u i).val < a - 1 <;> simp [hu'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        have hl : countPred (a - b) (fun j => H (E.l j)) = a - b := by
          unfold countPred
          have hcon : sumFin (a - b) (fun j => if H (E.l j) then 1 else 0) = sumFin (a - b) (fun _ => 1) := by
            apply sumFin_congr; intro j
            have hcol := hmono.2 j
            unfold twoCliqueCol at hcol
            dsimp only [H] at hc ⊢
            rw [hc] at hcol
            by_cases hl' : (E.l j).val < a - 1 <;> simp [hl'] at hcol ⊢
          rw [hcon, sumFin_const, Nat.mul_one]
        omega

/-! ## Section 6: Finite Graph Combinatorics (Extraction, Handshake, Konig's Theorem) -/

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, P => anyFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || P ⟨n, Nat.lt_succ_self n⟩

theorem anyFin_eq_true_iff (n : Nat) (P : Fin n → Bool) :
    anyFin n P = true ↔ ∃ i : Fin n, P i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true]
    rw [ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < n
      · left; exact ⟨⟨i.val, hlt⟩, hi⟩
      · right
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
        rwa [← heq]

theorem anyFin_eq_false_iff (n : Nat) (P : Fin n → Bool) :
    anyFin n P = false ↔ ∀ i : Fin n, P i = false := by
  constructor
  · intro hf i
    cases hi : P i
    · rfl
    · have ht : anyFin n P = true := (anyFin_eq_true_iff n P).2 ⟨i, hi⟩
      rw [hf] at ht; cases ht
  · intro hall
    cases h : anyFin n P
    · rfl
    · obtain ⟨i, hi⟩ := (anyFin_eq_true_iff n P).1 h
      rw [hall i] at hi; cases hi

/-- Extract an injective map Fin k -> Fin N landing in P whenever countPred N P >= k. -/
theorem exists_inj_of_countPred (N : Nat) :
    ∀ (k : Nat) (P : Fin N → Bool), countPred N P ≥ k →
      ∃ f : Fin k → Fin N, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i) = true := by
  induction N with
  | zero =>
    intro k P hk
    have hk0 : k = 0 := by simp [countPred, sumFin] at hk; omega
    subst hk0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    intro k P hk
    let P' : Fin N → Bool := fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsplit : countPred (N + 1) P = countPred N P' + (if P ⟨N, Nat.lt_succ_self N⟩ then 1 else 0) := by
      rfl
    by_cases hlast : P ⟨N, Nat.lt_succ_self N⟩ = true
    · cases k with
      | zero =>
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ k =>
        have hk' : countPred N P' ≥ k := by simp [hlast] at hsplit; omega
        obtain ⟨f, hfinj, hfP⟩ := ih k P' hk'
        let g : Fin (k + 1) → Fin (N + 1) := fun i =>
          if hi : i.val < k then ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩
          else ⟨N, Nat.lt_succ_self N⟩
        refine ⟨g, ?_, ?_⟩
        · intro i j hij
          apply Fin.ext
          dsimp only [g] at hij
          by_cases hi : i.val < k <;> by_cases hj : j.val < k
          · simp only [hi, hj, dite_true] at hij
            have hval : (f ⟨i.val, hi⟩).val = (f ⟨j.val, hj⟩).val := congrArg (fun z : Fin (N + 1) => z.val) hij
            have heq := hfinj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.ext hval)
            exact congrArg (fun z : Fin k => z.val) heq
          · simp only [hi, hj, dite_true, dite_false] at hij
            have hval : (f ⟨i.val, hi⟩).val = N := congrArg (fun z : Fin (N + 1) => z.val) hij
            have hlt := (f ⟨i.val, hi⟩).isLt
            omega
          · simp only [hi, hj, dite_true, dite_false] at hij
            have hval : N = (f ⟨j.val, hj⟩).val := congrArg (fun z : Fin (N + 1) => z.val) hij
            have hlt := (f ⟨j.val, hj⟩).isLt
            omega
          · omega
        · intro i
          dsimp only [g]
          by_cases hi : i.val < k
          · simp only [hi, dite_true]
            exact hfP ⟨i.val, hi⟩
          · simp only [hi, dite_false]
            exact hlast
    · have hlastf : P ⟨N, Nat.lt_succ_self N⟩ = false := by
        cases h : P ⟨N, Nat.lt_succ_self N⟩
        · rfl
        · exact False.elim (hlast h)
      have hk' : countPred N P' ≥ k := by simp [hlastf] at hsplit; omega
      obtain ⟨f, hfinj, hfP⟩ := ih k P' hk'
      let g : Fin k → Fin (N + 1) := fun i => ⟨(f i).val, Nat.lt_succ_of_lt (f i).isLt⟩
      refine ⟨g, ?_, ?_⟩
      · intro i j hij
        have hval : (f i).val = (f j).val := congrArg (fun z : Fin (N + 1) => z.val) hij
        exact hfinj i j (Fin.ext hval)
      · intro i
        exact hfP i

theorem countPred_pos_exists (N : Nat) (P : Fin N → Bool) (h : countPred N P > 0) :
    ∃ x : Fin N, P x = true := by
  obtain ⟨f, _, hfP⟩ := exists_inj_of_countPred N 1 P h
  exact ⟨f ⟨0, Nat.zero_lt_one⟩, hfP ⟨0, Nat.zero_lt_one⟩⟩

theorem countPred_ge_two_exists (N : Nat) (P : Fin N → Bool) (h : countPred N P ≥ 2) :
    ∃ x y : Fin N, x ≠ y ∧ P x = true ∧ P y = true := by
  obtain ⟨f, hfinj, hfP⟩ := exists_inj_of_countPred N 2 P h
  refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, ?_, hfP ⟨0, by omega⟩, hfP ⟨1, by omega⟩⟩
  intro heq
  have := hfinj ⟨0, by omega⟩ ⟨1, by omega⟩ heq
  have hv : (0 : Nat) = 1 := congrArg Fin.val this
  omega

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [sumFin, sumFin_const]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem countPred_single_eq (N : Nat) (a : Fin N) :
    countPred N (fun x => decide (x = a)) = 1 := by
  have hgen : ∀ (k : Nat) (hk : k ≤ N),
      sumFin k (fun i => if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin N) = a then 1 else 0) =
      if a.val < k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [sumFin]
    | succ k ih =>
      intro hk
      simp only [sumFin]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : a.val < k
      · have hne : (⟨k, hk⟩ : Fin N) ≠ a := by
          intro h; have hv : k = a.val := congrArg Fin.val h; omega
        have hlt' : a.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt', hne]
      · by_cases heq : a.val = k
        · have ha : (⟨k, hk⟩ : Fin N) = a := Fin.ext heq.symm
          have hlt' : a.val < k + 1 := by omega
          simp [hlt, hlt', ha]
        · have hne : (⟨k, hk⟩ : Fin N) ≠ a := by
            intro h; have hv : k = a.val := congrArg Fin.val h; omega
          have hlt' : ¬(a.val < k + 1) := by omega
          simp [hlt, hlt', hne]
  have h := hgen N (Nat.le_refl N)
  unfold countPred
  simpa [a.isLt] using h

theorem countPred_and_not_eq (N : Nat) (P : Fin N → Bool) (a : Fin N) :
    countPred N (fun x => P x && decide (x ≠ a)) + (if P a then 1 else 0) = countPred N P := by
  unfold countPred
  have h1 : (if P a then 1 else 0) = sumFin N (fun x => if x = a then (if P x then 1 else 0) else 0) := by
    cases hpa : P a
    · have h0 : sumFin N (fun x => if x = a then (if P x then 1 else 0) else 0) = sumFin N (fun _ => 0) := by
        apply sumFin_congr; intro x
        by_cases hx : x = a
        · subst hx; simp [hpa]
        · simp [hx]
      rw [h0, sumFin_const, Nat.mul_zero]; rfl
    · have h1' : sumFin N (fun x => if x = a then (if P x then 1 else 0) else 0) =
          countPred N (fun x => decide (x = a)) := by
        unfold countPred
        apply sumFin_congr; intro x
        by_cases hx : x = a
        · subst hx; simp [hpa]
        · simp [hx]
      rw [h1', countPred_single_eq]; rfl
  rw [h1, ← sumFin_add]
  apply sumFin_congr
  intro x
  by_cases hx : x = a
  · subst hx; simp
  · simp only [hx, ite_false]
    by_cases hpx : P x = true <;> simp [hpx, hx]

theorem countPred_disjoint_or (N : Nat) (P Q : Fin N → Bool)
    (hdisj : ∀ x, !(P x && Q x) = true) :
    countPred N (fun x => P x || Q x) = countPred N P + countPred N Q := by
  unfold countPred
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  have hd := hdisj x
  cases hp : P x <;> cases hq : Q x <;> simp [hp, hq] at hd ⊢

theorem countPred_and_sub (N : Nat) (P Q : Fin N → Bool) :
    countPred N (fun x => P x && Q x) + countPred N (fun x => P x && !Q x) = countPred N P := by
  unfold countPred
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  dsimp only
  by_cases hpx : P x = true <;> by_cases hqx : Q x = true <;> simp [hpx, hqx]

/-- Handshake lemma: for any symmetric relation on Fin N, the sum of irreflexive degrees is even. -/
theorem handshake_even (N : Nat) (col : Fin N → Fin N → Bool)
    (hsym : ∀ x y, col x y = col y x) :
    sumFin N (fun x => countPred N (fun y => col x y && decide (x ≠ y))) % 2 = 0 := by
  induction N with
  | zero => simp [sumFin]
  | succ N ih =>
    let col' : Fin N → Fin N → Bool := fun x y =>
      col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
    have hsym' : ∀ x y, col' x y = col' y x := fun x y =>
      hsym ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
    have hih := ih col' hsym'
    let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hsplit : sumFin (N + 1) (fun x => countPred (N + 1) (fun y => col x y && decide (x ≠ y))) =
        sumFin N (fun x => countPred N (fun y => col' x y && decide (x ≠ y))) +
        2 * countPred N (fun x => col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last) := by
      simp only [sumFin]
      have hlast_deg : countPred (N + 1) (fun y => col last y && decide (last ≠ y)) =
          countPred N (fun x => col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last) := by
        unfold countPred
        simp only [sumFin]
        have hdiag : (if (col last last && decide (last ≠ last)) = true then 1 else 0) = 0 := by
          simp
        rw [hdiag, Nat.add_zero]
        apply sumFin_congr
        intro x
        have hne : last ≠ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ := by
          intro h; have hv : N = x.val := congrArg (fun z : Fin (N + 1) => z.val) h; omega
        simp [hsym last ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, hne]
      have hprev : sumFin N (fun x => countPred (N + 1) (fun y => col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ y &&
            decide (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ y))) =
          sumFin N (fun x => countPred N (fun y => col' x y && decide (x ≠ y))) +
          countPred N (fun x => col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last) := by
        unfold countPred
        rw [← sumFin_add]
        apply sumFin_congr
        intro x
        simp only [sumFin]
        have hne_val : x.val ≠ N := by omega
        have hcon : sumFin N (fun y => if (col ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ &&
              decide ((⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (N + 1)) ≠ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩)) = true then 1 else 0) =
            sumFin N (fun y => if (col' x y && decide (x ≠ y)) = true then 1 else 0) := by
          apply sumFin_congr; intro y
          by_cases hxy : x = y
          · subst hxy; simp [col']
          · have hne' : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (N + 1)) ≠ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := by
              intro h; apply hxy; exact Fin.ext (congrArg (fun z : Fin (N + 1) => z.val) h)
            simp [col', hxy, hne']
        rw [hcon]
        simp [last, hne_val]
      rw [hprev, hlast_deg]
      omega
    rw [hsplit]
    omega

/-- Pigeonhole on a sum over a subset C: if sum_{x in C} g(x) > k * |C|, some x in C has g(x) >= k + 1. -/
theorem exists_gt_of_sum_gt (N : Nat) (C : Fin N → Bool) (g : Fin N → Nat) (k : Nat)
    (h : sumFin N (fun x => if C x then g x else 0) > k * countPred N C) :
    ∃ z : Fin N, C z = true ∧ g z ≥ k + 1 := by
  by_cases hex : ∃ z : Fin N, C z = true ∧ g z ≥ k + 1
  · exact hex
  · exfalso
    have hle : sumFin N (fun x => if C x then g x else 0) ≤ k * countPred N C := by
      unfold countPred
      rw [← sumFin_mul_const]
      apply sumFin_le_sumFin
      intro x
      cases hcx : C x
      · simp
      · simp only [ite_true, Nat.mul_one]
        by_cases hgx : g x ≥ k + 1
        · exact False.elim (hex ⟨x, hcx, hgx⟩)
        · omega
    omega

/-- Pigeonhole on a sum over a nonempty subset C: if sum_{x in C} g(x) >= k * |C|, some x in C has g(x) >= k. -/
theorem exists_ge_of_sum_ge (N : Nat) (C : Fin N → Bool) (g : Fin N → Nat) (k : Nat)
    (hpos : countPred N C > 0)
    (h : sumFin N (fun x => if C x then g x else 0) ≥ k * countPred N C) :
    ∃ z : Fin N, C z = true ∧ g z ≥ k := by
  cases k with
  | zero =>
    obtain ⟨z, hz⟩ := countPred_pos_exists N C hpos
    exact ⟨z, hz, Nat.zero_le _⟩
  | succ k =>
    have hgt : sumFin N (fun x => if C x then g x else 0) > k * countPred N C := by
      have : (k + 1) * countPred N C = k * countPred N C + countPred N C := Nat.succ_mul k _
      omega
    exact exists_gt_of_sum_gt N C g k hgt

/-! ### Self-Contained Proof of Konig's Theorem -/

/-- A bipartite matching of size r between A and B using adjacency adj. -/
def HasBipMatching (N : Nat) (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool) (r : Nat) : Prop :=
  ∃ (u v : Fin r → Fin N),
    (∀ i j, u i = u j → i = j) ∧
    (∀ i j, v i = v j → i = j) ∧
    (∀ i, A (u i) = true ∧ B (v i) = true ∧ adj (u i) (v i) = true)

def inImg {N r : Nat} (f : Fin r → Fin N) (x : Fin N) : Bool :=
  anyFin r (fun i => decide (f i = x))

theorem inImg_eq_true_iff {N r : Nat} (f : Fin r → Fin N) (x : Fin N) :
    inImg f x = true ↔ ∃ i : Fin r, f i = x := by
  unfold inImg
  rw [anyFin_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, of_decide_eq_true hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, decide_eq_true hi⟩

theorem inImg_eq_false_iff {N r : Nat} (f : Fin r → Fin N) (x : Fin N) :
    inImg f x = false ↔ ∀ i : Fin r, f i ≠ x := by
  unfold inImg
  rw [anyFin_eq_false_iff]
  constructor
  · intro h i hi; have := h i; simp [hi] at this
  · intro h i; exact decide_eq_false (h i)

/-- Alternating-path reachability from unmatched vertices of A in a matching (u, v). -/
def reachA {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) : Nat → Fin N → Bool
  | 0, x => A x && !inImg u x
  | t + 1, x =>
    reachA A B adj u v t x ||
    anyFin r (fun i => decide (u i = x) &&
      (B (v i) && anyFin N (fun y => reachA A B adj u v t y && adj y (v i))))

def reachB {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) (t : Nat) (y : Fin N) : Bool :=
  B y && anyFin N (fun x => reachA A B adj u v t x && adj x y)

theorem reachA_mono {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) (t : Nat) (x : Fin N)
    (h : reachA A B adj u v t x = true) : reachA A B adj u v (t + 1) x = true := by
  simp [reachA, h]

theorem reachA_mono_le {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) {s t : Nat} (hst : s ≤ t) (x : Fin N)
    (h : reachA A B adj u v s x = true) : reachA A B adj u v t x = true := by
  induction t with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; exact h
  | succ t ih =>
    by_cases hle : s ≤ t
    · exact reachA_mono A B adj u v t x (ih hle)
    · have heq : s = t + 1 := by omega
      subst heq; exact h

theorem reachB_mono_le {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) {s t : Nat} (hst : s ≤ t) (y : Fin N)
    (h : reachB A B adj u v s y = true) : reachB A B adj u v t y = true := by
  unfold reachB at h ⊢
  simp only [Bool.and_eq_true, anyFin_eq_true_iff] at h ⊢
  obtain ⟨hBy, x, hx, hadj⟩ := h
  exact ⟨hBy, x, reachA_mono_le A B adj u v hst x hx, hadj⟩

/-- Fixed-point theorem: if reachA (t+1) = reachA t does not hold at any step < N,
    then countPred reaches N, so reachA (N + 1) = reachA N always holds! -/
theorem reachA_fixpoint {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (u v : Fin r → Fin N) :
    ∃ t : Nat, ∀ x : Fin N, reachA A B adj u v (t + 1) x = reachA A B adj u v t x := by
  have haux : ∀ (k : Nat),
      (∃ t : Nat, t < k ∧ ∀ x, reachA A B adj u v (t + 1) x = reachA A B adj u v t x) ∨
      countPred N (reachA A B adj u v k) ≥ k := by
    intro k
    induction k with
    | zero => right; exact Nat.zero_le _
    | succ k ih =>
      rcases ih with ⟨t, htk, hfix⟩ | hcnt
      · left; exact ⟨t, Nat.lt_succ_of_lt htk, hfix⟩
      · by_cases hsame : ∀ x, reachA A B adj u v (k + 1) x = reachA A B adj u v k x
        · left; exact ⟨k, Nat.lt_succ_self k, hsame⟩
        · right
          -- Some x has reachA (k+1) x = true and reachA k x = false
          have hex : ∃ x : Fin N, reachA A B adj u v (k + 1) x = true ∧ reachA A B adj u v k x = false := by
            by_cases he : ∃ x : Fin N, reachA A B adj u v (k + 1) x = true ∧ reachA A B adj u v k x = false
            · exact he
            · exfalso; apply hsame; intro x
              cases h1 : reachA A B adj u v k x
              · cases h2 : reachA A B adj u v (k + 1) x
                · rfl
                · exact False.elim (he ⟨x, h2, h1⟩)
              · exact reachA_mono A B adj u v k x h1
          obtain ⟨x0, hx1, hx0⟩ := hex
          have hlt : countPred N (reachA A B adj u v k) + 1 ≤ countPred N (reachA A B adj u v (k + 1)) := by
            have h1 := countPred_and_not_eq N (reachA A B adj u v (k + 1)) x0
            have h2 := countPred_and_not_eq N (reachA A B adj u v k) x0
            have hmono' : countPred N (fun x => reachA A B adj u v k x && decide (x ≠ x0)) ≤
                countPred N (fun x => reachA A B adj u v (k + 1) x && decide (x ≠ x0)) := by
              apply countPred_mono
              intro x hx
              simp only [Bool.and_eq_true] at hx ⊢
              exact ⟨reachA_mono A B adj u v k x hx.1, hx.2⟩
            simp only [hx1, ite_true] at h1
            simp only [hx0, Bool.false_eq_true, ite_false] at h2
            omega
          omega
  rcases haux (N + 1) with ⟨t, _, hfix⟩ | hcnt
  · exact ⟨t, hfix⟩
  · exfalso
    have hle := countPred_le N (reachA A B adj u v (N + 1))
    omega

/-- Key augmenting-path lemma (strong induction on t):
    If an unmatched vertex y ∈ B is reachable at step t, then a matching of size r + 1 exists. -/
theorem augment_from_reachB {N r : Nat} (A B : Fin N → Bool) (adj : Fin N → Fin N → Bool) :
    ∀ (t : Nat) (u v : Fin r → Fin N),
      (∀ i j, u i = u j → i = j) →
      (∀ i j, v i = v j → i = j) →
      (∀ i, A (u i) = true ∧ B (v i) = true ∧ adj (u i) (v i) = true) →
      ∀ (y : Fin N), reachB A B adj u v t y = true → inImg v y = false →
      HasBipMatching N A B adj (r + 1) := by
  -- Strong induction on t via auxiliary statement ∀ s ≤ t, ...
  suffices hstrong : ∀ (bound : Nat) (t : Nat), t ≤ bound →
      ∀ (u v : Fin r → Fin N),
        (∀ i j, u i = u j → i = j) →
        (∀ i j, v i = v j → i = j) →
        (∀ i, A (u i) = true ∧ B (v i) = true ∧ adj (u i) (v i) = true) →
        ∀ (y : Fin N), reachB A B adj u v t y = true → inImg v y = false →
        HasBipMatching N A B adj (r + 1) by
    intro t; exact hstrong t t (Nat.le_refl t)
  intro bound
  induction bound with
  | zero =>
    intro t ht u v hu hv hM y hy hnotv
    have ht0 : t = 0 := by omega
    subst ht0
    unfold reachB at hy
    simp only [Bool.and_eq_true, anyFin_eq_true_iff] at hy
    obtain ⟨hBy, x, hx0, hadj⟩ := hy
    simp only [reachA, Bool.and_eq_true, Bool.not_eq_true'] at hx0
    obtain ⟨hAx, hnotu⟩ := hx0
    -- Append (x, y) to (u, v)
    let u' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then u ⟨i.val, hi⟩ else x
    let v' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then v ⟨i.val, hi⟩ else y
    refine ⟨u', v', ?_, ?_, ?_⟩
    · intro i j hij
      apply Fin.ext
      dsimp only [u'] at hij
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [hi, hj, dite_true] at hij
        exact congrArg (fun z : Fin r => z.val) (hu ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
      · simp only [hi, hj, dite_true, dite_false] at hij
        exact False.elim ((inImg_eq_false_iff u x).1 hnotu ⟨i.val, hi⟩ hij)
      · simp only [hi, hj, dite_true, dite_false] at hij
        exact False.elim ((inImg_eq_false_iff u x).1 hnotu ⟨j.val, hj⟩ hij.symm)
      · omega
    · intro i j hij
      apply Fin.ext
      dsimp only [v'] at hij
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [hi, hj, dite_true] at hij
        exact congrArg (fun z : Fin r => z.val) (hv ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
      · simp only [hi, hj, dite_true, dite_false] at hij
        exact False.elim ((inImg_eq_false_iff v y).1 hnotv ⟨i.val, hi⟩ hij)
      · simp only [hi, hj, dite_true, dite_false] at hij
        exact False.elim ((inImg_eq_false_iff v y).1 hnotv ⟨j.val, hj⟩ hij.symm)
      · omega
    · intro i
      dsimp only [u', v']
      by_cases hi : i.val < r
      · simp only [hi, dite_true]; exact hM ⟨i.val, hi⟩
      · simp only [hi, dite_false]; exact ⟨hAx, hBy, hadj⟩
  | succ bound ih =>
    intro t ht u v hu hv hM y hy hnotv
    by_cases hle : t ≤ bound
    · exact ih t hle u v hu hv hM y hy hnotv
    · have hteq : t = bound + 1 := by omega
      subst hteq
      unfold reachB at hy
      simp only [Bool.and_eq_true, anyFin_eq_true_iff] at hy
      obtain ⟨hBy, x, hx, hadj⟩ := hy
      by_cases hx_prev : reachA A B adj u v bound x = true
      · have hy_prev : reachB A B adj u v bound y = true := by
          unfold reachB
          simp only [Bool.and_eq_true, anyFin_eq_true_iff]
          exact ⟨hBy, x, hx_prev, hadj⟩
        exact ih bound (Nat.le_refl bound) u v hu hv hM y hy_prev hnotv
      · -- x was newly reached at step bound + 1 via some matching edge (u i0, v i0)
        simp only [reachA, hx_prev, Bool.false_or, anyFin_eq_true_iff, Bool.and_eq_true] at hx
        obtain ⟨i0, hi0_eq, hBvi0, hvi0_reach⟩ := hx
        have hui0 : u i0 = x := of_decide_eq_true hi0_eq
        have hvi0_B : reachB A B adj u v bound (v i0) = true := by
          unfold reachB
          simp only [Bool.and_eq_true, anyFin_eq_true_iff]
          exact ⟨hBvi0, hvi0_reach⟩
        -- Find the minimum step t0 <= bound where reachB u v t0 (v i0) = true
        have hmin : ∀ (k : Nat), reachB A B adj u v k (v i0) = true →
            ∃ t0 : Nat, t0 ≤ k ∧ reachB A B adj u v t0 (v i0) = true ∧
              ∀ s : Nat, s < t0 → reachB A B adj u v s (v i0) = false := by
          intro k
          induction k with
          | zero =>
            intro hk
            exact ⟨0, Nat.le_refl 0, hk, fun s hs => by omega⟩
          | succ k ihk =>
            intro hk
            cases hprev : reachB A B adj u v k (v i0)
            · refine ⟨k + 1, Nat.le_refl _, hk, ?_⟩
              intro s hs
              cases hsr : reachB A B adj u v s (v i0)
              · rfl
              · have := reachB_mono_le A B adj u v (show s ≤ k by omega) (v i0) hsr
                rw [hprev] at this; cases this
            · obtain ⟨t0, ht0k, ht0r, ht0min⟩ := ihk hprev
              exact ⟨t0, Nat.le_succ_of_le ht0k, ht0r, ht0min⟩
        obtain ⟨t0, ht0_le, ht0_reach, ht0_min⟩ := hmin bound hvi0_B
        -- Modify matching by replacing (u i0, v i0) with (u i0, y)
        let v' : Fin r → Fin N := fun j => if j = i0 then y else v j
        have hv' : ∀ i j, v' i = v' j → i = j := by
          intro i j hij
          dsimp only [v'] at hij
          by_cases hi : i = i0 <;> by_cases hj : j = i0
          · rw [hi, hj]
          · simp only [hi, hj, ite_true, ite_false] at hij
            exact False.elim ((inImg_eq_false_iff v y).1 hnotv j hij.symm)
          · simp only [hi, hj, ite_true, ite_false] at hij
            exact False.elim ((inImg_eq_false_iff v y).1 hnotv i hij)
          · simp only [hi, hj, ite_false] at hij
            exact hv i j hij
        have hM' : ∀ j, A (u j) = true ∧ B (v' j) = true ∧ adj (u j) (v' j) = true := by
          intro j
          dsimp only [v']
          by_cases hj : j = i0
          · subst hj; simp only [ite_true]; rw [hui0]; exact ⟨(hM j).1 |> fun h => by rwa [hui0] at h, hBy, hadj⟩
          · simp only [hj, ite_false]; exact hM j
        have hnotv' : inImg v' (v i0) = false := by
          rw [inImg_eq_false_iff]
          intro j hj
          dsimp only [v'] at hj
          by_cases hjeq : j = i0
          · simp only [hjeq, ite_true] at hj
            exact (inImg_eq_false_iff v y).1 hnotv i0 hj.symm
          · simp only [hjeq, ite_false] at hj
            exact hjeq (hv j i0 hj)
        -- Monotonicity up to t0: for all s <= t0, reachA u v s z -> reachA u v' s z
        have hmono_mod : ∀ s : Nat, s ≤ t0 → ∀ z : Fin N,
            reachA A B adj u v s z = true → reachA A B adj u v' s z = true := by
          intro s
          induction s with
          | zero =>
            intro _ z hz; exact hz
          | succ s ihs =>
            intro hs z hz
            simp only [reachA, Bool.or_eq_true] at hz ⊢
            rcases hz with hz_prev | hz_step
            · left; exact ihs (Nat.le_of_succ_le hs) z hz_prev
            · right
              simp only [anyFin_eq_true_iff, Bool.and_eq_true] at hz_step ⊢
              obtain ⟨j, hjeq, hBvj, z', hz', hadjz'⟩ := hz_step
              have hjne : j ≠ i0 := by
                intro hji0
                subst hji0
                have hreach_s : reachB A B adj u v s (v j) = true := by
                  unfold reachB
                  simp only [Bool.and_eq_true, anyFin_eq_true_iff]
                  exact ⟨hBvj, z', hz', hadjz'⟩
                have hfalse := ht0_min s (by omega)
                rw [hfalse] at hreach_s; cases hreach_s
              refine ⟨j, hjeq, ?_, z', ihs (Nat.le_of_succ_le hs) z' hz', ?_⟩
              · dsimp only [v']; simp [hjne, hBvj]
              · dsimp only [v']; simp [hjne, hadjz']
        have ht0_reach' : reachB A B adj u v' t0 (v i0) = true := by
          unfold reachB at ht0_reach ⊢
          simp only [Bool.and_eq_true, anyFin_eq_true_iff] at ht0_reach ⊢
          obtain ⟨hBv, z, hz, hadjz⟩ := ht0_reach
          exact ⟨hBv, z, hmono_mod t0 (Nat.le_refl t0) z hz, hadjz⟩
        exact ih t0 ht0_le u v' hu hv' hM' (v i0) ht0_reach' hnotv'

/-- Konig's Theorem (Bipartite Matching / Vertex Cover Duality):
    For disjoint sets A, B in Fin N and any b >= 1, if there is no bipartite matching of size b,
    then there is a vertex cover C ⊆ A ∪ B of size <= b - 1. -/
theorem konig_bipartite (N b : Nat) (hb : b ≥ 1)
    (A B : Fin N → Bool)
    (adj : Fin N → Fin N → Bool)
    (hnomatch : ¬ HasBipMatching N A B adj b) :
    ∃ C : Fin N → Bool,
      countPred N C ≤ b - 1 ∧
      (∀ x, C x = true → A x = true ∨ B x = true) ∧
      (∀ x y, A x = true → B y = true → adj x y = true → C x = true ∨ C y = true) := by
  -- Find maximum matching size r < b
  have hex_max : ∀ (k : Nat), k ≤ b → HasBipMatching N A B adj 0 → ¬ HasBipMatching N A B adj k →
      ∃ r : Nat, r < k ∧ HasBipMatching N A B adj r ∧ ¬ HasBipMatching N A B adj (r + 1) := by
    intro k
    induction k with
    | zero => intro _ h0 hn0; exact False.elim (hn0 h0)
    | succ k ih =>
      intro hkb h0 hnk
      by_cases hk : HasBipMatching N A B adj k
      · exact ⟨k, Nat.lt_succ_self k, hk, hnk⟩
      · obtain ⟨r, hrk, hr, hnr⟩ := ih (Nat.le_of_succ_le hkb) h0 hk
        exact ⟨r, Nat.lt_succ_of_lt hrk, hr, hnr⟩
  have h0 : HasBipMatching N A B adj 0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
     fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨r, hrb, ⟨u, v, hu, hv, hM⟩, hmax⟩ := hex_max b (Nat.le_refl b) h0 hnomatch
  obtain ⟨t, hfix⟩ := reachA_fixpoint A B adj u v
  let R : Fin N → Bool := reachA A B adj u v t
  let T : Fin N → Bool := reachB A B adj u v t
  -- Every y in T must be matched in v (otherwise augment_from_reachB contradicts hmax)
  have hT_matched : ∀ y : Fin N, T y = true → inImg v y = true := by
    intro y hy
    cases hvy : inImg v y
    · exact False.elim (hmax (augment_from_reachB A B adj t u v hu hv hM y hy hvy))
    · rfl
  -- Define C = (matched vertices of A not in R) ∪ (matched vertices of B in T)
  let C : Fin N → Bool := fun x =>
    anyFin r (fun i => (decide (u i = x) && !R x) || (decide (v i = x) && T x))
  refine ⟨C, ?_, ?_, ?_⟩
  · -- |C| <= r <= b - 1: map each matching index i to at most one vertex of C
    -- Specifically, define f : Fin r -> Fin N choosing v i if T (v i) else u i
    let pick : Fin r → Fin N := fun i => if T (v i) then v i else u i
    have hC_sub : ∀ x : Fin N, C x = true → inImg pick x = true := by
      intro x hx
      unfold C at hx
      rw [anyFin_eq_true_iff] at hx
      obtain ⟨i, hi⟩ := hx
      rw [inImg_eq_true_iff]
      refine ⟨i, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi
      rcases hi with ⟨hueq, hRx⟩ | ⟨hveq, hTx⟩
      · have hui : u i = x := of_decide_eq_true hueq
        -- Show T (v i) = false (else by fixed point R (u i) = true, contradicting hRx)
        have hTvi : T (v i) = false := by
          cases htv : T (v i)
          · rfl
          · exfalso
            have hR1 : reachA A B adj u v (t + 1) (u i) = true := by
              simp only [reachA, Bool.or_eq_true]
              right
              rw [anyFin_eq_true_iff]
              refine ⟨i, ?_⟩
              unfold T reachB at htv
              simp [htv]
            rw [hfix (u i)] at hR1
            rw [hui] at hR1
            change R x = true at hR1
            rw [hRx] at hR1; cases hR1
        dsimp only [pick]
        simp [hTvi, hui]
      · have hvi : v i = x := of_decide_eq_true hveq
        dsimp only [pick]
        rw [hvi]
        simp [hTx]
    have hcnt_le : countPred N C ≤ countPred N (inImg pick) := countPred_mono N C (inImg pick) hC_sub
    have hcnt_img : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
      intro m
      induction m with
      | zero =>
        intro g
        have h0 : countPred N (inImg g) = 0 := by
          unfold countPred inImg
          have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) =
              sumFin N (fun _ => 0) := by
            apply sumFin_congr; intro x; simp [anyFin]
          rw [hcon, sumFin_const, Nat.mul_zero]
        omega
      | succ m ihm =>
        intro g
        let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
        have h1 := countPred_and_not_eq N (inImg g) xlast
        have h2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
          apply countPred_mono
          intro x hx
          simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
          obtain ⟨⟨i, hi⟩, hne⟩ := hx
          have hne' : x ≠ xlast := of_decide_eq_true hne
          have hlt : i.val < m := by
            by_cases h : i.val < m
            · exact h
            · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
              rw [heq] at hi
              exact False.elim (hne' hi.symm)
          exact ⟨⟨i.val, hlt⟩, hi⟩
        have h3 := ihm g'
        have hle1 : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
        omega
    have hle_r := hcnt_img r pick
    omega
  · -- C ⊆ A ∪ B
    intro x hx
    unfold C at hx
    rw [anyFin_eq_true_iff] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with ⟨hueq, _⟩ | ⟨hveq, _⟩
    · left; rw [← of_decide_eq_true hueq]; exact (hM i).1
    · right; rw [← of_decide_eq_true hveq]; exact (hM i).2.1
  · -- Vertex cover property
    intro x y hAx hBy hadj
    cases hRx : R x
    · -- x not in R => x not in R_0 => x is matched in u => x in C
      have hx_in_u : inImg u x = true := by
        cases hiu : inImg u x
        · exfalso
          have hR0 : reachA A B adj u v 0 x = true := by
            simp [reachA, hAx, hiu]
          have hRt := reachA_mono_le A B adj u v (Nat.zero_le t) x hR0
          change R x = true at hRt
          rw [hRx] at hRt; cases hRt
        · rfl
      obtain ⟨i, hi⟩ := (inImg_eq_true_iff u x).1 hx_in_u
      left
      unfold C
      rw [anyFin_eq_true_iff]
      refine ⟨i, ?_⟩
      simp [hi, hRx]
    · -- x in R => y in T => y is matched in v => y in C
      have hTy : T y = true := by
        unfold T reachB
        simp only [Bool.and_eq_true, anyFin_eq_true_iff]
        exact ⟨hBy, x, hRx, hadj⟩
      obtain ⟨i, hi⟩ := (inImg_eq_true_iff v y).1 (hT_matched y hTy)
      right
      unfold C
      rw [anyFin_eq_true_iff]
      refine ⟨i, ?_⟩
      simp [hi, hTy]

/-! ## Section 7: 2-Color Ramsey Upper Bound R(T_{a,b}, 2) <= 2*a - 1 and Main Gap Theorem -/

/-- Helper: build a monochromatic copy of T_{a,b} from center c, b disjoint arms (u, w),
    and a pool L of at least a - b color-neighbors of c disjoint from {c} ∪ u ∪ w. -/
theorem build_copy_from_arms {N a b : Nat} (col : Fin N → Fin N → Bool) (color : Bool)
    (c : Fin N) (u w : Fin b → Fin N)
    (hcu : ∀ i, c ≠ u i) (hcw : ∀ i, c ≠ w i)
    (hu_inj : ∀ i₁ i₂, u i₁ = u i₂ → i₁ = i₂)
    (hw_inj : ∀ i₁ i₂, w i₁ = w i₂ → i₁ = i₂)
    (huw : ∀ i₁ i₂, u i₁ ≠ w i₂)
    (hcol_arms : ∀ i, col c (u i) = color ∧ col (u i) (w i) = color)
    (L : Fin N → Bool)
    (hL_cnt : countPred N L ≥ a - b)
    (hL_ok : ∀ x, L x = true → x ≠ c ∧ (∀ i, x ≠ u i) ∧ (∀ i, x ≠ w i) ∧ col c x = color) :
    HasMonoCopy N a b col := by
  obtain ⟨l, hl_inj, hl_in⟩ := exists_inj_of_countPred N (a - b) L hL_cnt
  refine ⟨color, {
    c := c, u := u, w := w, l := l,
    c_ne_u := hcu, c_ne_w := hcw,
    c_ne_l := fun j h => (hL_ok (l j) (hl_in j)).1 h.symm,
    u_inj := hu_inj, w_inj := hw_inj, l_inj := hl_inj,
    u_ne_w := huw,
    u_ne_l := fun i j h => (hL_ok (l j) (hl_in j)).2.1 i h.symm,
    w_ne_l := fun i j h => (hL_ok (l j) (hl_in j)).2.2.1 i h.symm
  }, hcol_arms, fun j => (hL_ok (l j) (hl_in j)).2.2.2⟩

/-- Helper: build a monochromatic T_{a,b} in a complete bipartite graph between disjoint X and Y
    with center y ∈ Y and an extra set F of color-neighbors of y disjoint from {y} ∪ X. -/
theorem build_bipartite_copy {N a b : Nat} (col : Fin N → Fin N → Bool) (color : Bool)
    (hsym : ∀ x y, col x y = col y x)
    (X Y F : Fin N → Bool)
    (hXY_disj : ∀ x, !(X x && Y x) = true)
    (hXY_col : ∀ x y, X x = true → Y y = true → col x y = color)
    (y : Fin N) (hyY : Y y = true)
    (hF_ok : ∀ z, F z = true → z ≠ y ∧ X z = false ∧ col y z = color)
    (hX_ge : countPred N X ≥ b)
    (hY_rem : countPred N (fun z => Y z && !F z && decide (z ≠ y)) ≥ b)
    (hFX_ge : countPred N F + countPred N X ≥ a) :
    HasMonoCopy N a b col := by
  obtain ⟨u, hu_inj, hu_in⟩ := exists_inj_of_countPred N b X hX_ge
  obtain ⟨w, hw_inj, hw_in⟩ := exists_inj_of_countPred N b
    (fun z => Y z && !F z && decide (z ≠ y)) hY_rem
  let L : Fin N → Bool := fun z => F z || (X z && !inImg u z)
  have hFX_disj : ∀ z, !(F z && (X z && !inImg u z)) = true := by
    intro z
    cases hf : F z
    · simp
    · have hXf := (hF_ok z hf).2.1
      simp [hXf]
  have hL_cnt : countPred N L ≥ a - b := by
    have h1 := countPred_disjoint_or N F (fun z => X z && !inImg u z) hFX_disj
    have h2 := countPred_and_sub N X (inImg u)
    have h3 : countPred N (fun z => X z && inImg u z) ≤ b := by
      have hsub : countPred N (fun z => X z && inImg u z) ≤ countPred N (inImg u) :=
        countPred_mono N _ _ (fun z hz => by simp only [Bool.and_eq_true] at hz; exact hz.2)
      have himg : countPred N (inImg u) ≤ b := by
        -- Each of b elements contributes at most 1
        have hgen : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
          intro m
          induction m with
          | zero =>
            intro g
            have h0 : countPred N (inImg g) = 0 := by
              unfold countPred inImg
              have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) =
                  sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro x; simp [anyFin]
              rw [hcon, sumFin_const, Nat.mul_zero]
            omega
          | succ m ihm =>
            intro g
            let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
            have ha1 := countPred_and_not_eq N (inImg g) xlast
            have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
              apply countPred_mono
              intro x hx
              simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
              obtain ⟨⟨i, hi⟩, hne⟩ := hx
              have hne' : x ≠ xlast := of_decide_eq_true hne
              have hlt : i.val < m := by
                by_cases h : i.val < m
                · exact h
                · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                  rw [heq] at hi
                  exact False.elim (hne' hi.symm)
              exact ⟨⟨i.val, hlt⟩, hi⟩
            have ha3 := ihm g'
            have hle1 : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
            omega
        exact hgen b u
      omega
    change countPred N (fun z => F z || (X z && !inImg u z)) ≥ a - b
    omega
  apply build_copy_from_arms col color y u w
  · intro i heq
    have h1 := hXY_disj y
    have h2 : X y = true := by rw [heq]; exact hu_in i
    simp [h2, hyY] at h1
  · intro i heq
    have hw := hw_in i
    simp only [Bool.and_eq_true] at hw
    exact (of_decide_eq_true hw.2) heq.symm
  · exact hu_inj
  · exact hw_inj
  · intro i₁ i₂ heq
    have hw := hw_in i₂
    simp only [Bool.and_eq_true] at hw
    have hd := hXY_disj (u i₁)
    have hY : Y (u i₁) = true := by rw [heq]; exact hw.1.1
    simp [hu_in i₁, hY] at hd
  · intro i
    have hw := hw_in i
    simp only [Bool.and_eq_true] at hw
    constructor
    · rw [hsym]; exact hXY_col (u i) y (hu_in i) hyY
    · exact hXY_col (u i) (w i) (hu_in i) hw.1.1
  · exact hL_cnt
  · intro z hz
    dsimp only [L] at hz
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hz
    rcases hz with hFz | ⟨hXz, hnotu⟩
    · obtain ⟨hzy, hXf, hcol⟩ := hF_ok z hFz
      refine ⟨hzy, ?_, ?_, hcol⟩
      · intro i heq; rw [heq] at hXf; rw [hu_in i] at hXf; cases hXf
      · intro i heq
        have hw := hw_in i
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
        rw [← heq, hFz] at hw; cases hw.1.2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; subst heq; have hd := hXY_disj z; simp [hXz, hyY] at hd
      · intro i heq; exact (inImg_eq_false_iff u z).1 hnotu i heq.symm
      · intro i heq
        have hw := hw_in i
        simp only [Bool.and_eq_true] at hw
        have hd := hXY_disj z
        rw [← heq] at hw; simp [hXz, hw.1.1] at hd
      · rw [hsym]; exact hXY_col z y hXz hyY

/-- A matching of size r inside a single vertex set Z (all 2r endpoints distinct in Z). -/
def HasInternalMatching (N : Nat) (Z : Fin N → Bool) (adj : Fin N → Fin N → Bool) (r : Nat) : Prop :=
  ∃ (u w : Fin r → Fin N),
    (∀ i j, u i = u j → i = j) ∧
    (∀ i j, w i = w j → i = j) ∧
    (∀ i j, u i ≠ w j) ∧
    (∀ i, Z (u i) = true ∧ Z (w i) = true ∧ adj (u i) (w i) = true)

/-- Helper: in any set Z of size n >= 2*b with minimum internal degree >= n - b + 1,
    there is an internal matching of size b. -/
theorem matching_in_dense_set {N b : Nat} (_hb : b ≥ 1)
    (Z : Fin N → Bool) (adj : Fin N → Fin N → Bool)
    (_hsym : ∀ x y, adj x y = adj y x)
    (hn : countPred N Z ≥ 2 * b)
    (hdeg : ∀ x, Z x = true → countPred N (fun y => Z y && adj x y && decide (x ≠ y)) ≥ countPred N Z - b + 1) :
    HasInternalMatching N Z adj b := by
  by_cases hmatch : HasInternalMatching N Z adj b
  · exact hmatch
  · exfalso
    -- Find maximum r < b with an internal matching
    have hex_max : ∀ k : Nat, k ≤ b → HasInternalMatching N Z adj 0 → ¬ HasInternalMatching N Z adj k →
        ∃ r : Nat, r < k ∧ HasInternalMatching N Z adj r ∧ ¬ HasInternalMatching N Z adj (r + 1) := by
      intro k
      induction k with
      | zero => intro _ h0 hn0; exact False.elim (hn0 h0)
      | succ k ih =>
        intro hkb h0 hnk
        by_cases hk : HasInternalMatching N Z adj k
        · exact ⟨k, Nat.lt_succ_self k, hk, hnk⟩
        · obtain ⟨r, hrk, hr, hnr⟩ := ih (Nat.le_of_succ_le hkb) h0 hk
          exact ⟨r, Nat.lt_succ_of_lt hrk, hr, hnr⟩
    have h0 : HasInternalMatching N Z adj 0 :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
       fun i => Fin.elim0 i, fun i => Fin.elim0 i,
       fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨r, hrb, ⟨u, w, hu, hw, huw, hM⟩, hmax⟩ := hex_max b (Nat.le_refl b) h0 hmatch
    -- Count matched vertices: at most 2*r <= 2*b - 2, so at least 2 unmatched vertices in Z
    let matched : Fin N → Bool := fun x => inImg u x || inImg w x
    have hcnt_img : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
      intro m
      induction m with
      | zero =>
        intro g
        have h0' : countPred N (inImg g) = 0 := by
          unfold countPred inImg
          have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) =
              sumFin N (fun _ => 0) := by
            apply sumFin_congr; intro x; simp [anyFin]
          rw [hcon, sumFin_const, Nat.mul_zero]
        omega
      | succ m ihm =>
        intro g
        let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
        have ha1 := countPred_and_not_eq N (inImg g) xlast
        have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
          apply countPred_mono
          intro x hx
          simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
          obtain ⟨⟨i, hi⟩, hne⟩ := hx
          have hne' : x ≠ xlast := of_decide_eq_true hne
          have hlt : i.val < m := by
            by_cases h : i.val < m
            · exact h
            · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
              rw [heq] at hi
              exact False.elim (hne' hi.symm)
          exact ⟨⟨i.val, hlt⟩, hi⟩
        have ha3 := ihm g'
        have hle1 : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
        omega
    have hmatched_le : countPred N matched ≤ 2 * r := by
      have hdisj : ∀ x, !(inImg u x && inImg w x) = true := by
        intro x
        cases h1 : inImg u x
        · simp
        · cases h2 : inImg w x
          · simp
          · exfalso
            obtain ⟨i1, hi1⟩ := (inImg_eq_true_iff u x).1 h1
            obtain ⟨i2, hi2⟩ := (inImg_eq_true_iff w x).1 h2
            exact huw i1 i2 (hi1.trans hi2.symm)
      have hsum := countPred_disjoint_or N (inImg u) (inImg w) hdisj
      have h1 := hcnt_img r u
      have h2 := hcnt_img r w
      change countPred N (fun x => inImg u x || inImg w x) ≤ 2 * r
      omega
    have hunmatched_ge : countPred N (fun x => Z x && !matched x) ≥ 2 := by
      have hsub := countPred_and_sub N Z matched
      have hle : countPred N (fun x => Z x && matched x) ≤ countPred N matched :=
        countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
      omega
    obtain ⟨x0, y0, hxy_ne, hx0, hy0⟩ := countPred_ge_two_exists N (fun x => Z x && !matched x) hunmatched_ge
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx0 hy0
    obtain ⟨hx0Z, hx0_unm⟩ := hx0
    obtain ⟨hy0Z, hy0_unm⟩ := hy0
    have hx0_nu : inImg u x0 = false := by
      dsimp only [matched] at hx0_unm; cases h : inImg u x0 <;> simp [h] at hx0_unm ⊢
    have hx0_nw : inImg w x0 = false := by
      dsimp only [matched] at hx0_unm; cases h : inImg w x0 <;> simp [h] at hx0_unm ⊢
    have hy0_nu : inImg u y0 = false := by
      dsimp only [matched] at hy0_unm; cases h : inImg u y0 <;> simp [h] at hy0_unm ⊢
    have hy0_nw : inImg w y0 = false := by
      dsimp only [matched] at hy0_unm; cases h : inImg w y0 <;> simp [h] at hy0_unm ⊢
    -- Helper: no edge between two distinct unmatched vertices in Z
    have hno_unm_edge : ∀ a1 a2 : Fin N, a1 ≠ a2 → Z a1 = true → Z a2 = true →
        inImg u a1 = false → inImg w a1 = false → inImg u a2 = false → inImg w a2 = false →
        adj a1 a2 = false := by
      intro a1 a2 hne ha1Z ha2Z ha1u ha1w ha2u ha2w
      cases hadj : adj a1 a2
      · rfl
      · exfalso; apply hmax
        let u' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then u ⟨i.val, hi⟩ else a1
        let w' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then w ⟨i.val, hi⟩ else a2
        refine ⟨u', w', ?_, ?_, ?_, ?_⟩
        · intro i j hij; apply Fin.ext; dsimp only [u'] at hij
          by_cases hi : i.val < r <;> by_cases hj : j.val < r
          · simp only [hi, hj, dite_true] at hij
            exact congrArg (fun z : Fin r => z.val) (hu ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact False.elim ((inImg_eq_false_iff u a1).1 ha1u ⟨i.val, hi⟩ hij)
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact False.elim ((inImg_eq_false_iff u a1).1 ha1u ⟨j.val, hj⟩ hij.symm)
          · omega
        · intro i j hij; apply Fin.ext; dsimp only [w'] at hij
          by_cases hi : i.val < r <;> by_cases hj : j.val < r
          · simp only [hi, hj, dite_true] at hij
            exact congrArg (fun z : Fin r => z.val) (hw ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact False.elim ((inImg_eq_false_iff w a2).1 ha2w ⟨i.val, hi⟩ hij)
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact False.elim ((inImg_eq_false_iff w a2).1 ha2w ⟨j.val, hj⟩ hij.symm)
          · omega
        · intro i j hij; dsimp only [u', w'] at hij
          by_cases hi : i.val < r <;> by_cases hj : j.val < r
          · simp only [hi, hj, dite_true] at hij; exact huw ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact (inImg_eq_false_iff u a2).1 ha2u ⟨i.val, hi⟩ hij
          · simp only [hi, hj, dite_true, dite_false] at hij
            exact (inImg_eq_false_iff w a1).1 ha1w ⟨j.val, hj⟩ hij.symm
          · simp only [hi, hj, dite_false] at hij; exact hne hij
        · intro i; dsimp only [u', w']
          by_cases hi : i.val < r
          · simp only [hi, dite_true]; exact hM ⟨i.val, hi⟩
          · simp only [hi, dite_false]; exact ⟨ha1Z, ha2Z, hadj⟩
    -- Every neighbor of x0 in Z must be matched, and similarly for y0
    have hdeg_le : ∀ z : Fin N, Z z = true → inImg u z = false → inImg w z = false →
        countPred N (fun y => Z y && adj z y && decide (z ≠ y)) ≤
        sumFin r (fun i => (if adj z (u i) then 1 else 0) + (if adj z (w i) then 1 else 0)) := by
      intro z hzZ hzu hzw
      have hsub : countPred N (fun y => Z y && adj z y && decide (z ≠ y)) ≤
          countPred N (fun y => (inImg u y && adj z y) || (inImg w y && adj z y)) := by
        apply countPred_mono
        intro y hy
        simp only [Bool.and_eq_true] at hy
        obtain ⟨⟨hyZ, hadj⟩, hne⟩ := hy
        have hne' : z ≠ y := of_decide_eq_true hne
        simp only [Bool.or_eq_true, Bool.and_eq_true]
        cases hyu : inImg u y
        · cases hyw : inImg w y
          · exfalso
            have hf := hno_unm_edge z y hne' hzZ hyZ hzu hzw hyu hyw
            rw [hf] at hadj; cases hadj
          · right; exact ⟨rfl, hadj⟩
        · left; exact ⟨rfl, hadj⟩
      have hdisj : ∀ y, !((inImg u y && adj z y) && (inImg w y && adj z y)) = true := by
        intro y
        cases h1 : inImg u y
        · simp
        · cases h2 : inImg w y
          · simp
          · exfalso
            obtain ⟨i1, hi1⟩ := (inImg_eq_true_iff u y).1 h1
            obtain ⟨i2, hi2⟩ := (inImg_eq_true_iff w y).1 h2
            exact huw i1 i2 (hi1.trans hi2.symm)
      have hsplit := countPred_disjoint_or N (fun y => inImg u y && adj z y) (fun y => inImg w y && adj z y) hdisj
      have hbound_img : ∀ (g : Fin r → Fin N), (∀ i j, g i = g j → i = j) →
          countPred N (fun y => inImg g y && adj z y) ≤ sumFin r (fun i => if adj z (g i) then 1 else 0) := by
        intro g hg
        -- Since g is injective, every y in inImg g with adj z y corresponds to a unique i
        have hgen : ∀ (m : Nat) (f : Fin m → Fin N),
            countPred N (fun y => inImg f y && adj z y) ≤ sumFin m (fun i => if adj z (f i) then 1 else 0) := by
          intro m
          induction m with
          | zero =>
            intro f
            have h0' : countPred N (fun y => inImg f y && adj z y) = 0 := by
              unfold countPred inImg
              have hcon : sumFin N (fun y => if (anyFin 0 (fun i => decide (f i = y)) && adj z y) = true then 1 else 0) =
                  sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro y; simp [anyFin]
              rw [hcon, sumFin_const, Nat.mul_zero]
            simp [sumFin, h0']
          | succ m ihm =>
            intro f
            let f' : Fin m → Fin N := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            let xlast : Fin N := f ⟨m, Nat.lt_succ_self m⟩
            simp only [sumFin]
            have ha1 := countPred_and_not_eq N (fun y => inImg f y && adj z y) xlast
            have ha2 : countPred N (fun y => (inImg f y && adj z y) && decide (y ≠ xlast)) ≤
                countPred N (fun y => inImg f' y && adj z y) := by
              apply countPred_mono
              intro y hy
              simp only [Bool.and_eq_true, inImg_eq_true_iff] at hy ⊢
              obtain ⟨⟨⟨i, hi⟩, hadj⟩, hne⟩ := hy
              have hne' : y ≠ xlast := of_decide_eq_true hne
              have hlt : i.val < m := by
                by_cases h : i.val < m
                · exact h
                · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                  rw [heq] at hi; exact False.elim (hne' hi.symm)
              exact ⟨⟨⟨i.val, hlt⟩, hi⟩, hadj⟩
            have ha3 := ihm f'
            have hlast : (if (inImg f xlast && adj z xlast) = true then 1 else 0) ≤
                (if adj z xlast = true then 1 else 0) := by
              cases adj z xlast <;> cases inImg f xlast <;> decide
            have ha1' : countPred N (fun y => (inImg f y && adj z y) && decide (y ≠ xlast)) +
                (if (inImg f xlast && adj z xlast) = true then 1 else 0) =
                countPred N (fun y => inImg f y && adj z y) := ha1
            change countPred N (fun y => inImg f' y && adj z y) ≤
              sumFin m (fun i => if adj z (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true then 1 else 0) at ha3
            change (if (inImg f xlast && adj z xlast) = true then 1 else 0) ≤
              (if adj z (f ⟨m, Nat.lt_succ_self m⟩) = true then 1 else 0) at hlast
            omega
        exact hgen r g
      have h1 := hbound_img u hu
      have h2 := hbound_img w hw
      rw [sumFin_add]
      omega
    -- For each matching edge (u i, w i), at most 2 edges from {x0, y0} to {u i, w i}
    have hpair_le : ∀ i : Fin r,
        ((if adj x0 (u i) then 1 else 0) + (if adj x0 (w i) then 1 else 0)) +
        ((if adj y0 (u i) then 1 else 0) + (if adj y0 (w i) then 1 else 0)) ≤ 2 := by
      intro i
      -- Helper: if adj x0 a = true and adj y0 b = true where {a, b} = {u i, w i}, we get an (r+1)-matching!
      have hno_cross : ∀ (a1 a2 : Fin N),
          (a1 = u i ∧ a2 = w i) ∨ (a1 = w i ∧ a2 = u i) →
          adj x0 a1 = true → adj y0 a2 = true → False := by
        intro a1 a2 hpair h1 h2
        apply hmax
        -- Replace edge i (u i, w i) with (x0, a1) and append (y0, a2)
        let u' : Fin (r + 1) → Fin N := fun j =>
          if hj : j.val < r then
            if ⟨j.val, hj⟩ = i then x0 else u ⟨j.val, hj⟩
          else y0
        let w' : Fin (r + 1) → Fin N := fun j =>
          if hj : j.val < r then
            if ⟨j.val, hj⟩ = i then a1 else w ⟨j.val, hj⟩
          else a2
        have ha1Z : Z a1 = true := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hM i).1
          · exact (hM i).2.1
        have ha2Z : Z a2 = true := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hM i).2.1
          · exact (hM i).1
        have ha1_ne_a2 : a1 ≠ a2 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw i i
          · exact (huw i i).symm
        have ha1_ne_other_u : ∀ j : Fin r, j ≠ i → u j ≠ a1 := by
          intro j hji heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hji (hu j i heq)
          · exact huw j i heq
        have ha1_ne_other_w : ∀ j : Fin r, j ≠ i → w j ≠ a1 := by
          intro j hji heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw i j heq.symm
          · exact hji (hw j i heq)
        have ha2_ne_other_u : ∀ j : Fin r, j ≠ i → u j ≠ a2 := by
          intro j hji heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw j i heq
          · exact hji (hu j i heq)
        have ha2_ne_other_w : ∀ j : Fin r, j ≠ i → w j ≠ a2 := by
          intro j hji heq
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hji (hw j i heq)
          · exact huw i j heq.symm
        have hx0_ne_a1 : x0 ≠ a1 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((inImg_eq_false_iff u x0).1 hx0_nu i).symm
          · exact ((inImg_eq_false_iff w x0).1 hx0_nw i).symm
        have hx0_ne_a2 : x0 ≠ a2 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((inImg_eq_false_iff w x0).1 hx0_nw i).symm
          · exact ((inImg_eq_false_iff u x0).1 hx0_nu i).symm
        have hy0_ne_a1 : y0 ≠ a1 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((inImg_eq_false_iff u y0).1 hy0_nu i).symm
          · exact ((inImg_eq_false_iff w y0).1 hy0_nw i).symm
        have hy0_ne_a2 : y0 ≠ a2 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((inImg_eq_false_iff w y0).1 hy0_nw i).symm
          · exact ((inImg_eq_false_iff u y0).1 hy0_nu i).symm
        refine ⟨u', w', ?_, ?_, ?_, ?_⟩
        · intro j₁ j₂ hij; apply Fin.ext; dsimp only [u'] at hij
          by_cases h1' : j₁.val < r <;> by_cases h2' : j₂.val < r
          · simp only [h1', h2', dite_true] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i <;> by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · have hv1 : j₁.val = i.val := congrArg Fin.val e1
              have hv2 : j₂.val = i.val := congrArg Fin.val e2
              omega
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact False.elim ((inImg_eq_false_iff u x0).1 hx0_nu ⟨j₂.val, h2'⟩ hij.symm)
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact False.elim ((inImg_eq_false_iff u x0).1 hx0_nu ⟨j₁.val, h1'⟩ hij)
            · simp only [e1, e2, ite_false] at hij
              exact congrArg (fun z : Fin r => z.val) (hu ⟨j₁.val, h1'⟩ ⟨j₂.val, h2'⟩ hij)
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i
            · simp only [e1, ite_true] at hij; exact False.elim (hxy_ne hij)
            · simp only [e1, ite_false] at hij
              exact False.elim ((inImg_eq_false_iff u y0).1 hy0_nu ⟨j₁.val, h1'⟩ hij)
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · simp only [e2, ite_true] at hij; exact False.elim (hxy_ne hij.symm)
            · simp only [e2, ite_false] at hij
              exact False.elim ((inImg_eq_false_iff u y0).1 hy0_nu ⟨j₂.val, h2'⟩ hij.symm)
          · omega
        · intro j₁ j₂ hij; apply Fin.ext; dsimp only [w'] at hij
          by_cases h1' : j₁.val < r <;> by_cases h2' : j₂.val < r
          · simp only [h1', h2', dite_true] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i <;> by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · have hv1 : j₁.val = i.val := congrArg Fin.val e1
              have hv2 : j₂.val = i.val := congrArg Fin.val e2
              omega
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact False.elim (ha1_ne_other_w ⟨j₂.val, h2'⟩ e2 hij.symm)
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact False.elim (ha1_ne_other_w ⟨j₁.val, h1'⟩ e1 hij)
            · simp only [e1, e2, ite_false] at hij
              exact congrArg (fun z : Fin r => z.val) (hw ⟨j₁.val, h1'⟩ ⟨j₂.val, h2'⟩ hij)
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i
            · simp only [e1, ite_true] at hij; exact False.elim (ha1_ne_a2 hij)
            · simp only [e1, ite_false] at hij
              exact False.elim (ha2_ne_other_w ⟨j₁.val, h1'⟩ e1 hij)
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · simp only [e2, ite_true] at hij; exact False.elim (ha1_ne_a2 hij.symm)
            · simp only [e2, ite_false] at hij
              exact False.elim (ha2_ne_other_w ⟨j₂.val, h2'⟩ e2 hij.symm)
          · omega
        · intro j₁ j₂ hij; dsimp only [u', w'] at hij
          by_cases h1' : j₁.val < r <;> by_cases h2' : j₂.val < r
          · simp only [h1', h2', dite_true] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i <;> by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · simp only [e1, e2, ite_true] at hij; exact hx0_ne_a1 hij
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact (inImg_eq_false_iff w x0).1 hx0_nw ⟨j₂.val, h2'⟩ hij.symm
            · simp only [e1, e2, ite_true, ite_false] at hij
              exact ha1_ne_other_u ⟨j₁.val, h1'⟩ e1 hij
            · simp only [e1, e2, ite_false] at hij
              exact huw ⟨j₁.val, h1'⟩ ⟨j₂.val, h2'⟩ hij
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e1 : (⟨j₁.val, h1'⟩ : Fin r) = i
            · simp only [e1, ite_true] at hij; exact hx0_ne_a2 hij
            · simp only [e1, ite_false] at hij
              exact ha2_ne_other_u ⟨j₁.val, h1'⟩ e1 hij
          · simp only [h1', h2', dite_true, dite_false] at hij
            by_cases e2 : (⟨j₂.val, h2'⟩ : Fin r) = i
            · simp only [e2, ite_true] at hij; exact hy0_ne_a1 hij
            · simp only [e2, ite_false] at hij
              exact (inImg_eq_false_iff w y0).1 hy0_nw ⟨j₂.val, h2'⟩ hij.symm
          · simp only [h1', h2', dite_false] at hij; exact hy0_ne_a2 hij
        · intro j; dsimp only [u', w']
          by_cases hj : j.val < r
          · simp only [hj, dite_true]
            by_cases e : (⟨j.val, hj⟩ : Fin r) = i
            · simp only [e, ite_true]; exact ⟨hx0Z, ha1Z, h1⟩
            · simp only [e, ite_false]; exact hM ⟨j.val, hj⟩
          · simp only [hj, dite_false]; exact ⟨hy0Z, ha2Z, h2⟩
      cases hxu : adj x0 (u i) <;> cases hxw : adj x0 (w i) <;>
      cases hyu : adj y0 (u i) <;> cases hyw : adj y0 (w i)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact False.elim (hno_cross (w i) (u i) (Or.inr ⟨rfl, rfl⟩) hxw hyu)
      · exact False.elim (hno_cross (w i) (u i) (Or.inr ⟨rfl, rfl⟩) hxw hyu)
      · decide
      · exact False.elim (hno_cross (u i) (w i) (Or.inl ⟨rfl, rfl⟩) hxu hyw)
      · decide
      · exact False.elim (hno_cross (u i) (w i) (Or.inl ⟨rfl, rfl⟩) hxu hyw)
      · decide
      · exact False.elim (hno_cross (u i) (w i) (Or.inl ⟨rfl, rfl⟩) hxu hyw)
      · exact False.elim (hno_cross (w i) (u i) (Or.inr ⟨rfl, rfl⟩) hxw hyu)
      · exact False.elim (hno_cross (u i) (w i) (Or.inl ⟨rfl, rfl⟩) hxu hyw)
    have hsum_le : sumFin r (fun i => (if adj x0 (u i) then 1 else 0) + (if adj x0 (w i) then 1 else 0)) +
        sumFin r (fun i => (if adj y0 (u i) then 1 else 0) + (if adj y0 (w i) then 1 else 0)) ≤ 2 * r := by
      rw [← sumFin_add]
      have h := sumFin_le_sumFin r _ (fun _ => 2) hpair_le
      rw [sumFin_const] at h; omega
    have hdx := hdeg x0 hx0Z
    have hdy := hdeg y0 hy0Z
    have hdx_le := hdeg_le x0 hx0Z hx0_nu hx0_nw
    have hdy_le := hdeg_le y0 hy0Z hy0_nu hy0_nw
    omega

/-- Quadratic algebraic bound used in Lemma 5.2:
    For tau >= 1, h >= 2, tau + h <= b, p = tau + h - 1:
      tau*(tau+1) + h*h + (b - 1)*p <= 2*(b - 1)*(b - 1) + 2,
    with strict inequality unless tau = 1 and h = b - 1. -/
theorem quad_loss_bound (b tau h : Nat) (hb : b ≥ 5) (htau : tau ≥ 1) (hh : h ≥ 2)
    (hsum : tau + h ≤ b) :
    (tau * (tau + 1) + h * h + (b - 1) * (tau + h - 1) ≤ 2 * (b - 1) * (b - 1) + 2) ∧
    (tau * (tau + 1) + h * h + (b - 1) * (tau + h - 1) = 2 * (b - 1) * (b - 1) + 2 →
      tau = 1 ∧ h = b - 1) := by
  let s := tau + h
  have hs_ge : s ≥ 3 := by omega
  have hs_le : s ≤ b := hsum
  -- Exact identity 1: (tau - 1) * (2*h - 3) + (tau*(tau+1) + h*h) = s*s - 2*s + 3
  -- Avoid Nat subtraction by writing:
  --   (tau - 1)*(2*h - 3) + tau*(tau+1) + h*h + 2*s = s*s + 3
  have hid1 : (tau - 1) * (2 * h - 3) + (tau * (tau + 1) + h * h) + 2 * s = s * s + 3 := by
    have ht1 : tau = (tau - 1) + 1 := by omega
    have hh1 : 2 * h = (2 * h - 3) + 3 := by omega
    have hmul : s * s = tau * tau + 2 * (tau * h) + h * h := by
      dsimp only [s]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : h * tau = tau * h := Nat.mul_comm h tau
      omega
    have hexp : (tau - 1) * (2 * h - 3) + 3 * (tau - 1) + (2 * h - 3) + 3 = 2 * (tau * h) := by
      have h1 : (tau - 1) * (2 * h - 3) + (tau - 1) * 3 = (tau - 1) * (2 * h) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (tau - 1) * (2 * h) + 1 * (2 * h) = tau * (2 * h) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : tau * (2 * h) = 2 * (tau * h) := by
        rw [Nat.mul_left_comm]
      have h4 : (tau - 1) * 3 = 3 * (tau - 1) := Nat.mul_comm _ _
      rw [Nat.one_mul] at h2
      omega
    have htp : tau * (tau + 1) = tau * tau + tau := by rw [Nat.mul_add, Nat.mul_one]
    omega
  -- Exact identity 2: (b - s) * (2*b + s - 3) + (s*s - 2*s + 3 + (b-1)*(s-1)) = 2*(b-1)^2 + 2
  -- Avoid Nat subtraction:
  --   (b - s)*(2*b + s - 3) + s*s + 3 + (b - 1)*(s - 1) = 2*(b - 1)*(b - 1) + 2 + 2*s
  have hid2 : (b - s) * (2 * b + s - 3) + s * s + 3 + (b - 1) * (s - 1) =
      2 * (b - 1) * (b - 1) + 2 + 2 * s := by
    have hdiff_sq : (b - s) * (b + s) + s * s = b * b := by
      have h1 : (b - s) * b + (b - s) * s = (b - s) * (b + s) := (Nat.mul_add _ _ _).symm
      have h2 : (b - s) * b + s * b = b * b := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (b - s) * s + s * s = b * s := by
        rw [← Nat.add_mul]; congr 1; omega
      have h4 : s * b = b * s := Nat.mul_comm s b
      omega
    have hbm1_sq : (b - 1) * (b - 1) + 2 * b = b * b + 1 := by
      have h1 : (b - 1) * (b - 1) + (b - 1) = (b - 1) * b := by
        have := (Nat.mul_add (b - 1) (b - 1) 1).symm
        rw [Nat.mul_one] at this
        have hsub : (b - 1) + 1 = b := by omega
        rw [hsub] at this; exact this
      have h2 : (b - 1) * b + b = b * b := by
        have := (Nat.add_mul (b - 1) 1 b).symm
        rw [Nat.one_mul] at this
        have hsub : (b - 1) + 1 = b := by omega
        rw [hsub] at this; exact this
      omega
    have hbs_expand : (b - s) * (2 * b + s - 3) + (b - 1) * (s - 1) =
        (b - s) * (b + s) + (b - 1) * (b - 1) - 2 * (b - s) := by
      have h1 : (b - s) * (2 * b + s - 3) + (b - s) * 2 = (b - s) * (b + s) + (b - s) * (b - 1) := by
        rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
      have h2 : (b - s) * (b - 1) + (s - 1) * (b - 1) = (b - 1) * (b - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (b - 1) * (s - 1) = (s - 1) * (b - 1) := Nat.mul_comm _ _
      have h4 : (b - s) * 2 = 2 * (b - s) := Nat.mul_comm _ _
      omega
    have hle_2bs : 2 * (b - s) ≤ (b - s) * (b + s) + (b - 1) * (b - 1) := by
      have : 2 ≤ b + s := by omega
      have h1 := Nat.mul_le_mul_left (b - s) this
      have h2 : (b - s) * 2 = 2 * (b - s) := Nat.mul_comm _ _
      omega
    have hassoc : 2 * (b - 1) * (b - 1) = 2 * ((b - 1) * (b - 1)) := Nat.mul_assoc 2 (b - 1) (b - 1)
    omega
  have hse : s - 1 = tau + h - 1 := rfl
  rw [hse] at hid2
  constructor
  · omega
  · intro heq
    have hz1 : (tau - 1) * (2 * h - 3) = 0 := by omega
    have hz2 : (b - s) * (2 * b + s - 3) = 0 := by omega
    have htau1 : tau - 1 = 0 := by
      rcases Nat.mul_eq_zero.1 hz1 with h1 | h2
      · exact h1
      · omega
    have hbs0 : b - s = 0 := by
      rcases Nat.mul_eq_zero.1 hz2 with h1 | h2
      · exact h1
      · omega
    omega

/-- Helper: given a vertex z with >= a + b red neighbors in X ∪ Y (disjoint),
    where Δ(G_blue[X]) <= b - 2 and Δ(G_blue[Y]) <= b - 2,
    build a red copy of T_{a,b} centered at z. -/
theorem build_red_copy_from_high_deg {N a b : Nat} (hb : b ≥ 5) (ha : a ≥ 3 * b)
    (col : Fin N → Fin N → Bool) (hsym : ∀ x y, col x y = col y x)
    (X Y : Fin N → Bool) (hXY_disj : ∀ x, !(X x && Y x) = true)
    (z : Fin N) (hzX : X z = false) (hzY : Y z = false)
    (hblueX : ∀ x, X x = true → countPred N (fun x' => X x' && !col x x' && decide (x ≠ x')) ≤ b - 2)
    (hblueY : ∀ y, Y y = true → countPred N (fun y' => Y y' && !col y y' && decide (y ≠ y')) ≤ b - 2)
    (hdeg : countPred N (fun v => (X v || Y v) && col z v) ≥ a + b) :
    HasMonoCopy N a b col := by
  let ZX : Fin N → Bool := fun v => X v && col z v
  let ZY : Fin N → Bool := fun v => Y v && col z v
  have hZX_ZY_disj : ∀ v, !(ZX v && ZY v) = true := by
    intro v; dsimp only [ZX, ZY]
    have hd := hXY_disj v
    by_cases hx : X v = true <;> by_cases hy : Y v = true <;> simp [hx, hy] at hd ⊢
  have hsum_deg : countPred N ZX + countPred N ZY = countPred N (fun v => (X v || Y v) && col z v) := by
    have h1 := countPred_disjoint_or N ZX ZY hZX_ZY_disj
    have hcon : countPred N (fun v => ZX v || ZY v) = countPred N (fun v => (X v || Y v) && col z v) := by
      unfold countPred; apply sumFin_congr; intro v
      dsimp only [ZX, ZY]
      by_cases hx : X v = true <;> by_cases hy : Y v = true <;> by_cases hc : col z v = true <;> simp [hx, hy, hc]
    omega
  -- Choose Z = ZX or ZY of larger size (>= 2*b)
  have hchoose : ∃ Z : Fin N → Bool,
      (∀ v, Z v = true → (X v || Y v) = true ∧ col z v = true) ∧
      countPred N Z ≥ 2 * b ∧
      (∀ x, Z x = true → countPred N (fun y => Z y && col x y && decide (x ≠ y)) ≥ countPred N Z - b + 1) := by
    by_cases hcmp : countPred N ZX ≥ countPred N ZY
    · refine ⟨ZX, ?_, by omega, ?_⟩
      · intro v hv; simp only [ZX, Bool.and_eq_true] at hv; exact ⟨by simp [hv.1], hv.2⟩
      · intro x hx
        simp only [ZX, Bool.and_eq_true] at hx
        have hsub1 := countPred_and_not_eq N ZX x
        have hsub2 := countPred_and_sub N (fun y => ZX y && decide (y ≠ x)) (fun y => col x y)
        have hblue_le : countPred N (fun y => (ZX y && decide (y ≠ x)) && !col x y) ≤ b - 2 := by
          have hm : countPred N (fun y => (ZX y && decide (y ≠ x)) && !col x y) ≤
              countPred N (fun x' => X x' && !col x x' && decide (x ≠ x')) := by
            apply countPred_mono; intro y hy
            simp only [ZX, Bool.and_eq_true] at hy ⊢
            have hne : x ≠ y := (of_decide_eq_true hy.1.2).symm
            exact ⟨⟨hy.1.1.1, hy.2⟩, decide_eq_true hne⟩
          have hb' := hblueX x hx.1
          omega
        have hcon : countPred N (fun y => ZX y && col x y && decide (x ≠ y)) =
            countPred N (fun y => (ZX y && decide (y ≠ x)) && col x y) := by
          unfold countPred; apply sumFin_congr; intro y
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            cases ZX y <;> cases col x y <;> simp [hxy, hyx]
        have hxZX : ZX x = true := by simp [ZX, hx.1, hx.2]
        simp only [hxZX, ite_true] at hsub1
        omega
    · refine ⟨ZY, ?_, by omega, ?_⟩
      · intro v hv; simp only [ZY, Bool.and_eq_true] at hv; exact ⟨by simp [hv.1], hv.2⟩
      · intro y hy
        simp only [ZY, Bool.and_eq_true] at hy
        have hsub1 := countPred_and_not_eq N ZY y
        have hsub2 := countPred_and_sub N (fun y' => ZY y' && decide (y' ≠ y)) (fun y' => col y y')
        have hblue_le : countPred N (fun y' => (ZY y' && decide (y' ≠ y)) && !col y y') ≤ b - 2 := by
          have hm : countPred N (fun y' => (ZY y' && decide (y' ≠ y)) && !col y y') ≤
              countPred N (fun y' => Y y' && !col y y' && decide (y ≠ y')) := by
            apply countPred_mono; intro y' hy'
            simp only [ZY, Bool.and_eq_true] at hy' ⊢
            have hne : y ≠ y' := (of_decide_eq_true hy'.1.2).symm
            exact ⟨⟨hy'.1.1.1, hy'.2⟩, decide_eq_true hne⟩
          have hb' := hblueY y hy.1
          omega
        have hcon : countPred N (fun y' => ZY y' && col y y' && decide (y ≠ y')) =
            countPred N (fun y' => (ZY y' && decide (y' ≠ y)) && col y y') := by
          unfold countPred; apply sumFin_congr; intro y'
          by_cases hyy : y = y'
          · subst hyy; simp
          · have hyy' : y' ≠ y := Ne.symm hyy
            cases ZY y' <;> cases col y y' <;> simp [hyy, hyy']
        have hyZY : ZY y = true := by simp [ZY, hy.1, hy.2]
        simp only [hyZY, ite_true] at hsub1
        omega
  obtain ⟨Z, hZ_sub, hZ_ge, hZ_deg⟩ := hchoose
  obtain ⟨u, w, hu, hw, huw, hM⟩ := matching_in_dense_set (by omega) Z col hsym hZ_ge hZ_deg
  -- Remaining red neighbors of z in X ∪ Y outside u ∪ w: at least (a + b) - 2*b = a - b
  let Nz : Fin N → Bool := fun v => (X v || Y v) && col z v
  let used : Fin N → Bool := fun v => inImg u v || inImg w v
  let L : Fin N → Bool := fun v => Nz v && !used v
  have hcnt_img : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
    intro m; induction m with
    | zero =>
      intro g
      have h0 : countPred N (inImg g) = 0 := by
        unfold countPred inImg
        have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
          apply sumFin_congr; intro x; simp [anyFin]
        rw [hcon, sumFin_const, Nat.mul_zero]
      omega
    | succ m ihm =>
      intro g
      let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
      have ha1 := countPred_and_not_eq N (inImg g) xlast
      have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
        apply countPred_mono; intro x hx
        simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
        obtain ⟨⟨i, hi⟩, hne⟩ := hx
        have hne' : x ≠ xlast := of_decide_eq_true hne
        have hlt : i.val < m := by
          by_cases h : i.val < m
          · exact h
          · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
            rw [heq] at hi; exact False.elim (hne' hi.symm)
        exact ⟨⟨i.val, hlt⟩, hi⟩
      have ha3 := ihm g'
      have hle1 : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
      omega
  have hL_cnt : countPred N L ≥ a - b := by
    have h1 := countPred_and_sub N Nz used
    have h2 : countPred N (fun v => Nz v && used v) ≤ countPred N used :=
      countPred_mono N _ _ (fun v hv => by simp only [Bool.and_eq_true] at hv; exact hv.2)
    have hdisj : ∀ v, !(inImg u v && inImg w v) = true := by
      intro v
      cases h1' : inImg u v
      · simp
      · cases h2' : inImg w v
        · simp
        · exfalso
          obtain ⟨i1, hi1⟩ := (inImg_eq_true_iff u v).1 h1'
          obtain ⟨i2, hi2⟩ := (inImg_eq_true_iff w v).1 h2'
          exact huw i1 i2 (hi1.trans hi2.symm)
    have h3 := countPred_disjoint_or N (inImg u) (inImg w) hdisj
    have h4 := hcnt_img b u
    have h5 := hcnt_img b w
    change countPred N used = countPred N (inImg u) + countPred N (inImg w) at h3
    change countPred N Nz ≥ a + b at hdeg
    change countPred N (fun v => Nz v && !used v) ≥ a - b
    omega
  apply build_copy_from_arms col true z u w
  · intro i heq; have h1 := (hZ_sub (u i) (hM i).1).1; rw [← heq] at h1; simp [hzX, hzY] at h1
  · intro i heq; have h1 := (hZ_sub (w i) (hM i).2.1).1; rw [← heq] at h1; simp [hzX, hzY] at h1
  · exact hu
  · exact hw
  · exact huw
  · intro i; exact ⟨(hZ_sub (u i) (hM i).1).2, (hM i).2.2⟩
  · exact hL_cnt
  · intro v hv
    simp only [L, Nz, used, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hv
    obtain ⟨⟨hXYv, hcolzv⟩, hnu, hnw⟩ := hv
    refine ⟨?_, ?_, ?_, hcolzv⟩
    · intro heq; subst heq; simp [hzX, hzY] at hXYv
    · intro i heq; exact (inImg_eq_false_iff u v).1 hnu i heq.symm
    · intro i heq; exact (inImg_eq_false_iff w v).1 hnw i heq.symm

/-- Lemma 5.2 of Chi-He-Sun (completely self-contained):
    For b >= 5, a >= 2*(b-1)^2 + 2, symmetric col on Fin (2*a - 1),
    if v has red degree a + k with 0 <= k <= b - 1 and there is no red matching of size b
    between A = N_red(v) and B = N_blue(v), then col has a monochromatic copy of T_{a,b}. -/
theorem lemma_cover_case (a b k : Nat) (hb : b ≥ 5) (ha : a ≥ 2 * (b - 1) * (b - 1) + 2)
    (hk : k ≤ b - 1)
    (col : Fin (2 * a - 1) → Fin (2 * a - 1) → Bool)
    (hsym : ∀ x y, col x y = col y x)
    (v : Fin (2 * a - 1))
    (hv_deg : countPred (2 * a - 1) (fun x => col v x && decide (x ≠ v)) = a + k)
    (hnomatch : ¬ HasBipMatching (2 * a - 1)
      (fun x => col v x && decide (x ≠ v))
      (fun x => !col v x && decide (x ≠ v)) col b) :
    HasMonoCopy (2 * a - 1) a b col := by
  let N := 2 * a - 1
  have ha_ge_3b : a ≥ 3 * b + 1 := by
    have h1 : (b - 1) * (b - 1) ≥ 4 * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega)
    have h2 : 2 * (b - 1) * (b - 1) = 2 * ((b - 1) * (b - 1)) := Nat.mul_assoc 2 (b - 1) (b - 1)
    omega
  let A : Fin N → Bool := fun x => col v x && decide (x ≠ v)
  let B : Fin N → Bool := fun x => !col v x && decide (x ≠ v)
  have hAB_disj : ∀ x, !(A x && B x) = true := by
    intro x; dsimp only [A, B]; by_cases hc : col v x = true <;> simp [hc]
  have hA_cnt : countPred N A = a + k := hv_deg
  have hB_cnt : countPred N B = a - 2 - k := by
    have h1 := countPred_and_sub N (fun x => decide (x ≠ v)) (fun x => col v x)
    have h2 : countPred N (fun x => decide (x ≠ v)) = N - 1 := by
      have h3 := countPred_add_compl N (fun x => decide (x = v))
      have h4 := countPred_single_eq N v
      have hcon : countPred N (fun x => !decide (x = v)) = countPred N (fun x => decide (x ≠ v)) := by
        unfold countPred; apply sumFin_congr; intro x
        by_cases hxv : x = v <;> simp [hxv]
      omega
    have hcA : countPred N (fun x => decide (x ≠ v) && col v x) = countPred N A := by
      unfold countPred; apply sumFin_congr; intro x; dsimp only [A]
      by_cases h1' : x = v <;> by_cases h2' : col v x = true <;> simp [h1', h2']
    have hcB : countPred N (fun x => decide (x ≠ v) && !col v x) = countPred N B := by
      unfold countPred; apply sumFin_congr; intro x; dsimp only [B]
      by_cases h1' : x = v <;> by_cases h2' : col v x = true <;> simp [h1', h2']
    omega
  obtain ⟨C, hC_le, hC_sub, hC_cov⟩ := konig_bipartite N b (by omega) A B col hnomatch
  let p := countPred N C
  have hp_le : p ≤ b - 1 := hC_le
  have hCv : C v = false := by
    cases h : C v
    · rfl
    · exfalso; rcases hC_sub v h with hA | hB
      · simp [A] at hA
      · simp [B] at hB
  let X : Fin N → Bool := fun x => A x && !C x
  let Y : Fin N → Bool := fun x => B x && !C x
  have hXY_disj : ∀ x, !(X x && Y x) = true := by
    intro x; dsimp only [X, Y]; have := hAB_disj x
    by_cases hA : A x = true <;> by_cases hB : B x = true <;> simp [hA, hB] at this ⊢
  have hXY_blue : ∀ x y, X x = true → Y y = true → col x y = false := by
    intro x y hx hy
    simp only [X, Y, Bool.and_eq_true, Bool.not_eq_true'] at hx hy
    cases hcol : col x y
    · rfl
    · exfalso
      rcases hC_cov x y hx.1 hy.1 hcol with hCx | hCy
      · rw [hCx] at hx; cases hx.2
      · rw [hCy] at hy; cases hy.2
  have hXY_sum : countPred N X + countPred N Y + p = 2 * a - 2 := by
    have h1 := countPred_and_sub N A C
    have h2 := countPred_and_sub N B C
    have hAC_BC_disj : ∀ x, !((A x && C x) && (B x && C x)) = true := by
      intro x; have := hAB_disj x
      by_cases hA : A x = true <;> by_cases hB : B x = true <;> simp [hA, hB] at this ⊢
    have h3 := countPred_disjoint_or N (fun x => A x && C x) (fun x => B x && C x) hAC_BC_disj
    have h4 : countPred N (fun x => (A x && C x) || (B x && C x)) = p := by
      unfold p countPred; apply sumFin_congr; intro x
      by_cases hCx : C x = true
      · rcases hC_sub x hCx with hAx | hBx
        · simp [hCx, hAx]
        · simp [hCx, hBx]
      · simp [hCx]
    change countPred N (fun x => A x && !C x) + countPred N (fun x => B x && !C x) + p = 2 * a - 2
    omega
  -- Case 1: |X| >= a - 1 => immediate blue copy of T_{a,b} using center in Y and F = {v}
  by_cases hX_big : countPred N X ≥ a - 1
  · have hY_ge : countPred N Y ≥ b + 1 := by
      have h1 := countPred_and_sub N B C
      have h2 : countPred N (fun x => B x && C x) ≤ p :=
        countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
      change countPred N (fun x => B x && !C x) ≥ b + 1
      omega
    obtain ⟨y, hyY⟩ := countPred_pos_exists N Y (by omega)
    let F : Fin N → Bool := fun z => decide (z = v)
    have hF_cnt : countPred N F = 1 := countPred_single_eq N v
    have hY_rem : countPred N (fun z => Y z && !F z && decide (z ≠ y)) ≥ b := by
      have h1 := countPred_and_not_eq N Y y
      have hcon : countPred N (fun z => Y z && !F z && decide (z ≠ y)) =
          countPred N (fun z => Y z && decide (z ≠ y)) := by
        unfold countPred; apply sumFin_congr; intro z
        by_cases hzv : z = v
        · subst hzv; simp [Y, B]
        · simp [F, hzv]
      rw [hcon]
      simp only [hyY, ite_true] at h1
      omega
    exact build_bipartite_copy col false hsym X Y F hXY_disj hXY_blue y hyY
      (fun z hz => by
        have hzv : z = v := of_decide_eq_true hz
        subst hzv
        refine ⟨?_, ?_, ?_⟩
        · intro hvy; rw [← hvy] at hyY; simp [Y, B] at hyY
        · simp [X, A]
        · rw [hsym]; simp only [Y, B, Bool.and_eq_true, Bool.not_eq_true'] at hyY; exact hyY.1.1)
      (by change countPred N X ≥ b; omega) hY_rem (by change countPred N F + countPred N X ≥ a; omega)
  · -- Case 2: |X| <= a - 2
    let tau := a - 1 - countPred N X
    let h := a - countPred N Y
    have htau_ge : tau ≥ 1 := by omega
    have hY_le : countPred N Y ≤ a - 2 := by
      have h1 : countPred N Y ≤ countPred N B :=
        countPred_mono N Y B (fun x hx => by simp only [Y, Bool.and_eq_true] at hx; exact hx.1)
      omega
    have hh_ge : h ≥ 2 := by omega
    have hp_eq : p = tau + h - 1 := by omega
    have hsum_le : tau + h ≤ b := by omega
    have hX_ge_b : countPred N X ≥ b := by omega
    have hY_ge_b : countPred N Y ≥ b := by omega
    -- If there is a monochromatic copy we are done; assume none to derive bounds
    by_cases hmono : HasMonoCopy N a b col
    · exact hmono
    · exfalso
      -- Bound (5.1): for every y in Y, blue degree in C ∪ (Y \ {y}) is <= tau - 1
      have hy_blue : ∀ y : Fin N, Y y = true →
          countPred N (fun z => (C z || (Y z && decide (z ≠ y))) && !col y z) ≤ tau - 1 := by
        intro y hyY
        by_cases hle : countPred N (fun z => (C z || (Y z && decide (z ≠ y))) && !col y z) ≤ tau - 1
        · exact hle
        · exfalso; apply hmono
          have hge : countPred N (fun z => (C z || (Y z && decide (z ≠ y))) && !col y z) ≥ tau := by omega
          obtain ⟨f, hf_inj, hf_in⟩ := exists_inj_of_countPred N tau _ hge
          let F : Fin N → Bool := fun z => inImg f z || decide (z = v)
          have hF_cnt : countPred N F = tau + 1 := by
            have hv_notin : inImg f v = false := by
              rw [inImg_eq_false_iff]; intro i hi
              have hfi := hf_in i; rw [hi] at hfi
              simp only [Bool.and_eq_true, Bool.or_eq_true, hCv, Y, B] at hfi
              simp at hfi
            have hdisj : ∀ z, !(inImg f z && decide (z = v)) = true := by
              intro z; by_cases hzv : z = v
              · subst hzv; simp [hv_notin]
              · simp [hzv]
            have h1 := countPred_disjoint_or N (inImg f) (fun z => decide (z = v)) hdisj
            have h2 : countPred N (inImg f) = tau := by
              have hle1 : countPred tau (fun i => inImg f (f i)) ≤ countPred N (inImg f) :=
                countPred_inj_le f hf_inj (inImg f)
              have heq1 : countPred tau (fun i => inImg f (f i)) = tau := by
                unfold countPred
                have hcon : sumFin tau (fun i => if inImg f (f i) then 1 else 0) = sumFin tau (fun _ => 1) := by
                  apply sumFin_congr; intro i
                  have : inImg f (f i) = true := (inImg_eq_true_iff f (f i)).2 ⟨i, rfl⟩
                  simp [this]
                rw [hcon, sumFin_const, Nat.mul_one]
              have hle2 : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
                intro m; induction m with
                | zero =>
                  intro g; unfold countPred inImg
                  have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                    apply sumFin_congr; intro x; simp [anyFin]
                  rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
                | succ m ihm =>
                  intro g
                  let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                  let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
                  have ha1 := countPred_and_not_eq N (inImg g) xlast
                  have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                    apply countPred_mono; intro x hx
                    simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                    obtain ⟨⟨i, hi⟩, hne⟩ := hx
                    have hne' : x ≠ xlast := of_decide_eq_true hne
                    have hlt : i.val < m := by
                      by_cases h' : i.val < m
                      · exact h'
                      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                        rw [heq] at hi; exact False.elim (hne' hi.symm)
                    exact ⟨⟨i.val, hlt⟩, hi⟩
                  have ha3 := ihm g'
                  have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
                  omega
              have := hle2 tau f
              omega
            have h3 := countPred_single_eq N v
            change countPred N (fun z => inImg f z || decide (z = v)) = tau + 1
            omega
          have hY_rem : countPred N (fun z => Y z && !F z && decide (z ≠ y)) ≥ b := by
            have h1 := countPred_and_not_eq N Y y
            have h2 := countPred_and_sub N (fun z => Y z && decide (z ≠ y)) F
            have h3 : countPred N (fun z => (Y z && decide (z ≠ y)) && F z) ≤ countPred N F :=
              countPred_mono N _ _ (fun z hz => by simp only [Bool.and_eq_true] at hz; exact hz.2)
            have hcon : countPred N (fun z => Y z && !F z && decide (z ≠ y)) =
                countPred N (fun z => (Y z && decide (z ≠ y)) && !F z) := by
              unfold countPred; apply sumFin_congr; intro z
              by_cases h1' : Y z = true <;> by_cases h2' : F z = true <;> by_cases h3' : z ≠ y <;> simp [h1', h2', h3']
            simp only [hyY, ite_true] at h1
            omega
          exact build_bipartite_copy col false hsym X Y F hXY_disj hXY_blue y hyY
            (fun z hz => by
              dsimp only [F] at hz
              simp only [Bool.or_eq_true, inImg_eq_true_iff] at hz
              rcases hz with ⟨i, hi⟩ | hzv
              · have hfi := hf_in i; rw [hi] at hfi
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfi
                obtain ⟨hCY, hblue⟩ := hfi
                refine ⟨?_, ?_, hblue⟩
                · intro hzy; subst hzy
                  rcases hCY with hCz | ⟨_, hne⟩
                  · simp only [Y, Bool.and_eq_true, Bool.not_eq_true'] at hyY; rw [hCz] at hyY; cases hyY.2
                  · exact (of_decide_eq_true hne) rfl
                · rcases hCY with hCz | ⟨hYz, _⟩
                  · simp [X, hCz]
                  · have hd := hXY_disj z; cases hXz : X z <;> simp [hXz, hYz] at hd ⊢
              · have hzv' : z = v := of_decide_eq_true hzv; subst hzv'
                refine ⟨?_, by simp [X, A], ?_⟩
                · intro hvy; rw [← hvy] at hyY; simp [Y, B] at hyY
                · rw [hsym]; simp only [Y, B, Bool.and_eq_true, Bool.not_eq_true'] at hyY; exact hyY.1.1)
            hX_ge_b hY_rem (by change countPred N F + countPred N X ≥ a; dsimp only [tau] at hF_cnt; omega)
      -- Bound (5.2): for every x in X, blue degree in C ∪ (X \ {x}) is <= h - 1
      have hx_blue : ∀ x : Fin N, X x = true →
          countPred N (fun z => (C z || (X z && decide (z ≠ x))) && !col x z) ≤ h - 1 := by
        intro x hxX
        by_cases hle : countPred N (fun z => (C z || (X z && decide (z ≠ x))) && !col x z) ≤ h - 1
        · exact hle
        · exfalso; apply hmono
          have hge : countPred N (fun z => (C z || (X z && decide (z ≠ x))) && !col x z) ≥ h := by omega
          obtain ⟨f, hf_inj, hf_in⟩ := exists_inj_of_countPred N h _ hge
          let F : Fin N → Bool := inImg f
          have hF_cnt : countPred N F = h := by
            have hle1 : countPred h (fun i => F (f i)) ≤ countPred N F :=
              countPred_inj_le f hf_inj F
            have heq1 : countPred h (fun i => F (f i)) = h := by
              unfold countPred
              have hcon : sumFin h (fun i => if F (f i) then 1 else 0) = sumFin h (fun _ => 1) := by
                apply sumFin_congr; intro i
                have : F (f i) = true := (inImg_eq_true_iff f (f i)).2 ⟨i, rfl⟩
                simp [this]
              rw [hcon, sumFin_const, Nat.mul_one]
            have hle2 : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
              intro m; induction m with
              | zero =>
                intro g; unfold countPred inImg
                have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                  apply sumFin_congr; intro x; simp [anyFin]
                rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
              | succ m ihm =>
                intro g
                let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
                have ha1 := countPred_and_not_eq N (inImg g) xlast
                have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                  apply countPred_mono; intro x hx
                  simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                  obtain ⟨⟨i, hi⟩, hne⟩ := hx
                  have hne' : x ≠ xlast := of_decide_eq_true hne
                  have hlt : i.val < m := by
                    by_cases h' : i.val < m
                    · exact h'
                    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                      rw [heq] at hi; exact False.elim (hne' hi.symm)
                  exact ⟨⟨i.val, hlt⟩, hi⟩
                have ha3 := ihm g'
                have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
                omega
            have hle2' : countPred N F ≤ h := hle2 h f
            omega
          have hX_rem : countPred N (fun z => X z && !F z && decide (z ≠ x)) ≥ b := by
            have h1 := countPred_and_not_eq N X x
            have h2 := countPred_and_sub N (fun z => X z && decide (z ≠ x)) F
            have h3 : countPred N (fun z => (X z && decide (z ≠ x)) && F z) ≤ countPred N F :=
              countPred_mono N _ _ (fun z hz => by simp only [Bool.and_eq_true] at hz; exact hz.2)
            have hcon : countPred N (fun z => X z && !F z && decide (z ≠ x)) =
                countPred N (fun z => (X z && decide (z ≠ x)) && !F z) := by
              unfold countPred; apply sumFin_congr; intro z
              by_cases h1' : X z = true <;> by_cases h2' : F z = true <;> by_cases h3' : z ≠ x <;> simp [h1', h2', h3']
            simp only [hxX, ite_true] at h1
            omega
          exact build_bipartite_copy col false hsym Y X F
            (fun z => by have := hXY_disj z; by_cases h1' : X z = true <;> by_cases h2' : Y z = true <;> simp [h1', h2'] at this ⊢)
            (fun y' x' hy' hx' => by rw [hsym]; exact hXY_blue x' y' hx' hy')
            x hxX
            (fun z hz => by
              obtain ⟨i, hi⟩ := (inImg_eq_true_iff f z).1 hz
              have hfi := hf_in i; rw [hi] at hfi
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfi
              obtain ⟨hCX, hblue⟩ := hfi
              refine ⟨?_, ?_, hblue⟩
              · intro hzx; subst hzx
                rcases hCX with hCz | ⟨_, hne⟩
                · simp only [X, Bool.and_eq_true, Bool.not_eq_true'] at hxX; rw [hCz] at hxX; cases hxX.2
                · exact (of_decide_eq_true hne) rfl
              · rcases hCX with hCz | ⟨hXz, _⟩
                · simp [Y, hCz]
                · have hd := hXY_disj z; cases hYz : Y z <;> simp [hXz, hYz] at hd ⊢)
            hY_ge_b hX_rem (by change countPred N F + countPred N Y ≥ a; dsimp only [h] at hF_cnt; omega)
      -- Consequences: Δ(G_blue[X]) <= h - 1 <= b - 2, Δ(G_blue[Y]) <= tau - 1 <= b - 2,
      -- d_red(x, C) >= tau for x in X, d_red(y, C) >= h for y in Y
      have hblueX_le : ∀ x, X x = true → countPred N (fun x' => X x' && !col x x' && decide (x ≠ x')) ≤ b - 2 := by
        intro x hxX
        have h1 := hx_blue x hxX
        have hm : countPred N (fun x' => X x' && !col x x' && decide (x ≠ x')) ≤
            countPred N (fun z => (C z || (X z && decide (z ≠ x))) && !col x z) := by
          apply countPred_mono; intro z hz
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz ⊢
          exact ⟨Or.inr ⟨hz.1.1, decide_eq_true (of_decide_eq_true hz.2).symm⟩, hz.1.2⟩
        omega
      have hblueY_le : ∀ y, Y y = true → countPred N (fun y' => Y y' && !col y y' && decide (y ≠ y')) ≤ b - 2 := by
        intro y hyY
        have h1 := hy_blue y hyY
        have hm : countPred N (fun y' => Y y' && !col y y' && decide (y ≠ y')) ≤
            countPred N (fun z => (C z || (Y z && decide (z ≠ y))) && !col y z) := by
          apply countPred_mono; intro z hz
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz ⊢
          exact ⟨Or.inr ⟨hz.1.1, decide_eq_true (of_decide_eq_true hz.2).symm⟩, hz.1.2⟩
        omega
      have hred_xC : ∀ x, X x = true → countPred N (fun z => C z && col x z) ≥ tau := by
        intro x hxX
        have h1 := countPred_and_sub N C (fun z => col x z)
        have h2 : countPred N (fun z => C z && !col x z) ≤ h - 1 := by
          have hm : countPred N (fun z => C z && !col x z) ≤
              countPred N (fun z => (C z || (X z && decide (z ≠ x))) && !col x z) := by
            apply countPred_mono; intro z hz
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hz ⊢
            exact ⟨Or.inl hz.1, hz.2⟩
          have := hx_blue x hxX
          omega
        omega
      have hred_yC : ∀ y, Y y = true → countPred N (fun z => C z && col y z) ≥ h := by
        intro y hyY
        have h1 := countPred_and_sub N C (fun z => col y z)
        have h2 : countPred N (fun z => C z && !col y z) ≤ tau - 1 := by
          have hm : countPred N (fun z => C z && !col y z) ≤
              countPred N (fun z => (C z || (Y z && decide (z ≠ y))) && !col y z) := by
            apply countPred_mono; intro z hz
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hz ⊢
            exact ⟨Or.inl hz.1, hz.2⟩
          have := hy_blue y hyY
          omega
        omega
      -- Double count e_red(C, X ∪ Y)
      have he_red_ge : sumFin N (fun z => if C z then countPred N (fun w => (X w || Y w) && col z w) else 0) ≥
          tau * countPred N X + h * countPred N Y := by
        have hcomm : sumFin N (fun z => if C z then countPred N (fun w => (X w || Y w) && col z w) else 0) =
            sumFin N (fun w => if X w || Y w then countPred N (fun z => C z && col w z) else 0) := by
          have hL : sumFin N (fun z => if C z then countPred N (fun w => (X w || Y w) && col z w) else 0) =
              sumFin N (fun z => sumFin N (fun w => if C z && (X w || Y w) && col z w then 1 else 0)) := by
            apply sumFin_congr; intro z
            cases hCz : C z
            · simp only [Bool.false_eq_true, ite_false]
              have h0 : sumFin N (fun w => if (false && (X w || Y w) && col z w) = true then 1 else 0) = sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro w; simp
              rw [h0, sumFin_const, Nat.mul_zero]
            · simp only [ite_true]; unfold countPred; apply sumFin_congr; intro w; simp
          have hR : sumFin N (fun w => if X w || Y w then countPred N (fun z => C z && col w z) else 0) =
              sumFin N (fun w => sumFin N (fun z => if C z && (X w || Y w) && col z w then 1 else 0)) := by
            apply sumFin_congr; intro w
            cases hXYw : X w || Y w
            · simp only [Bool.false_eq_true, ite_false]
              have h0 : sumFin N (fun z => if (C z && false && col z w) = true then 1 else 0) = sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro z; simp
              rw [h0, sumFin_const, Nat.mul_zero]
            · simp only [ite_true]; unfold countPred; apply sumFin_congr; intro z
              by_cases h1' : C z = true <;> by_cases h2' : col w z = true <;> simp [h1', h2', hsym z w]
          rw [hL, hR, sumFin_comm]
        rw [hcomm]
        have hsplit : sumFin N (fun w => if X w || Y w then countPred N (fun z => C z && col w z) else 0) =
            sumFin N (fun w => if X w then countPred N (fun z => C z && col w z) else 0) +
            sumFin N (fun w => if Y w then countPred N (fun z => C z && col w z) else 0) := by
          rw [← sumFin_add]; apply sumFin_congr; intro w
          have hd := hXY_disj w
          cases hXw : X w <;> cases hYw : Y w <;> simp [hXw, hYw] at hd ⊢
        rw [hsplit]
        have hXsum : sumFin N (fun w => if X w then countPred N (fun z => C z && col w z) else 0) ≥
            tau * countPred N X := by
          unfold countPred; rw [← sumFin_mul_const]
          apply sumFin_le_sumFin; intro w
          cases hXw : X w
          · simp
          · simp only [ite_true, Nat.mul_one]; exact hred_xC w hXw
        have hYsum : sumFin N (fun w => if Y w then countPred N (fun z => C z && col w z) else 0) ≥
            h * countPred N Y := by
          unfold countPred; rw [← sumFin_mul_const]
          apply sumFin_le_sumFin; intro w
          cases hYw : Y w
          · simp
          · simp only [ite_true, Nat.mul_one]; exact hred_yC w hYw
        omega
      -- Algebraic identity: tau * |X| + h * |Y| + (tau*(tau+1) + h*h) = (p + 1) * a
      have halg : tau * countPred N X + h * countPred N Y + (tau * (tau + 1) + h * h) = (p + 1) * a := by
        have hXeq : countPred N X + (tau + 1) = a := by omega
        have hYeq : countPred N Y + h = a := by omega
        have h1 : tau * countPred N X + tau * (tau + 1) = tau * a := by
          rw [← Nat.mul_add, hXeq]
        have h2 : h * countPred N Y + h * h = h * a := by
          rw [← Nat.mul_add, hYeq]
        have h3 : tau * a + h * a = (p + 1) * a := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hquad := quad_loss_bound b tau h hb htau_ge hh_ge hsum_le
      -- Every z in C must have red degree in X ∪ Y <= a + b - 1 (else build_red_copy_from_high_deg)
      have hz_deg_le : ∀ z : Fin N, C z = true →
          countPred N (fun w => (X w || Y w) && col z w) ≤ a + b - 1 := by
        intro z hCz
        by_cases hle : countPred N (fun w => (X w || Y w) && col z w) ≤ a + b - 1
        · exact hle
        · exfalso; apply hmono
          exact build_red_copy_from_high_deg hb (by omega) col hsym X Y hXY_disj z
            (by simp [X, hCz]) (by simp [Y, hCz]) hblueX_le hblueY_le
            (by change countPred N (fun w => (X w || Y w) && col z w) ≥ a + b; omega)
      have he_red_le : sumFin N (fun z => if C z then countPred N (fun w => (X w || Y w) && col z w) else 0) ≤
          (a + b - 1) * p := by
        unfold p countPred; rw [← sumFin_mul_const]
        apply sumFin_le_sumFin; intro z
        cases hCz : C z
        · simp
        · simp only [ite_true, Nat.mul_one]; exact hz_deg_le z hCz
      -- Combine: (p + 1)*a - (tau*(tau+1) + h^2) <= (a + b - 1)*p = p*a + (b - 1)*p
      -- i.e., a <= tau*(tau+1) + h^2 + (b - 1)*p <= 2*(b-1)^2 + 2 <= a!
      have hpa : (p + 1) * a = p * a + a := by rw [Nat.add_mul, Nat.one_mul]
      have habp : (a + b - 1) * p = p * a + (b - 1) * p := by
        have h1 : a + b - 1 = a + (b - 1) := by omega
        rw [h1, Nat.add_mul, Nat.mul_comm a p]
      have htight : a = 2 * (b - 1) * (b - 1) + 2 ∧
          tau * (tau + 1) + h * h + (b - 1) * (tau + h - 1) = 2 * (b - 1) * (b - 1) + 2 := by
        have hle1 := hquad.1
        have hle1' : tau * (tau + 1) + h * h + (b - 1) * p ≤ 2 * (b - 1) * (b - 1) + 2 := by
          rw [hp_eq]; exact hle1
        have hsum_le' : (p + 1) * a ≤ (a + b - 1) * p + (tau * (tau + 1) + h * h) := by omega
        rw [hpa, habp] at hsum_le'
        have h1 : a = 2 * (b - 1) * (b - 1) + 2 := by omega
        have h2 : tau * (tau + 1) + h * h + (b - 1) * p = 2 * (b - 1) * (b - 1) + 2 := by omega
        rw [hp_eq] at h2
        exact ⟨h1, h2⟩
      have ⟨htau1, hhb1⟩ := hquad.2 htight.2
      have hp_eq_b1 : p = b - 1 := by omega
      -- Equality case: a = H_b, tau = 1, h = p = b - 1.
      -- Every z in C has red degree in X ∪ Y equal to a + b - 1.
      -- From hy_blue (RHS = tau - 1 = 0): Y is a red clique and C -- Y is all red!
      have hY_clique : ∀ y1 y2 : Fin N, Y y1 = true → Y y2 = true → y1 ≠ y2 → col y1 y2 = true := by
        intro y1 y2 hy1 hy2 hne
        cases hcol : col y1 y2
        · exfalso
          have hb0 := hy_blue y1 hy1
          have hge1 : countPred N (fun z => (C z || (Y z && decide (z ≠ y1))) && !col y1 z) ≥ 1 := by
            have h1 := countPred_and_not_eq N (fun z => (C z || (Y z && decide (z ≠ y1))) && !col y1 z) y2
            have hy2_in : ((C y2 || (Y y2 && decide (y2 ≠ y1))) && !col y1 y2) = true := by
              simp [hy2, hne.symm, hcol]
            simp only [hy2_in, ite_true] at h1
            omega
          omega
        · rfl
      have hCY_red : ∀ z y : Fin N, C z = true → Y y = true → col z y = true := by
        intro z y hCz hyY
        cases hcol : col z y
        · exfalso
          have hb0 := hy_blue y hyY
          have hge1 : countPred N (fun w => (C w || (Y w && decide (w ≠ y))) && !col y w) ≥ 1 := by
            have h1 := countPred_and_not_eq N (fun w => (C w || (Y w && decide (w ≠ y))) && !col y w) z
            have hz_in : ((C z || (Y z && decide (z ≠ y))) && !col y z) = true := by
              rw [hsym y z]; simp [hCz, hcol]
            simp only [hz_in, ite_true] at h1
            omega
          omega
        · rfl
      -- Pick any z in C (since p = b - 1 >= 4 > 0)
      obtain ⟨z, hCz⟩ := countPred_pos_exists N C (by omega)
      -- Every z in C has EXACTLY a + b - 1 red neighbors in X ∪ Y
      have hz_deg_eq : countPred N (fun w => (X w || Y w) && col z w) = a + b - 1 := by
        have hle := hz_deg_le z hCz
        by_cases hlt : countPred N (fun w => (X w || Y w) && col z w) < a + b - 1
        · exfalso
          -- Then sum < (a + b - 1) * p, contradicting he_red_ge >= (a + b - 1) * p
          have hstrict : sumFin N (fun w => if C w then countPred N (fun u => (X u || Y u) && col w u) else 0) + 1 ≤
              (a + b - 1) * p := by
            have h1 : (a + b - 1) * p = sumFin N (fun w => if C w then a + b - 1 else 0) := by
              unfold p countPred; rw [← sumFin_mul_const]
              apply sumFin_congr; intro w; cases C w <;> simp
            rw [h1]
            have hsplit_s : ∀ (m : Nat) (f g : Fin m → Nat) (i0 : Fin m),
                (∀ i, f i ≤ g i) → f i0 + 1 ≤ g i0 → sumFin m f + 1 ≤ sumFin m g := by
              intro m; induction m with
              | zero => intro _ _ i0; exact Fin.elim0 i0
              | succ m ihm =>
                intro f g i0 hle' hlt'
                simp only [sumFin]
                by_cases hi0 : i0.val < m
                · have h1' := ihm (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i0.val, hi0⟩
                    (fun i => hle' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hlt'
                  have h2' := hle' ⟨m, Nat.lt_succ_self m⟩
                  omega
                · have heq : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i0.val = m by omega)
                  rw [heq] at hlt'
                  have h1' := sumFin_le_sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => hle' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  omega
            exact hsplit_s N _ _ z (fun w => by cases hCw : C w; simp; simp only [ite_true]; exact hz_deg_le w hCw)
              (by simp only [hCz, ite_true]; omega)
          have hsum_eq : (a + b - 1) * p = tau * countPred N X + h * countPred N Y := by
            have h1 := htight.2
            rw [← hp_eq] at h1
            omega
          omega
        · omega
      -- Compute |X_z| = |N_red(z) ∩ X| = 2*b - 2 and |X \ X_z| = a - 2*b > b - 2
      let Xz : Fin N → Bool := fun x => X x && col z x
      have hXz_cnt : countPred N Xz = 2 * b - 2 := by
        have hdisj : ∀ w, !(Xz w && (Y w && col z w)) = true := by
          intro w; dsimp only [Xz]; have := hXY_disj w
          by_cases h1' : X w = true <;> by_cases h2' : Y w = true <;> simp [h1', h2'] at this ⊢
        have h1 := countPred_disjoint_or N Xz (fun w => Y w && col z w) hdisj
        have hcon : countPred N (fun w => Xz w || (Y w && col z w)) =
            countPred N (fun w => (X w || Y w) && col z w) := by
          unfold countPred; apply sumFin_congr; intro w; dsimp only [Xz]
          by_cases h1' : X w = true <;> by_cases h2' : Y w = true <;> by_cases h3' : col z w = true <;> simp [h1', h2', h3']
        have hY_all : countPred N (fun w => Y w && col z w) = countPred N Y := by
          unfold countPred; apply sumFin_congr; intro w
          by_cases hYw : Y w = true
          · simp [hYw, hCY_red z w hCz hYw]
          · simp [hYw]
        have hY_eq : countPred N Y = a - (b - 1) := by dsimp only [h] at hhb1; omega
        omega
      -- Pick x in Xz and a red neighbor w0 of x in X \ Xz
      obtain ⟨x0, hx0⟩ := countPred_pos_exists N Xz (by omega)
      simp only [Xz, Bool.and_eq_true] at hx0
      obtain ⟨hx0X, hx0_red⟩ := hx0
      have hX_rem_cnt : countPred N (fun w => X w && !Xz w) = a - 2 * b := by
        have h1 := countPred_and_sub N X Xz
        have h2 : countPred N (fun w => X w && Xz w) = countPred N Xz := by
          unfold countPred; apply sumFin_congr; intro w; dsimp only [Xz]
          by_cases h1' : X w = true <;> by_cases h2' : col z w = true <;> simp [h1', h2']
        have hX_eq : countPred N X = a - 2 := by dsimp only [tau] at htau1; omega
        omega
      have hX_rem_gt : a - 2 * b > b - 2 := by
        have h1 : (b - 1) * (b - 1) ≥ 4 * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega)
        have h2 : 2 * (b - 1) * (b - 1) = 2 * ((b - 1) * (b - 1)) := Nat.mul_assoc 2 (b - 1) (b - 1)
        omega
      have hw0_exists : ∃ w0 : Fin N, X w0 = true ∧ Xz w0 = false ∧ col x0 w0 = true := by
        have h1 := countPred_and_sub N (fun w => X w && !Xz w) (fun w => col x0 w)
        have hblue_le : countPred N (fun w => (X w && !Xz w) && !col x0 w) ≤ b - 2 := by
          have hm : countPred N (fun w => (X w && !Xz w) && !col x0 w) ≤
              countPred N (fun x' => X x' && !col x0 x' && decide (x0 ≠ x')) := by
            apply countPred_mono; intro w hw
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
            have hne : x0 ≠ w := by
              intro heq; subst heq; simp [Xz, hx0X, hx0_red] at hw
            exact ⟨⟨hw.1.1, hw.2⟩, decide_eq_true hne⟩
          have := hblueX_le x0 hx0X
          omega
        obtain ⟨w0, hw0⟩ := countPred_pos_exists N (fun w => (X w && !Xz w) && col x0 w) (by omega)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw0
        exact ⟨w0, hw0.1.1, hw0.1.2, hw0.2⟩
      obtain ⟨w0, hw0X, hw0_nXz, hx0w0_red⟩ := hw0_exists
      -- Pick 2*(b - 1) distinct vertices in the red clique Y for the other b - 1 arms
      have hY_ge_2b2 : countPred N Y ≥ 2 * (b - 1) := by dsimp only [h] at hhb1; omega
      obtain ⟨yArr, hyArr_inj, hyArr_in⟩ := exists_inj_of_countPred N (2 * (b - 1)) Y hY_ge_2b2
      -- Build b red arms: arm 0 is (x0, w0), arms 1..(b-1) are (yArr(2*(i-1)), yArr(2*(i-1)+1))
      let uA : Fin b → Fin N := fun i =>
        if hi : i.val = 0 then x0 else yArr ⟨2 * (i.val - 1), by omega⟩
      let wA : Fin b → Fin N := fun i =>
        if hi : i.val = 0 then w0 else yArr ⟨2 * (i.val - 1) + 1, by omega⟩
      -- Direct leaves: remaining (a + b - 1) - (2*b - 1) = a - b red neighbors of z in (X ∪ Y) \ {x0, yArr[0..2b-3]}
      let usedA : Fin N → Bool := fun w => decide (w = x0) || inImg yArr w
      let L : Fin N → Bool := fun w => (X w || Y w) && col z w && !usedA w
      have hL_cnt : countPred N L ≥ a - b := by
        have h1 := countPred_and_sub N (fun w => (X w || Y w) && col z w) usedA
        have h2 : countPred N (fun w => ((X w || Y w) && col z w) && usedA w) ≤ countPred N usedA :=
          countPred_mono N _ _ (fun w hw => by simp only [Bool.and_eq_true] at hw; exact hw.2)
        have hdisj_u : ∀ w, !(decide (w = x0) && inImg yArr w) = true := by
          intro w; by_cases hwx : w = x0
          · subst hwx
            have hf : inImg yArr w = false := by
              rw [inImg_eq_false_iff]; intro i hi
              have hd := hXY_disj w; have hYw : Y w = true := by rw [← hi]; exact hyArr_in i
              simp [hx0X, hYw] at hd
            simp [hf]
          · simp [hwx]
        have h3 := countPred_disjoint_or N (fun w => decide (w = x0)) (inImg yArr) hdisj_u
        have h4 := countPred_single_eq N x0
        have h5 : countPred N (inImg yArr) ≤ 2 * (b - 1) := by
          have hgen : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
            intro m; induction m with
            | zero =>
              intro g; unfold countPred inImg
              have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro x; simp [anyFin]
              rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
            | succ m ihm =>
              intro g
              let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
              have ha1 := countPred_and_not_eq N (inImg g) xlast
              have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                apply countPred_mono; intro x hx
                simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                obtain ⟨⟨i, hi⟩, hne⟩ := hx
                have hne' : x ≠ xlast := of_decide_eq_true hne
                have hlt : i.val < m := by
                  by_cases h' : i.val < m
                  · exact h'
                  · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                    rw [heq] at hi; exact False.elim (hne' hi.symm)
                exact ⟨⟨i.val, hlt⟩, hi⟩
              have ha3 := ihm g'
              have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
              omega
          exact hgen (2 * (b - 1)) yArr
        change countPred N usedA = countPred N (fun w => decide (w = x0)) + countPred N (inImg yArr) at h3
        change countPred N (fun w => (X w || Y w) && col z w && !usedA w) ≥ a - b
        omega
      apply hmono
      apply build_copy_from_arms col true z uA wA
      · intro i heq; dsimp only [uA] at heq
        by_cases hi : i.val = 0
        · simp only [hi, dite_true] at heq; rw [← heq] at hx0X; simp [X, hCz] at hx0X
        · simp only [hi, dite_false] at heq; have hY := hyArr_in ⟨2 * (i.val - 1), by omega⟩; rw [← heq] at hY; simp [Y, hCz] at hY
      · intro i heq; dsimp only [wA] at heq
        by_cases hi : i.val = 0
        · simp only [hi, dite_true] at heq; rw [← heq] at hw0X; simp [X, hCz] at hw0X
        · simp only [hi, dite_false] at heq; have hY := hyArr_in ⟨2 * (i.val - 1) + 1, by omega⟩; rw [← heq] at hY; simp [Y, hCz] at hY
      · intro i₁ i₂ hij; apply Fin.ext; dsimp only [uA] at hij
        by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
        · omega
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj x0; have hYx : Y x0 = true := by rw [hij]; exact hyArr_in _
          simp [hx0X, hYx] at hd
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj x0; have hYx : Y x0 = true := by rw [← hij]; exact hyArr_in _
          simp [hx0X, hYx] at hd
        · simp only [h1, h2, dite_false] at hij
          have heq := hyArr_inj _ _ hij
          have hv : 2 * (i₁.val - 1) = 2 * (i₂.val - 1) := congrArg Fin.val heq
          omega
      · intro i₁ i₂ hij; apply Fin.ext; dsimp only [wA] at hij
        by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
        · omega
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj w0; have hYw : Y w0 = true := by rw [hij]; exact hyArr_in _
          simp [hw0X, hYw] at hd
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj w0; have hYw : Y w0 = true := by rw [← hij]; exact hyArr_in _
          simp [hw0X, hYw] at hd
        · simp only [h1, h2, dite_false] at hij
          have heq := hyArr_inj _ _ hij
          have hv : 2 * (i₁.val - 1) + 1 = 2 * (i₂.val - 1) + 1 := congrArg Fin.val heq
          omega
      · intro i₁ i₂ hij; dsimp only [uA, wA] at hij
        by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
        · simp only [h1, h2, dite_true] at hij; subst hij; simp [Xz, hx0X, hx0_red] at hw0_nXz
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj x0; have hYx : Y x0 = true := by rw [hij]; exact hyArr_in _
          simp [hx0X, hYx] at hd
        · simp only [h1, h2, dite_true, dite_false] at hij
          have hd := hXY_disj w0; have hYw : Y w0 = true := by rw [← hij]; exact hyArr_in _
          simp [hw0X, hYw] at hd
        · simp only [h1, h2, dite_false] at hij
          have heq := hyArr_inj _ _ hij
          have hv : 2 * (i₁.val - 1) = 2 * (i₂.val - 1) + 1 := congrArg Fin.val heq
          omega
      · intro i; dsimp only [uA, wA]
        by_cases hi : i.val = 0
        · simp only [hi, dite_true]; exact ⟨hx0_red, hx0w0_red⟩
        · simp only [hi, dite_false]
          refine ⟨hCY_red z _ hCz (hyArr_in _), hY_clique _ _ (hyArr_in _) (hyArr_in _) ?_⟩
          intro heq
          have hv : 2 * (i.val - 1) = 2 * (i.val - 1) + 1 := congrArg Fin.val (hyArr_inj _ _ heq)
          omega
      · exact hL_cnt
      · intro w hw
        simp only [L, usedA, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hw
        obtain ⟨⟨hXYw, hcolzw⟩, hne_x0, hnyArr⟩ := hw
        refine ⟨?_, ?_, ?_, hcolzw⟩
        · intro heq; subst heq; simp [X, Y, hCz] at hXYw
        · intro i heq; dsimp only [uA] at heq
          by_cases hi : i.val = 0
          · simp only [hi, dite_true] at heq; subst heq; simp at hne_x0
          · simp only [hi, dite_false] at heq
            exact (inImg_eq_false_iff yArr w).1 hnyArr ⟨2 * (i.val - 1), by omega⟩ heq.symm
        · intro i heq; dsimp only [wA] at heq
          by_cases hi : i.val = 0
          · simp only [hi, dite_true] at heq; subst heq
            have : Xz w = true := by simp [Xz, hw0X, hcolzw]
            rw [hw0_nXz] at this; cases this
          · simp only [hi, dite_false] at heq
            exact (inImg_eq_false_iff yArr w).1 hnyArr ⟨2 * (i.val - 1) + 1, by omega⟩ heq.symm

/-- A matching of size r of edges in K_N - {v} with at least one endpoint in A. -/
def HasIncidentMatching (N : Nat) (v : Fin N) (A : Fin N → Bool) (adj : Fin N → Fin N → Bool) (r : Nat) : Prop :=
  ∃ (u w : Fin r → Fin N),
    (∀ i j, u i = u j → i = j) ∧
    (∀ i j, w i = w j → i = j) ∧
    (∀ i j, u i ≠ w j) ∧
    (∀ i, u i ≠ v ∧ w i ≠ v ∧ A (u i) = true ∧ adj (u i) (w i) = true)

/-- Theorem 3 (Exact 2-Color Ramsey Upper Bound, self-contained Proposition 5.3 of Chi-He-Sun):
    For all b >= 5 and even a >= 2*(b - 1)^2 + 2, R(T_{a,b}, 2) <= 2*a - 1. -/
theorem ramsey2_upper_bound (a b : Nat) (hb : b ≥ 5) (ha_even : a % 2 = 0)
    (ha_ge : a ≥ 2 * (b - 1) * (b - 1) + 2) :
    Ramsey2Upper (2 * a - 1) a b := by
  intro col hsym
  let N := 2 * a - 1
  have ha_ge_3b : a ≥ 3 * b + 1 := by
    have h1 : (b - 1) * (b - 1) ≥ 4 * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega)
    have h2 : 2 * (b - 1) * (b - 1) = 2 * ((b - 1) * (b - 1)) := Nat.mul_assoc 2 (b - 1) (b - 1)
    omega
  -- By handshake lemma, some vertex v has red or blue degree >= a
  have hex_v : ∃ v : Fin N,
      countPred N (fun x => col v x && decide (x ≠ v)) ≥ a ∨
      countPred N (fun x => !col v x && decide (x ≠ v)) ≥ a := by
    by_cases h : ∃ v : Fin N,
        countPred N (fun x => col v x && decide (x ≠ v)) ≥ a ∨
        countPred N (fun x => !col v x && decide (x ≠ v)) ≥ a
    · exact h
    · exfalso
      -- Every vertex has red degree <= a - 1 and blue degree <= a - 1, hence red degree = a - 1
      have hall : ∀ v : Fin N, countPred N (fun x => col v x && decide (x ≠ v)) = a - 1 := by
        intro v
        have hred_le : countPred N (fun x => col v x && decide (x ≠ v)) ≤ a - 1 := by
          by_cases h1 : countPred N (fun x => col v x && decide (x ≠ v)) ≥ a
          · exact False.elim (h ⟨v, Or.inl h1⟩)
          · omega
        have hblue_le : countPred N (fun x => !col v x && decide (x ≠ v)) ≤ a - 1 := by
          by_cases h1 : countPred N (fun x => !col v x && decide (x ≠ v)) ≥ a
          · exact False.elim (h ⟨v, Or.inr h1⟩)
          · omega
        have htot : countPred N (fun x => col v x && decide (x ≠ v)) +
            countPred N (fun x => !col v x && decide (x ≠ v)) = N - 1 := by
          have h1 := countPred_and_sub N (fun x => decide (x ≠ v)) (fun x => col v x)
          have h2 : countPred N (fun x => decide (x ≠ v)) = N - 1 := by
            have h3 := countPred_add_compl N (fun x => decide (x = v))
            have h4 := countPred_single_eq N v
            have hcon : countPred N (fun x => !decide (x = v)) = countPred N (fun x => decide (x ≠ v)) := by
              unfold countPred; apply sumFin_congr; intro x; by_cases hxv : x = v <;> simp [hxv]
            omega
          have hc1 : countPred N (fun x => decide (x ≠ v) && col v x) =
              countPred N (fun x => col v x && decide (x ≠ v)) := by
            unfold countPred; apply sumFin_congr; intro x
            by_cases h1' : x = v <;> by_cases h2' : col v x = true <;> simp [h1', h2']
          have hc2 : countPred N (fun x => decide (x ≠ v) && !col v x) =
              countPred N (fun x => !col v x && decide (x ≠ v)) := by
            unfold countPred; apply sumFin_congr; intro x
            by_cases h1' : x = v <;> by_cases h2' : col v x = true <;> simp [h1', h2']
          omega
        omega
      have heven := handshake_even N col hsym
      have hsum : sumFin N (fun x => countPred N (fun y => col x y && decide (x ≠ y))) = N * (a - 1) := by
        have hcon : sumFin N (fun x => countPred N (fun y => col x y && decide (x ≠ y))) =
            sumFin N (fun _ => a - 1) := by
          apply sumFin_congr; intro x
          have hx := hall x
          have hcon2 : countPred N (fun y => col x y && decide (x ≠ y)) =
              countPred N (fun y => col x y && decide (y ≠ x)) := by
            unfold countPred; apply sumFin_congr; intro y
            by_cases hxy : x = y
            · subst hxy; simp
            · have hyx : y ≠ x := Ne.symm hxy; simp [hxy, hyx]
          omega
        rw [hcon, sumFin_const]
      rw [hsum] at heven
      -- N = 2*a - 1 is odd, and a - 1 is odd (since a is even), so N * (a - 1) is odd!
      have hN_odd : N % 2 = 1 := by omega
      have ha1_odd : (a - 1) % 2 = 1 := by omega
      have hprod : (N * (a - 1)) % 2 = ((N % 2) * ((a - 1) % 2)) % 2 := Nat.mul_mod N (a - 1) 2
      rw [hN_odd, ha1_odd] at hprod
      omega
  -- Helper that works assuming WLOG v has red degree >= a
  have hmain : ∀ (c' : Fin N → Fin N → Bool), (∀ x y, c' x y = c' y x) →
      (∃ v : Fin N, countPred N (fun x => c' v x && decide (x ≠ v)) ≥ a) →
      HasMonoCopy N a b c' := by
    intro c' hsym' ⟨v, hv_ge⟩
    let A : Fin N → Bool := fun x => c' v x && decide (x ≠ v)
    let k := countPred N A - a
    have hA_ge : countPred N A ≥ a := hv_ge
    have hA_eq : countPred N A = a + k := by omega
    by_cases hk : k ≥ b
    · -- Case 1: k >= b
      by_cases hmatch : HasIncidentMatching N v A c' b
      · -- Red matching of size b with initial endpoints in A => red T_{a,b} centered at v
        obtain ⟨u, w, hu, hw, huw, hM⟩ := hmatch
        let used : Fin N → Bool := fun x => inImg u x || inImg w x
        let L : Fin N → Bool := fun x => A x && !used x
        have hcnt_img : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
          intro m; induction m with
          | zero =>
            intro g; unfold countPred inImg
            have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
              apply sumFin_congr; intro x; simp [anyFin]
            rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
          | succ m ihm =>
            intro g
            let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
            have ha1 := countPred_and_not_eq N (inImg g) xlast
            have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
              apply countPred_mono; intro x hx
              simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
              obtain ⟨⟨i, hi⟩, hne⟩ := hx
              have hne' : x ≠ xlast := of_decide_eq_true hne
              have hlt : i.val < m := by
                by_cases h' : i.val < m
                · exact h'
                · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                  rw [heq] at hi; exact False.elim (hne' hi.symm)
              exact ⟨⟨i.val, hlt⟩, hi⟩
            have ha3 := ihm g'
            have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
            omega
        have hL_cnt : countPred N L ≥ a - b := by
          have h1 := countPred_and_sub N A used
          have h2 : countPred N (fun x => A x && used x) ≤ countPred N used :=
            countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
          have hdisj : ∀ x, !(inImg u x && inImg w x) = true := by
            intro x
            cases h1' : inImg u x
            · simp
            · cases h2' : inImg w x
              · simp
              · exfalso
                obtain ⟨i1, hi1⟩ := (inImg_eq_true_iff u x).1 h1'
                obtain ⟨i2, hi2⟩ := (inImg_eq_true_iff w x).1 h2'
                exact huw i1 i2 (hi1.trans hi2.symm)
          have h3 := countPred_disjoint_or N (inImg u) (inImg w) hdisj
          have h4 := hcnt_img b u
          have h5 := hcnt_img b w
          change countPred N used = countPred N (inImg u) + countPred N (inImg w) at h3
          change countPred N (fun x => A x && !used x) ≥ a - b
          omega
        exact build_copy_from_arms c' true v u w
          (fun i h => (hM i).1 h.symm)
          (fun i h => (hM i).2.1 h.symm)
          hu hw huw
          (fun i => ⟨by have hA := (hM i).2.2.1; simp only [A, Bool.and_eq_true] at hA; exact hA.1, (hM i).2.2.2⟩)
          L hL_cnt
          (fun x hx => by
            simp only [L, A, used, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hx
            obtain ⟨⟨hcol, hne⟩, hnu, hnw⟩ := hx
            exact ⟨of_decide_eq_true hne,
              fun i heq => (inImg_eq_false_iff u x).1 hnu i heq.symm,
              fun i heq => (inImg_eq_false_iff w x).1 hnw i heq.symm, hcol⟩)
      · -- No red incident matching of size b: take maximal one of size r <= b - 1,
        -- let S be its 2r endpoints; every edge from A \ S to V \ ({v} ∪ S) is blue => blue T_{a,b}
        have hex_max : ∀ m : Nat, m ≤ b → HasIncidentMatching N v A c' 0 → ¬ HasIncidentMatching N v A c' m →
            ∃ r : Nat, r < m ∧ HasIncidentMatching N v A c' r ∧ ¬ HasIncidentMatching N v A c' (r + 1) := by
          intro m; induction m with
          | zero => intro _ h0 hn0; exact False.elim (hn0 h0)
          | succ m ih =>
            intro hmb h0 hnm
            by_cases hm : HasIncidentMatching N v A c' m
            · exact ⟨m, Nat.lt_succ_self m, hm, hnm⟩
            · obtain ⟨r, hrm, hr, hnr⟩ := ih (Nat.le_of_succ_le hmb) h0 hm
              exact ⟨r, Nat.lt_succ_of_lt hrm, hr, hnr⟩
        have h0 : HasIncidentMatching N v A c' 0 :=
          ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
           fun i => Fin.elim0 i, fun i => Fin.elim0 i,
           fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        obtain ⟨r, hrb, ⟨u, w, hu, hw, huw, hM⟩, hmax⟩ := hex_max b (Nat.le_refl b) h0 hmatch
        let S : Fin N → Bool := fun x => inImg u x || inImg w x
        have hS_le : countPred N S ≤ 2 * r := by
          have hcnt_img : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
            intro m; induction m with
            | zero =>
              intro g; unfold countPred inImg
              have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                apply sumFin_congr; intro x; simp [anyFin]
              rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
            | succ m ihm =>
              intro g
              let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
              have ha1 := countPred_and_not_eq N (inImg g) xlast
              have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                apply countPred_mono; intro x hx
                simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                obtain ⟨⟨i, hi⟩, hne⟩ := hx
                have hne' : x ≠ xlast := of_decide_eq_true hne
                have hlt : i.val < m := by
                  by_cases h' : i.val < m
                  · exact h'
                  · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                    rw [heq] at hi; exact False.elim (hne' hi.symm)
                exact ⟨⟨i.val, hlt⟩, hi⟩
              have ha3 := ihm g'
              have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
              omega
          have hdisj : ∀ x, !(inImg u x && inImg w x) = true := by
            intro x
            cases h1' : inImg u x
            · simp
            · cases h2' : inImg w x
              · simp
              · exfalso
                obtain ⟨i1, hi1⟩ := (inImg_eq_true_iff u x).1 h1'
                obtain ⟨i2, hi2⟩ := (inImg_eq_true_iff w x).1 h2'
                exact huw i1 i2 (hi1.trans hi2.symm)
          have h1 := countPred_disjoint_or N (inImg u) (inImg w) hdisj
          have h2 := hcnt_img r u
          have h3 := hcnt_img r w
          change countPred N (fun x => inImg u x || inImg w x) ≤ 2 * r
          omega
        -- Every edge between A \ S and V \ ({v} ∪ S) is blue
        have hall_blue : ∀ x y : Fin N, x ≠ y → A x = true → S x = false →
            y ≠ v → S y = false → c' x y = false := by
          intro x y hne hAx hSx hyv hSy
          cases hcol : c' x y
          · rfl
          · exfalso; apply hmax
            have hxv : x ≠ v := by simp only [A, Bool.and_eq_true] at hAx; exact of_decide_eq_true hAx.2
            have hxnu : inImg u x = false := by dsimp only [S] at hSx; cases h : inImg u x <;> simp [h] at hSx ⊢
            have hxnw : inImg w x = false := by dsimp only [S] at hSx; cases h : inImg w x <;> simp [h] at hSx ⊢
            have hynu : inImg u y = false := by dsimp only [S] at hSy; cases h : inImg u y <;> simp [h] at hSy ⊢
            have hynw : inImg w y = false := by dsimp only [S] at hSy; cases h : inImg w y <;> simp [h] at hSy ⊢
            let u' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then u ⟨i.val, hi⟩ else x
            let w' : Fin (r + 1) → Fin N := fun i => if hi : i.val < r then w ⟨i.val, hi⟩ else y
            refine ⟨u', w', ?_, ?_, ?_, ?_⟩
            · intro i j hij; apply Fin.ext; dsimp only [u'] at hij
              by_cases hi : i.val < r <;> by_cases hj : j.val < r
              · simp only [hi, hj, dite_true] at hij
                exact congrArg (fun z : Fin r => z.val) (hu ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact False.elim ((inImg_eq_false_iff u x).1 hxnu ⟨i.val, hi⟩ hij)
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact False.elim ((inImg_eq_false_iff u x).1 hxnu ⟨j.val, hj⟩ hij.symm)
              · omega
            · intro i j hij; apply Fin.ext; dsimp only [w'] at hij
              by_cases hi : i.val < r <;> by_cases hj : j.val < r
              · simp only [hi, hj, dite_true] at hij
                exact congrArg (fun z : Fin r => z.val) (hw ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact False.elim ((inImg_eq_false_iff w y).1 hynw ⟨i.val, hi⟩ hij)
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact False.elim ((inImg_eq_false_iff w y).1 hynw ⟨j.val, hj⟩ hij.symm)
              · omega
            · intro i j hij; dsimp only [u', w'] at hij
              by_cases hi : i.val < r <;> by_cases hj : j.val < r
              · simp only [hi, hj, dite_true] at hij; exact huw ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact (inImg_eq_false_iff u y).1 hynu ⟨i.val, hi⟩ hij
              · simp only [hi, hj, dite_true, dite_false] at hij
                exact (inImg_eq_false_iff w x).1 hxnw ⟨j.val, hj⟩ hij.symm
              · simp only [hi, hj, dite_false] at hij; exact hne hij
            · intro i; dsimp only [u', w']
              by_cases hi : i.val < r
              · simp only [hi, dite_true]; exact hM ⟨i.val, hi⟩
              · simp only [hi, dite_false]; exact ⟨hxv, hyv, hAx, hcol⟩
        -- Pick center + b middle vertices in A \ S (size >= b + 1),
        -- and b outer leaves + (a - b) direct leaves in V \ ({v} ∪ S ∪ {center, u_i}) (size >= a)
        have hAS_ge : countPred N (fun x => A x && !S x) ≥ b + 1 := by
          have h1 := countPred_and_sub N A S
          have h2 : countPred N (fun x => A x && S x) ≤ countPred N S :=
            countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
          omega
        obtain ⟨asArr, has_inj, has_in⟩ := exists_inj_of_countPred N (b + 1) (fun x => A x && !S x) hAS_ge
        let c0 : Fin N := asArr ⟨0, by omega⟩
        let u0 : Fin b → Fin N := fun i => asArr ⟨i.val + 1, by omega⟩
        let rem : Fin N → Bool := fun x => decide (x ≠ v) && !S x && !inImg asArr x
        have hrem_ge : countPred N rem ≥ a := by
          have h1 := countPred_add_compl N (fun x => decide (x = v))
          have h2 := countPred_single_eq N v
          have hnv : countPred N (fun x => decide (x ≠ v)) = N - 1 := by
            have hcon : countPred N (fun x => !decide (x = v)) = countPred N (fun x => decide (x ≠ v)) := by
              unfold countPred; apply sumFin_congr; intro x; by_cases h : x = v <;> simp [h]
            omega
          have h3 := countPred_and_sub N (fun x => decide (x ≠ v)) S
          have h4 : countPred N (fun x => decide (x ≠ v) && S x) ≤ countPred N S :=
            countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
          have h5 := countPred_and_sub N (fun x => decide (x ≠ v) && !S x) (inImg asArr)
          have h6 : countPred N (fun x => (decide (x ≠ v) && !S x) && inImg asArr x) ≤ countPred N (inImg asArr) :=
            countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
          have h7 : countPred N (inImg asArr) ≤ b + 1 := by
            have hgen : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
              intro m; induction m with
              | zero =>
                intro g; unfold countPred inImg
                have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                  apply sumFin_congr; intro x; simp [anyFin]
                rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
              | succ m ihm =>
                intro g
                let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
                have ha1 := countPred_and_not_eq N (inImg g) xlast
                have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                  apply countPred_mono; intro x hx
                  simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                  obtain ⟨⟨i, hi⟩, hne⟩ := hx
                  have hne' : x ≠ xlast := of_decide_eq_true hne
                  have hlt : i.val < m := by
                    by_cases h' : i.val < m
                    · exact h'
                    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                      rw [heq] at hi; exact False.elim (hne' hi.symm)
                  exact ⟨⟨i.val, hlt⟩, hi⟩
                have ha3 := ihm g'
                have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
                omega
            exact hgen (b + 1) asArr
          change countPred N (fun x => decide (x ≠ v) && !S x && !inImg asArr x) ≥ a
          omega
        obtain ⟨remArr, hrem_inj, hrem_in⟩ := exists_inj_of_countPred N a rem hrem_ge
        let w0 : Fin b → Fin N := fun i => remArr ⟨i.val, by omega⟩
        let l0 : Fin (a - b) → Fin N := fun j => remArr ⟨b + j.val, by omega⟩
        have hc0_AS := has_in ⟨0, by omega⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0_AS
        refine ⟨false, {
          c := c0, u := u0, w := w0, l := l0,
          c_ne_u := fun i heq => by
            have := has_inj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ heq
            have hv : (0 : Nat) = i.val + 1 := congrArg Fin.val this; omega
          c_ne_w := fun i heq => by
            have hr := hrem_in ⟨i.val, by omega⟩
            simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hr
            exact (inImg_eq_false_iff asArr _).1 hr.2 ⟨0, by omega⟩ heq
          c_ne_l := fun j heq => by
            have hr := hrem_in ⟨b + j.val, by omega⟩
            simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hr
            exact (inImg_eq_false_iff asArr _).1 hr.2 ⟨0, by omega⟩ heq
          u_inj := fun i₁ i₂ heq => Fin.ext (by
            have := has_inj ⟨i₁.val + 1, by omega⟩ ⟨i₂.val + 1, by omega⟩ heq
            have hv : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val this; omega)
          w_inj := fun i₁ i₂ heq => Fin.ext (by
            have := hrem_inj ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ heq
            exact congrArg (fun z : Fin a => z.val) this)
          l_inj := fun j₁ j₂ heq => Fin.ext (by
            have := hrem_inj ⟨b + j₁.val, by omega⟩ ⟨b + j₂.val, by omega⟩ heq
            have hv : b + j₁.val = b + j₂.val := congrArg Fin.val this; omega)
          u_ne_w := fun i₁ i₂ heq => by
            have hr := hrem_in ⟨i₂.val, by omega⟩
            simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hr
            exact (inImg_eq_false_iff asArr _).1 hr.2 ⟨i₁.val + 1, by omega⟩ heq
          u_ne_l := fun i j heq => by
            have hr := hrem_in ⟨b + j.val, by omega⟩
            simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hr
            exact (inImg_eq_false_iff asArr _).1 hr.2 ⟨i.val + 1, by omega⟩ heq
          w_ne_l := fun i j heq => by
            have := hrem_inj ⟨i.val, by omega⟩ ⟨b + j.val, by omega⟩ heq
            have hv : i.val = b + j.val := congrArg Fin.val this; omega
        }, ?_, ?_⟩
        · intro i
          have hui := has_in ⟨i.val + 1, by omega⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hui
          have hwi := hrem_in ⟨i.val, by omega⟩
          simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hwi
          have hcu_ne : c0 ≠ u0 i := fun heq => by
            have hv : (0 : Nat) = i.val + 1 := congrArg Fin.val (has_inj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ heq)
            omega
          have huw_ne : u0 i ≠ w0 i := fun heq =>
            (inImg_eq_false_iff asArr _).1 hwi.2 ⟨i.val + 1, by omega⟩ heq
          have hu_nv : u0 i ≠ v := by simp only [A, Bool.and_eq_true] at hui; exact of_decide_eq_true hui.1.2
          exact ⟨hall_blue c0 (u0 i) hcu_ne hc0_AS.1 hc0_AS.2 hu_nv hui.2,
                 hall_blue (u0 i) (w0 i) huw_ne hui.1 hui.2 (of_decide_eq_true hwi.1.1) hwi.1.2⟩
        · intro j
          have hlj := hrem_in ⟨b + j.val, by omega⟩
          simp only [rem, Bool.and_eq_true, Bool.not_eq_true'] at hlj
          have hcl_ne : c0 ≠ l0 j := fun heq =>
            (inImg_eq_false_iff asArr _).1 hlj.2 ⟨0, by omega⟩ heq
          exact hall_blue c0 (l0 j) hcl_ne hc0_AS.1 hc0_AS.2 (of_decide_eq_true hlj.1.1) hlj.1.2
    · -- Case 2: 0 <= k <= b - 1
      let B : Fin N → Bool := fun x => !c' v x && decide (x ≠ v)
      by_cases hbip : HasBipMatching N A B c' b
      · -- Red bipartite matching of size b between A and B => red T_{a,b} centered at v
        obtain ⟨u, w, hu, hw, hM⟩ := hbip
        let L : Fin N → Bool := fun x => A x && !inImg u x
        have hL_cnt : countPred N L ≥ a - b := by
          have h1 := countPred_and_sub N A (inImg u)
          have h2 : countPred N (fun x => A x && inImg u x) ≤ countPred N (inImg u) :=
            countPred_mono N _ _ (fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2)
          have h3 : countPred N (inImg u) ≤ b := by
            have hgen : ∀ (m : Nat) (g : Fin m → Fin N), countPred N (inImg g) ≤ m := by
              intro m; induction m with
              | zero =>
                intro g; unfold countPred inImg
                have hcon : sumFin N (fun x => if anyFin 0 (fun i => decide (g i = x)) then 1 else 0) = sumFin N (fun _ => 0) := by
                  apply sumFin_congr; intro x; simp [anyFin]
                rw [hcon, sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
              | succ m ihm =>
                intro g
                let g' : Fin m → Fin N := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                let xlast : Fin N := g ⟨m, Nat.lt_succ_self m⟩
                have ha1 := countPred_and_not_eq N (inImg g) xlast
                have ha2 : countPred N (fun x => inImg g x && decide (x ≠ xlast)) ≤ countPred N (inImg g') := by
                  apply countPred_mono; intro x hx
                  simp only [Bool.and_eq_true, inImg_eq_true_iff] at hx ⊢
                  obtain ⟨⟨i, hi⟩, hne⟩ := hx
                  have hne' : x ≠ xlast := of_decide_eq_true hne
                  have hlt : i.val < m := by
                    by_cases h' : i.val < m
                    · exact h'
                    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                      rw [heq] at hi; exact False.elim (hne' hi.symm)
                  exact ⟨⟨i.val, hlt⟩, hi⟩
                have ha3 := ihm g'
                have hle1' : (if inImg g xlast then 1 else 0) ≤ 1 := by split <;> omega
                omega
            exact hgen b u
          change countPred N (fun x => A x && !inImg u x) ≥ a - b
          omega
        exact build_copy_from_arms c' true v u w
          (fun i h => by have hA := (hM i).1; rw [← h] at hA; simp [A] at hA)
          (fun i h => by have hB := (hM i).2.1; rw [← h] at hB; simp [B] at hB)
          hu hw
          (fun i₁ i₂ heq => by
            have hA := (hM i₁).1; have hB := (hM i₂).2.1
            rw [heq] at hA; simp only [A, B, Bool.and_eq_true, Bool.not_eq_true'] at hA hB
            rw [hB.1] at hA; cases hA.1)
          (fun i => ⟨by have hA := (hM i).1; simp only [A, Bool.and_eq_true] at hA; exact hA.1, (hM i).2.2⟩)
          L hL_cnt
          (fun x hx => by
            simp only [L, A, Bool.and_eq_true, Bool.not_eq_true'] at hx
            obtain ⟨⟨hcol, hne⟩, hnu⟩ := hx
            refine ⟨of_decide_eq_true hne,
              fun i heq => (inImg_eq_false_iff u x).1 hnu i heq.symm, ?_, hcol⟩
            intro i heq; have hB := (hM i).2.1; rw [← heq] at hB
            simp only [B, Bool.and_eq_true, Bool.not_eq_true'] at hB; rw [hcol] at hB; cases hB.1)
      · exact lemma_cover_case a b k hb ha_ge (by omega) c' hsym' v hA_eq hbip
  obtain ⟨v, hred | hblue⟩ := hex_v
  · exact hmain col hsym ⟨v, hred⟩
  · -- Apply hmain to the inverted coloring !col, then flip the resulting color
    let colInv : Fin N → Fin N → Bool := fun x y => !col x y
    have hsymInv : ∀ x y, colInv x y = colInv y x := fun x y => by dsimp only [colInv]; rw [hsym]
    obtain ⟨color, E, hmono⟩ := hmain colInv hsymInv ⟨v, hblue⟩
    refine ⟨!color, E, ?_, ?_⟩
    · intro i
      have ⟨h1, h2⟩ := hmono.1 i
      dsimp only [colInv] at h1 h2
      constructor
      · cases h : col E.c (E.u i) <;> cases color <;> simp [h] at h1 ⊢
      · cases h : col (E.u i) (E.w i) <;> cases color <;> simp [h] at h2 ⊢
    · intro j
      have h1 := hmono.2 j
      dsimp only [colInv] at h1
      cases h : col E.c (E.l j) <;> cases color <;> simp [h] at h1 ⊢

/-! ## Section 8: Main Unbounded Separation Theorems -/

/-- Main Theorem A (Quantitative Unbounded Gap for Subdivided Stars T_{a,b}):
    For every b >= 5 and every even a >= 2*(b - 1)^2 + 2:
      1. R(T_{a,b}, 2) = 2*a - 1  (both lower and upper bounds proved end-to-end), and
      2. R(T_{a,b}, Z_{a+b}) >= 2*a - 1 + floor((b + 1) / 6) = R(T_{a,b}, 2) + floor((b + 1) / 6). -/
theorem unbounded_zeroSum_ramsey_gap (a b : Nat)
    (hb : b ≥ 5) (ha_even : a % 2 = 0) (ha_ge : a ≥ 2 * (b - 1) * (b - 1) + 2) :
    Ramsey2Lower (2 * a - 2) a b ∧
    Ramsey2Upper (2 * a - 1) a b ∧
    ZeroSumRamseyLower (2 * a - 2 + (b + 1) / 6) a b (a + b) := by
  have hab : a > b := by
    have h1 : (b - 1) * (b - 1) ≥ 4 * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega)
    have h2 : 2 * (b - 1) * (b - 1) = 2 * ((b - 1) * (b - 1)) := Nat.mul_assoc 2 (b - 1) (b - 1)
    omega
  refine ⟨ramsey2_lower_bound a b (by omega) (by omega),
          ramsey2_upper_bound a b hb ha_even ha_ge,
          zeroSum_lower_bound a b ((b + 1) / 6) hb hab (by omega)⟩

/-- Main Theorem B (Arbitrarily Large Gap on Infinitely Many Trees):
    For every C >= 1 and every t : Nat, setting b = 6*C - 1 and a = 2*(b - 1)^2 + 2 + 2*t,
    the tree T_{a,b} with m = a + b edges satisfies:
      R(T_{a,b}, 2) = 2*a - 1  and  R(T_{a,b}, Z_m) >= (2*a - 1) + C = R(T_{a,b}, 2) + C. -/
theorem exists_arbitrary_gap (C t : Nat) (hC : C ≥ 1) :
    let b := 6 * C - 1
    let a := 2 * (b - 1) * (b - 1) + 2 + 2 * t
    Ramsey2Lower (2 * a - 2) a b ∧
    Ramsey2Upper (2 * a - 1) a b ∧
    ZeroSumRamseyLower (2 * a - 2 + C) a b (a + b) := by
  dsimp only
  have hb : 6 * C - 1 ≥ 5 := by omega
  have ha_even : (2 * (6 * C - 1 - 1) * (6 * C - 1 - 1) + 2 + 2 * t) % 2 = 0 := by
    have hassoc : 2 * (6 * C - 1 - 1) * (6 * C - 1 - 1) = 2 * ((6 * C - 1 - 1) * (6 * C - 1 - 1)) :=
      Nat.mul_assoc 2 _ _
    omega
  have ha_ge : 2 * (6 * C - 1 - 1) * (6 * C - 1 - 1) + 2 + 2 * t ≥
      2 * (6 * C - 1 - 1) * (6 * C - 1 - 1) + 2 := by omega
  have hdiv : (6 * C - 1 + 1) / 6 = C := by omega
  have hres := unbounded_zeroSum_ramsey_gap
    (2 * (6 * C - 1 - 1) * (6 * C - 1 - 1) + 2 + 2 * t) (6 * C - 1) hb ha_even ha_ge
  rw [hdiv] at hres
  exact hres

end ZeroSumTreeGap

#print axioms ZeroSumTreeGap.zeroSum_lower_bound
#print axioms ZeroSumTreeGap.zeroSum_multiApex_sharp
#print axioms ZeroSumTreeGap.konig_bipartite
#print axioms ZeroSumTreeGap.ramsey2_lower_bound
#print axioms ZeroSumTreeGap.ramsey2_upper_bound
#print axioms ZeroSumTreeGap.unbounded_zeroSum_ramsey_gap
#print axioms ZeroSumTreeGap.exists_arbitrary_gap
