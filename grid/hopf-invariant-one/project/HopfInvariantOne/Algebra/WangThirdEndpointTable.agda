{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdEndpointTable where

-- Exhaust all length-three edge monomials in each Wang target degree
-- 1 + 2^k, k ≥ 4. High weights include families indexed by the
-- interior start s. The output retains the permutation of the input.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
open import HopfInvariantOne.Algebra.BinaryEdgeEndpoints using (Cell; start; end; degree; advances; three-endpoints)
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.DyadicSmallSums as Two
import HopfInvariantOne.Algebra.DyadicTriples as Three
import HopfInvariantOne.Algebra.SparsePairValuations as Pair

private
  Split : (a b c x y : ℕ) → Type₀
  Split a b c x y = Three.Permutation₃ a b c x x (suc y) ⊎ Three.Permutation₃ a b c (suc x) y y

  compress : (a b c x y : ℕ) → P a + (P b + P c) ≡ P (suc x) + P (suc y) → Split a b c x y
  compress a b c x y h with Two.three-into-two a b c (suc x) (suc y) h
  ... | Two.merge₁₂ ab (inl (ax , cy)) = inl (Three.first (N.injSuc ax) (inl (sym ab ∙ N.injSuc ax , cy)))
  ... | Two.merge₁₂ ab (inr (ay , cx)) = inr (Three.middle (N.injSuc ay) (inr (sym ab ∙ N.injSuc ay , cx)))
  ... | Two.merge₁₃ ac (inl (ax , by)) = inl (Three.first (N.injSuc ax) (inr (by , sym ac ∙ N.injSuc ax)))
  ... | Two.merge₁₃ ac (inr (ay , bx)) = inr (Three.middle (N.injSuc ay) (inl (bx , sym ac ∙ N.injSuc ay)))
  ... | Two.merge₂₃ bc (inl (ax , by)) = inr (Three.first ax (inl (N.injSuc by , sym bc ∙ N.injSuc by)))
  ... | Two.merge₂₃ bc (inr (ay , bx)) = inl (Three.last ay (inl (N.injSuc bx , sym bc ∙ N.injSuc bx)))

  Facts : Cell → R.Kind → Type₀
  Facts x R.shortOdd = x ≡ (0 , 0)
  Facts x R.longOdd = (start x ≡ 0) × (2 ≤ end x)
  Facts x R.startOne = start x ≡ 1
  Facts x R.startHigh = 2 ≤ start x
  facts : (x : Cell) → Facts x (R.kind x)
  facts (0 , 0) = refl
  facts (suc a , 0) = refl , suc-≤-suc (suc-≤-suc zero-≤)
  facts (a , 1) = refl
  facts (a , suc (suc t)) = suc-≤-suc (suc-≤-suc zero-≤)
  odd-zero : (x : Cell) (k : R.Kind) → R.Odd k → Facts x k → start x ≡ 0
  odd-zero x R.shortOdd _ h = cong start h
  odd-zero x R.longOdd _ h = h .fst
  odd-zero x R.startOne ()
  odd-zero x R.startHigh ()

module At (r : ℕ) where
  prev = 3 + r
  k = suc prev
  d = 1 + P k

  data Mixed (s a b c : ℕ) : Type₀ where
    ordinary : ((a ≡ 2) × (b ≡ s) × (c ≡ k)) ⊎ ((a ≡ s) × (b ≡ 2) × (c ≡ k)) → Mixed s a b c
    special : s ≡ 2 → Three.Permutation₃ a b c 3 prev prev → Mixed s a b c

  private
    two-k : 2 ≤ k
    two-k = suc-≤-suc (suc-≤-suc zero-≤)
    not-one : (a : ℕ) → 2 ≤ a → a ≡ 1 → ⊥
    not-one a le h = <-irrefl (subst (2 ≤_) h le)
    too-low : (s c : ℕ) → s < c → c ≤ s → ⊥
    too-low s c strict le = <-irrefl (≤-trans strict le)
    at-most : {c s : ℕ} → c ≡ s → c ≤ s
    at-most e = ≤-reflexive e

    no-high : (a b c : ℕ) → 2 ≤ a → 2 ≤ b → k < c → Split a b c 1 k → ⊥
    no-high a b c pa pb high (inl (Three.first e _)) = not-one a pa e
    no-high a b c pa pb high (inl (Three.middle e _)) = not-one a pa e
    no-high a b c pa pb high (inl (Three.last e (inl (f , _)))) = not-one b pb f
    no-high a b c pa pb high (inl (Three.last e (inr (f , _)))) = not-one b pb f
    no-high a b c pa pb high (inr (Three.first _ (inl (_ , h)))) = too-low k c high (at-most h)
    no-high a b c pa pb high (inr (Three.first _ (inr (_ , h)))) = too-low k c high (at-most h)
    no-high a b c pa pb high (inr (Three.middle _ (inl (_ , h)))) = too-low k c high (at-most h)
    no-high a b c pa pb high (inr (Three.middle _ (inr (_ , h)))) = too-low k c high (≤-trans (at-most h) two-k)
    no-high a b c pa pb high (inr (Three.last _ (inl (_ , h)))) = too-low k c high (at-most h)
    no-high a b c pa pb high (inr (Three.last _ (inr (_ , h)))) = too-low k c high (≤-trans (at-most h) two-k)

    orient : (s a b c : ℕ) → 2 ≤ s → s < c → Three.Permutation₃ a b c 2 s k → Mixed s a b c
    orient s a b c ps h (Three.first e (inl (f , g))) = ordinary (inl (e , f , g))
    orient s a b c ps h (Three.first _ (inr (_ , g))) = Empty.rec (too-low s c h (at-most g))
    orient s a b c ps h (Three.middle e (inl (f , g))) = ordinary (inr (e , f , g))
    orient s a b c ps h (Three.middle _ (inr (_ , g))) = Empty.rec (too-low s c h (≤-trans (at-most g) ps))
    orient s a b c ps h (Three.last _ (inl (_ , g))) = Empty.rec (too-low s c h (at-most g))
    orient s a b c ps h (Three.last _ (inr (_ , g))) = Empty.rec (too-low s c h (≤-trans (at-most g) ps))

    rearrange : (v : ℕ) → P 2 + (P v + P k) ≡ 4 + (P v + P k)
    rearrange v = refl
    two-case : (a b c : ℕ) → 2 < c → Split a b c 2 prev → Mixed 2 a b c
    two-case a b c h (inl parts) = orient 2 a b c ≤-refl h parts
    two-case a b c h (inr parts) = special refl parts

    mixed : (s a b c : ℕ) → 2 ≤ s → 2 ≤ a → 2 ≤ b → s < c
      → P a + (P b + P c) ≡ 4 + (P s + P k) → Mixed s a b c
    mixed s a b c ps pa pb h ends with N.discreteℕ s 2 | N.discreteℕ s k
    ... | yes s2 | _ = subst (λ u → Mixed u a b c) (sym s2)
      (two-case a b c (subst (_< c) s2 h) (compress a b c 2 prev
        (ends ∙ cong (λ u → 4 + (P u + P k)) s2)))
    ... | no _ | yes sk = Empty.rec (no-high a b c pa pb (subst (_< c) sk h)
      (compress a b c 1 k (ends ∙ cong (λ u → 4 + (P u + P k)) sk)))
    ... | no n2 | no nk = orient s a b c ps h (Three.same-three a b c 2 s k
      (Two.fresh₃ 2 s k (λ p → n2 (sym p)) (λ p → N.znots (N.injSuc (N.injSuc p))) nk) ends)

  data Shape (x y z : Cell) : Type₀ where
    all-odd : start x ≡ 0 → start y ≡ 0 → start z ≡ 0
      → Split (end x) (end y) (end z) 1 prev → Shape x y z
    short : x ≡ (0 , 0) → start y ≡ start z
      → Two.Permutation₂ (end y) (end z) k (suc (start y)) → Shape x y z
    mixed-row : start x ≡ 0 → start y ≡ 1 → Mixed (start z) (end x) (end y) (end z) → Shape x y z

  private
    shuffle : (m v : ℕ) → (1 + m) + (1 + (2 + v)) ≡ 4 + (v + m)
    shuffle m v = solveℕ!
    odd-total : (m : ℕ) → (1 + m) + (1 + (1 + 1)) ≡ 4 + m
    odd-total m = solveℕ!
    classify : (x y z : Cell) → R.total (x , y , z) ≡ d → R.Normal (R.kinds (x , y , z)) → Shape x y z
    classify x y z total = solve (R.kind x) (R.kind y) (R.kind z) (facts x) (facts y) (facts z)
      where
      solve : (a b c : R.Kind) → Facts x a → Facts y b → Facts z c → R.Normal (a , b , c) → Shape x y z
      solve a b c fx fy fz (R.odd-edges ox oy oz) = all-odd sx sy sz (compress _ _ _ 1 prev
        (three-endpoints x y z ∙ cong₂ _+_ total (cong₂ _+_ (cong P sx) (cong₂ _+_ (cong P sy) (cong P sz))) ∙ odd-total (P k)))
        where sx = odd-zero x a ox fx; sy = odd-zero y b oy fy; sz = odd-zero z c oz fz
      solve R.shortOdd b c fx fy fz (R.short-edge _ _) = short fx (pair .fst) (pair .snd)
        where pair = Pair.one-power k y z (N.inj-m+ {m = 1} (sym (cong (_+ (degree y + degree z)) (cong degree fx)) ∙ total))
      solve R.longOdd R.startOne R.startHigh fx sy sz R.long-edge = mixed-row (fx .fst) sy
        (mixed (start z) (end x) (end y) (end z) sz (fx .snd) (subst (λ s → suc s ≤ end y) sy (advances y)) (advances z)
          (three-endpoints x y z ∙ cong₂ _+_ total (cong₂ _+_ (cong P (fx .fst)) (cong (_+ P (start z)) (cong P sy))) ∙ shuffle (P k) (P (start z))))

  exhaustive : (w : R.Triple Cell) → R.total w ≡ d → Σ[ o ∈ R.Order ] let x , y , z = R.order o w in Shape x y z
  exhaustive w h = o , classify (v .fst) (v .snd .fst) (v .snd .snd) (R.total-order o w ∙ h) normal
    where
    choice = R.exhaustive w (P (2 + r)) h
    o = choice .fst
    v = R.order o w
    normal = choice .snd
