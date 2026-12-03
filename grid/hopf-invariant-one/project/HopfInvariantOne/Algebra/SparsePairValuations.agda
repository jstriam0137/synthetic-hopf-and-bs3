{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparsePairValuations where

-- Exhaustive classification of the two remaining edges after removing
-- 0→1 in the two sparse internal degrees. Equal starts are handled
-- by binary carries; unequal starts are handled by exact valuations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order as Ord hiding (eq; lt; gt)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree)
open import HopfInvariantOne.Algebra.BinaryEdgeEndpoints using (Cell; degree; start; end; two-endpoints; advances)
import HopfInvariantOne.Algebra.DyadicValuation as V
import HopfInvariantOne.Algebra.DyadicSmallSums as S
import HopfInvariantOne.Algebra.DyadicExponents as X

private
  positive : (s : ℕ) → 1 ≤ P s
  positive zero = ≤-refl
  positive (suc s) = ≤-trans (positive s) ≤SumLeft
  dyadic-positive : (c s : ℕ) → 1 ≤ V.dyadic c s
  dyadic-positive c s = ≤-trans (positive s) ≤SumLeft
  positive-tail : (a c : ℕ) → 1 ≤ c → a + c ≡ 1 → (a ≡ 0) × (c ≡ 1)
  positive-tail zero c pos equal = refl , equal
  positive-tail (suc a) c pos equal = Empty.rec (<-irrefl {m = 1} (subst (2 ≤_) equal (≤-+-≤ (suc-≤-suc zero-≤) pos)))
  zero-row : (j : ℕ) → xiDegree j ≡ 0 → j ≡ 0
  zero-row zero equal = refl
  zero-row (suc j) equal = Empty.rec (N.snotz equal)

one-power : (j : ℕ) (x y : Cell) → degree x + degree y ≡ P j
  → (start x ≡ start y) × S.Permutation₂ (end x) (end y) j (suc (start x))
one-power j (a , s) (b , t) total = ordered (s Ord.≟ t)
  where
  neq-start : (a s b t : ℕ) → s < t → degree (a , s) + degree (b , t) ≡ P j → ⊥
  neq-start a s b t strict equal = ¬-<-zero
    (subst (1 ≤_) (V.unique (coefficient .fst) s 0 j (sym (coefficient .snd) ∙ equal ∙ sym (N.·-identityˡ _)) .fst)
      (≤-trans (dyadic-positive (xiDegree b) (strict .fst)) ≤SumRight))
    where coefficient = V.unequal-starts (xiDegree a) s (xiDegree b) t strict
  ordered : Ord.Trichotomy s t → (s ≡ t) × S.Permutation₂ (end (a , s)) (end (b , t)) j (suc s)
  ordered (Ord.lt strict) = Empty.rec (neq-start a s b t strict total)
  ordered (Ord.gt strict) = Empty.rec (neq-start b t a s strict (N.+-comm (degree (b , t)) (degree (a , s)) ∙ total))
  ordered (Ord.eq same) = same , S.two-sums _ _ j (suc s)
    (two-endpoints (a , s) (b , t) ∙ cong₂ _+_ total (cong (P s +_) (cong P (sym same))))

data ThreeShape (j : ℕ) (x y : Cell) : Type₀ where
  neighbours : start x ≡ j → end x ≡ suc j → start y ≡ suc j → end y ≡ suc (suc j) → ThreeShape j x y
  long-square : suc (start x) ≡ j → start y ≡ start x → end x ≡ suc j → end y ≡ suc j → ThreeShape j x y

private
  shuffle3 : (a b : ℕ) → 3 · a + b ≡ a + ((a + a) + b)
  shuffle3 a b = solveℕ!
  twice-mid : (a : ℕ) → a + ((a + a) + a) ≡ (a + a) + (a + a)
  twice-mid a = solveℕ!
  ordered-three : (j a s b t : ℕ) → s < t → degree (a , s) + degree (b , t) ≡ 3 · P j → ThreeShape j (a , s) (b , t)
  ordered-three j a s b t (v , path) total = neighbours (fields .snd)
    (cong (λ z → suc z + s) az ∙ cong suc (fields .snd)) tu
    (cong (λ z → suc z + t) bz ∙ cong suc tu)
    where
    coeff = V.unequal-starts (xiDegree a) s (xiDegree b) t (v , path)
    fields = V.unique (coeff .fst) s 1 j (sym (coeff .snd) ∙ total)
    one = positive-tail (xiDegree a) (V.dyadic (xiDegree b) v) (dyadic-positive (xiDegree b) v) (fields .fst)
    az = zero-row a (one .fst)
    remainder = V.unique (xiDegree b) v 0 0 (one .snd)
    bz = zero-row b (remainder .fst)
    tu = sym path ∙ cong (_+ suc s) (remainder .snd) ∙ cong suc (fields .snd)

  equal-three : (j a s b t : ℕ) → s ≡ t → degree (a , s) + degree (b , t) ≡ 3 · P j → ThreeShape j (a , s) (b , t)
  equal-three j a s b t same total = check (N.discreteℕ (suc s) j) (N.discreteℕ (suc s) (suc j))
    where
    c = end (a , s)
    e = end (b , t)
    ends : P c + P e ≡ P j + (P (suc j) + P (suc s))
    ends = two-endpoints (a , s) (b , t) ∙ cong₂ _+_ total (cong (P s +_) (cong P (sym same))) ∙ shuffle3 (P j) (P (suc s))
    square : suc s ≡ j → S.Permutation₂ c e (suc j) (suc j) → ThreeShape j (a , s) (b , t)
    square sj (inl (cend , eend)) = long-square sj (sym same) cend eend
    square sj (inr (cend , eend)) = long-square sj (sym same) cend eend
    bad : s ≡ j → S.Permutation₂ c e j (suc (suc j)) → ⊥
    bad sj (inl (cstart , _)) = <-irrefl (subst (s <_) (cstart ∙ sym sj) (advances (a , s)))
    bad sj (inr (_ , estart)) = <-irrefl (subst (t <_) (estart ∙ sym sj ∙ same) (advances (b , t)))
    check : Cubical.Relation.Nullary.Dec (suc s ≡ j) → Cubical.Relation.Nullary.Dec (suc s ≡ suc j) → ThreeShape j (a , s) (b , t)
    check (yes sj) _ = square sj (S.two-sums c e (suc j) (suc j)
      (ends ∙ cong (λ n → P j + (P (suc j) + P n)) sj ∙ twice-mid (P j)))
    check (no _) (yes sj) = Empty.rec (bad (N.injSuc sj) (S.two-sums c e j (suc (suc j))
      (ends ∙ cong (λ n → P j + (P (suc j) + P n)) sj)))
    check (no nej) (no nenext) = Empty.rec (X.shorter-impossible (j ∷ suc j ∷ suc s ∷ []) (c ∷ e ∷ [])
      (S.fresh₃ j (suc j) (suc s) (λ h → N.sucn≠n (sym h)) (λ h → nej (sym h)) (λ h → nenext (sym h))) ≤-refl
      (S.triple-value j (suc j) (suc s) ∙ sym ends ∙ sym (S.double-value c e)))

three-powers : (j : ℕ) (x y : Cell) → degree x + degree y ≡ 3 · P j → ThreeShape j x y ⊎ ThreeShape j y x
three-powers j (a , s) (b , t) total with s Ord.≟ t
... | Ord.lt strict = inl (ordered-three j a s b t strict total)
... | Ord.eq same = inl (equal-three j a s b t same total)
... | Ord.gt strict = inr (ordered-three j b t a s strict (N.+-comm (degree (b , t)) (degree (a , s)) ∙ total))
