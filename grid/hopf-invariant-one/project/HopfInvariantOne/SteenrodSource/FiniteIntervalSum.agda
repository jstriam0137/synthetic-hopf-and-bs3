{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.FiniteIntervalSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
  using (sum≤; sum-helper≤)
import HopfInvariantOne.Algebra.PrimaryAdem as Primary

-- No set truncation is required: the same finite-interval reindexing
-- applies directly to the addition paths of an EM space.
module Generic {ℓ} (A : Type ℓ) (z : A) (_⊕_ : A → A → A)
  (right-unit : (x : A) → x ⊕ z ≡ x)
  (left-unit : (x : A) → z ⊕ x ≡ x)
  (assoc : (x y w : A) → x ⊕ (y ⊕ w) ≡ (x ⊕ y) ⊕ w)
  (comm : (x y : A) → x ⊕ y ≡ y ⊕ x) where

  sumBelow : ℕ → (ℕ → A) → A
  sumBelow zero f = z
  sumBelow (suc n) f = f n ⊕ sumBelow n f

  sum-cong : (n : ℕ) (f g : ℕ → A)
    → ((j : ℕ) → j < n → f j ≡ g j) → sumBelow n f ≡ sumBelow n g
  sum-cong zero f g pointwise = refl
  sum-cong (suc n) f g pointwise = cong₂ _⊕_
    (pointwise n (0 , refl))
    (sum-cong n f g (λ j p → pointwise j (≤-trans p (1 , refl))))

  sum-zero : (n : ℕ) (f : ℕ → A)
    → ((j : ℕ) → j < n → f j ≡ z) → sumBelow n f ≡ z
  sum-zero zero f zeros = refl
  sum-zero (suc n) f zeros = cong₂ _⊕_
    (zeros n (0 , refl))
    (sum-zero n f (λ j p → zeros j (≤-trans p (1 , refl))))
    ∙ right-unit z

  sum-split : (start count : ℕ) (f : ℕ → A)
    → sumBelow (start + count) f
      ≡ sumBelow count (λ j → f (start + j)) ⊕ sumBelow start f
  sum-split start zero f = cong (λ n → sumBelow n f) (+-zero start)
    ∙ sym (left-unit (sumBelow start f))
  sum-split start (suc count) f = cong (λ n → sumBelow n f) (+-suc start count)
    ∙ cong (f (start + count) ⊕_) (sum-split start count f)
    ∙ assoc (f (start + count)) (sumBelow count (λ j → f (start + j))) (sumBelow start f)

  ascending-helper : (M : ℕ) (f : ℕ → A) (n : ℕ) (p : n ≤ M)
    → sum-helper≤ M (λ j _ → f j) _⊕_ n p ≡ sumBelow (suc n) f
  ascending-helper M f zero p = sym (right-unit (f 0))
  ascending-helper M f (suc n) p =
    cong (_⊕ f (suc n)) (ascending-helper M f n (≤-trans (1 , refl) p))
    ∙ comm (sumBelow (suc n) f) (f (suc n))

  ascending-descending : (M : ℕ) (f : ℕ → A)
    → sum≤ M (λ j _ → f j) _⊕_ ≡ sumBelow (suc M) f
  ascending-descending M f = ascending-helper M f M (0 , refl)

  interval : (M start len : ℕ) (f : ℕ → A)
    → start + len ≤ M
    → ((j : ℕ) → j < start → f j ≡ z)
    → ((j : ℕ) → start + len < j → j ≤ M → f j ≡ z)
    → sum≤ M (λ j _ → f j) _⊕_
      ≡ sumBelow (suc len) (λ ell → f (start + ell))
  interval M start len f bound before after =
    ascending-descending M f
    ∙ cong (λ n → sumBelow n f) (sym cover)
    ∙ sum-split cut gap f
    ∙ cong (_⊕ sumBelow cut f) suffix-zero
    ∙ left-unit (sumBelow cut f)
    ∙ cong (λ n → sumBelow n f) (sym (+-suc start len))
    ∙ sum-split start (suc len) f
    ∙ cong (sumBelow (suc len) (λ ell → f (start + ell)) ⊕_)
        (sum-zero start f before)
    ∙ right-unit (sumBelow (suc len) (λ ell → f (start + ell)))
    where
    cut : ℕ
    cut = suc (start + len)
    gap : ℕ
    gap = bound .fst
    cover : cut + gap ≡ suc M
    cover = +-comm cut gap ∙ +-suc gap (start + len) ∙ cong suc (bound .snd)

    suffix-bound : (j : ℕ) → j < gap → cut + j ≤ M
    suffix-bound j p = pred-≤-pred
      (subst (λ n → n ≤ suc M) (+-suc cut j)
        (subst (cut + suc j ≤_) cover
          (≤-+ˡ {m = suc j} {n = gap} {k = cut} p)))

    suffix-zero : sumBelow gap (λ j → f (cut + j)) ≡ z
    suffix-zero = sum-zero gap (λ j → f (cut + j))
      (λ j p → after (cut + j)
        (≤SumLeft {n = cut} {k = j}) (suffix-bound j p))

  -- Extend a bound-dependent family by zero. Proof irrelevance of the
  -- natural-number bound is proved in the pinned library, not postulated.
  extend : (M : ℕ) → ((j : ℕ) → j ≤ M → A) → ℕ → A
  extend M f j with Dichotomyℕ j M
  ... | inl p = f j p
  ... | inr _ = z

  extend-below : (M : ℕ) (f : (j : ℕ) → j ≤ M → A) (j : ℕ) (p : j ≤ M)
    → extend M f j ≡ f j p
  extend-below M f j p with Dichotomyℕ j M
  ... | inl q = cong (f j) (isProp≤ q p)
  ... | inr q = Empty.rec (<-irrefl (≤<-trans p q))

  interval-bounded : (M start len : ℕ) (f : (j : ℕ) → j ≤ M → A)
    → start + len ≤ M
    → ((j : ℕ) → j < start → (p : j ≤ M) → f j p ≡ z)
    → ((j : ℕ) → start + len < j → (p : j ≤ M) → f j p ≡ z)
    → sum≤ M f _⊕_ ≡ sumBelow (suc len) (λ ell → extend M f (start + ell))
  interval-bounded M start len f bound before after =
    cong (λ h → sum≤ M h _⊕_)
      (funExt λ j → funExt λ p → sym (extend-below M f j p))
    ∙ interval M start len (extend M f) bound before' after'
    where
    before' : (j : ℕ) → j < start → extend M f j ≡ z
    before' j p = extend-below M f j q ∙ before j p q
      where
      q : j ≤ M
      q = ≤-trans (<-weaken p) (≤-trans (≤SumLeft {n = start} {k = len}) bound)

    after' : (j : ℕ) → start + len < j → j ≤ M → extend M f j ≡ z
    after' j p q = extend-below M f j q ∙ after j p q

  interval-values : (M start len : ℕ) (f : (j : ℕ) → j ≤ M → A) (g : ℕ → A)
    → start + len ≤ M
    → ((j : ℕ) → j < start → (p : j ≤ M) → f j p ≡ z)
    → ((j : ℕ) → start + len < j → (p : j ≤ M) → f j p ≡ z)
    → ((ell : ℕ) → ell ≤ len → (p : start + ell ≤ M) → f (start + ell) p ≡ g ell)
    → sum≤ M f _⊕_ ≡ sumBelow (suc len) g
  interval-values M start len f g bound before after values =
    interval-bounded M start len f bound before after
    ∙ sum-cong (suc len) (λ ell → extend M f (start + ell)) g pointwise
    where
    pointwise : (ell : ℕ) → ell < suc len → extend M f (start + ell) ≡ g ell
    pointwise ell p = extend-below M f (start + ell) q ∙ values ell (pred-≤-pred p) q
      where
      q : start + ell ≤ M
      q = ≤-trans (≤-+ˡ {m = ell} {n = len} {k = start} (pred-≤-pred p)) bound

module Group {ℓ} (G : AbGroup ℓ) where
  open AbGroupStr (G .snd) renaming (_+_ to _+G_)
  module S = Generic (G .fst) 0g _+G_ +IdR +IdL +Assoc +Comm
  module P = Primary.Additive G

  sumBelow-agrees : (n : ℕ) (f : ℕ → G .fst) → S.sumBelow n f ≡ P.sumBelow n f
  sumBelow-agrees zero f = refl
  sumBelow-agrees (suc n) f = cong (f n +G_) (sumBelow-agrees n f)

  interval-values : (M start len : ℕ) (f : (j : ℕ) → j ≤ M → G .fst) (g : ℕ → G .fst)
    → start + len ≤ M
    → ((j : ℕ) → j < start → (p : j ≤ M) → f j p ≡ 0g)
    → ((j : ℕ) → start + len < j → (p : j ≤ M) → f j p ≡ 0g)
    → ((ell : ℕ) → ell ≤ len → (p : start + ell ≤ M) → f (start + ell) p ≡ g ell)
    → sum≤ M f _+G_ ≡ P.sumBelow (suc len) g
  interval-values M start len f g bound before after values =
    S.interval-values M start len f g bound before after values ∙ sumBelow-agrees (suc len) g
