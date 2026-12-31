{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionSmash where

-- Distribute ordinary positive suspensions over Cubical's smash coordinates.
-- The dimension is parenthesized as (k + n), avoiding a transport at each use.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isSetℕ; +-comm)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; -S^; -S^·2; comm⌣S)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙)

abstract
  loop-map : {n m : ℕ} (g : S₊∙ (suc n) →∙ S₊∙ (suc m)) (x : S₊ (suc n)) →
    cong (suspFun (fst g)) (σS x) ≡ σS (fst g x)
  loop-map {n} g x = cong-∙ (suspFun (fst g)) (merid x) (sym (merid (ptSn (suc n))))
    ∙ cong (λ z → merid (fst g x) ∙ sym (merid z)) (snd g)

module On {a b : ℕ} (f : S₊∙ (suc a) →∙ S₊∙ (suc b)) where
  rise : (k : ℕ) → S₊∙ (suc k + suc a) →∙ S₊∙ (suc k + suc b)
  rise zero = suspFun∙ (fst f)
  rise (suc k) = suspFun∙ (fst (rise k))

  abstract
    natural : (k : ℕ) (u : S₊ (suc k)) (v : S₊ (suc a)) →
      fst (rise k) (u ⌣S v) ≡ u ⌣S fst f v
    natural zero base v = refl
    natural zero (loop i) v j = loop-map f v j i
    natural (suc k) north v = refl
    natural (suc k) south v = refl
    natural (suc k) (merid u i) v j =
      (loop-map (rise k) (u ⌣S v) ∙ cong σS (natural k u v)) j i

abstract
  even-swap : (a b k : ℕ) (p : a + b ≡ b + a) (q : a · b ≡ k + k) (u : S₊ a) (v : S₊ b) →
    PathP (λ i → S₊ (p i)) (u ⌣S v) (v ⌣S u)
  even-swap a b k p q u v = toPathP (cong (λ r → subst S₊ r (u ⌣S v))
    (isSetℕ _ _ p (+-comm a b)) ∙ cong (subst S₊ (+-comm a b))
      (sym (-S^·2 k (u ⌣S v)) ∙ cong (λ l → -S^ l (u ⌣S v)) (sym q))
    ∙ sym (comm⌣S v u))
