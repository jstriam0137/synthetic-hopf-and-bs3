{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ReadPrecomposition where

-- Read precomposition on representatives after an arbitrary
-- number of suspensions, without normalizing the suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import SuspensionComposition using (S; raise; iterate; module Post)
open import ReadSuspensions using (on-map)
open ST using (∣_∣₂)

module Pre (n m d : ℕ) (u : S n →∙ S m) where
  pull : (k : ℕ) → π' (suc (k + m)) (S (k + d)) → π' (suc (k + n)) (S (k + d))
  pull k = ST.map (_∘∙ raise n m k u)

  abstract
    natural : (k : ℕ) (x : π' (suc m) (S d)) →
      fst (iterate n d k) (pull 0 x) ≡ pull k (fst (iterate m d k) x)
    natural k = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      Post.natural n m d f k ∣ u ∣₂
        ∙ cong (fst (π'∘∙Hom (k + n) (raise m d k f))) (on-map n m k u)
        ∙ cong (pull k) (sym (on-map m d k f))
