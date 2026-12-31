{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFourSteps where

-- Four suspensions preserve bracket membership after identifying the
-- outer maps with the specified representatives.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')
open import SuspensionComposition using (S; iterate; raise)
open import HigherStems.ScalarComposition using (degree)
import HigherStems.Toda as Toda
import TodaRaise
open ST using (∣_∣₂)

module By {m n d : ℕ} (k : ℕ) (f : S n →∙ S d) (h : S m →∙ S n) where
  module A = TodaRaise.Twice k f h
  module B = TodaRaise.Twice k (raise n d 2 f) (raise m n 2 h)
  module Start = Toda.Bracket f (degree n k) h
  module End (u : S (4 + n) →∙ S (4 + d)) (v : S (4 + m) →∙ S (4 + n)) =
    Toda.Bracket u (degree (4 + n) k) v
  abstract
    send : (u : S (4 + n) →∙ S (4 + d)) (v : S (4 + m) →∙ S (4 + n))
      → ∣ raise n d 4 f ∣₂ ≡ ∣ u ∣₂ → ∣ raise m n 4 h ∣₂ ≡ ∣ v ∣₂
      → (x : π' (suc (suc m)) (S d)) → Start.Member x
      → End.Member u v (fst (iterate (suc m) d 4) x)
    send u v l r x b = T.rec2 T.squash₁
      (λ (p : raise n d 4 f ≡ u) (q : raise m n 4 h ≡ v) →
        transport (λ i → End.Member (p i) (q i) (fst (iterate (suc m) d 4) x))
          (B.send (fst (iterate (suc m) d 2) x) (A.send x b)))
      (Iso.fun ST.PathIdTrunc₀Iso l) (Iso.fun ST.PathIdTrunc₀Iso r)
