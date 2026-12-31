{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FirstSquare where

-- The first square with a successor output degree. This interface
-- is convenient in exact sequences and differs only by reindexing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first; first-word)
import SteenrodShift as Shift

abstract
  natural : {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) (x : fst (H Y n)) →
    coHomFun∙ (suc n) f (fst (first {Y} n) x) ≡ fst (first {X} n) (coHomFun∙ n f x)
  natural {X} {Y} f n x = At.R.faithful X (suc n) _ _
    (Shift.On.word {0} {suc n} {Y} {X} (Shift.pull f (suc n)) n (1 ∷ [])
      Cubical.Data.Nat.Order.≤-sucℕ x (suc n) (+-suc n zero ∙ cong suc (+-zero n))
      ≤-refl (fst (first {Y} n) x) (first-word {X = Y} {n = n} x)
      ∙ sym (first-word {X = X} {n = n} (coHomFun∙ n f x)))

  standard : {X : Pointed₀} (n : ℕ) (p : suc n ≡ n + 1) (x : fst (H X n)) →
    subst (λ d → coHomRed d ℤ/2 X) p (fst (first {X} n) x) ≡ Sq.SqRed⁺ n 1 x
  standard {X} n p x = At.R.faithful X (n + 1) _ _
    (sym (λ i → fst (At.R.embed X (p i))
      (subst-filler (λ d → coHomRed d ℤ/2 X) p (fst (first {X} n) x) i))
      ∙ first-word {X = X} {n = n} x ∙ sym (At.R.square X n 1 x))
