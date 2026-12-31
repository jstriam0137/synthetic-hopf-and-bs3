{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedUniversalClass where

-- Every homogeneous word on a suspended class is read in its original
-- degree. We use tagged classes so that the comparison works for words
-- of arbitrary length without transports on the individual entries.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-standard-suspension)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import AdamsTerms using (H; module At)

module From (B : Pointed₀) where
  U : ℕ → Pointed₀
  U zero = B
  U (suc k) = Susp∙ (typ (U k))

  module S (k n : ℕ) = Suspension ℤ/2 (k + n)

  rise : (k n : ℕ) → AbGroupHom (H B n) (H (U k) (k + n))
  rise zero n = idGroupHom
  rise (suc k) n = compGroupHom (rise k n) (S.up k n {A = U k})

  descend : (k n : ℕ) → AbGroupHom (H (U k) (k + n)) (H B n)
  descend zero n = idGroupHom
  descend (suc k) n = compGroupHom (S.down k n {A = U k}) (descend k n)

  abstract
    reads : (k n : ℕ) (x : fst (H B n)) → fst (descend k n) (fst (rise k n) x) ≡ x
    reads zero n x = refl
    reads (suc k) n x = cong (fst (descend k n)) (S.down-up k n {A = U k} (fst (rise k n) x))
      ∙ reads k n x

  private
    Tag : ℕ → Type
    Tag k = Σ[ n ∈ ℕ ] fst (H (U k) n)

    square : (k i : ℕ) → Tag k → Tag k
    square k i (n , x) = n + i , SqRed⁺ n i x

    next : (k : ℕ) → Tag k → Tag (suc k)
    next k (n , x) = suc n , fst (Suspension.up ℤ/2 n {A = U k}) x

    shift : (k : ℕ) → Tag 0 → Tag k
    shift k (n , x) = k + n , fst (rise k n) x

    embed : (k : ℕ) → Tag k → fst (At.V (U k))
    embed k (n , x) = fst (At.R.embed (U k) n) x

    abstract
      commutes : (k i : ℕ) (z : Tag 0) → shift k (square 0 i z) ≡ square k i (shift k z)
      commutes zero i z = refl
      commutes (suc k) i (n , x) = cong (next k) (commutes k i (n , x))
        ∙ cong {B = λ _ → Tag (suc k)} (suc (k + n + i) ,_) (sym (SqRed⁺-standard-suspension (k + n) i (fst (rise k n) x)))

  module A (k : ℕ) = At (U k)
  abstract
    word : (k n : ℕ) (u : fst (H B n)) (w : Word) →
      fst (A.R.embed k (k + output n w)) (fst (rise k (output n w)) (A.R.reduced-word 0 n w u))
      ≡ A.R.Words.evaluate k w (fst (A.R.embed k (k + n)) (fst (rise k n) u))
    word k n u [] = refl
    word k n u (i ∷ w) = cong (embed k) (commutes k i (m , x)) ∙ A.R.square k (k + m) i (fst (rise k m) x)
      ∙ cong (fst (A.T.Sq k i)) (word k n u w)
      where
      m : ℕ
      m = output n w
      x : fst (H B m)
      x = A.R.reduced-word 0 n w u

  -- An opaque interface keeps long suspensions from expanding into
  -- nested equivalences when substituting a concrete source class.
  abstract
    up : (k n : ℕ) → AbGroupHom (H B n) (H (U k) (k + n))
    up = rise

    down : (k n : ℕ) → AbGroupHom (H (U k) (k + n)) (H B n)
    down = descend

    agrees : (k n : ℕ) (u : fst (H B n)) → fst (rise k n) u ≡ fst (up k n) u
    agrees k n u = refl

    retract : (k n : ℕ) (x : fst (H B n)) → fst (down k n) (fst (up k n) x) ≡ x
    retract = reads

    reads-word : (k n : ℕ) (u : fst (H B n)) (w : Word) →
      fst (A.R.embed k (k + output n w)) (fst (up k (output n w)) (A.R.reduced-word 0 n w u))
      ≡ A.R.Words.evaluate k w (fst (A.R.embed k (k + n)) (fst (up k n) u))
    reads-word = word
