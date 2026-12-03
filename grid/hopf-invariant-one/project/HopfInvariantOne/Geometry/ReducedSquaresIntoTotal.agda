{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedSquaresIntoTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp→isSet)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomGr)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.SteenrodSource.TotalCoefficientWords as Total
import HopfInvariantOne.Algebra.AdemRewritingSoundness as Sound
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.IteratedTopSquare using (forget)

output : ℕ → Word → ℕ
output n [] = n
output n (a ∷ w) = output n w + a

module At (X : Pointed₀) where
  private
    module T = Total.Construction (X .fst) using (module T; Sq-rep)
    module O = Adem.Construction (X .fst) using (action)
  module Words = Sound.Construction T.T.total O.action using (evaluate)
  Red : ℕ → Type₀
  Red n = coHomRed n ℤ/2 X
  forget-hom : (n : ℕ) → AbGroupHom (coHomRedGr n ℤ/2 X) (coHomGr n ℤ/2 (X .fst))
  forget-hom n .fst = forget X n
  forget-hom n .snd = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → refl)
  embed : (n : ℕ) → AbGroupHom (coHomRedGr n ℤ/2 X) T.T.total
  embed n = compGroupHom (forget-hom n) (T.T.ι-hom n)

  abstract
    faithful : (n : ℕ) (x y : Red n) → embed n .fst x ≡ embed n .fst y → x ≡ y
    faithful n = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f g p →
      PT.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) q))
        (Iso.fun ST.PathIdTrunc₀Iso (T.T.ι-injective n p))
    square : (n i : ℕ) (x : Red n) → embed (n + i) .fst (SqRed⁺ n i x) ≡ T.T.Sq i .fst (embed n .fst x)
    square n i = ST.elim (λ _ → isProp→isSet (AbGroupStr.is-set (T.T.total .snd) _ _)) λ f → sym (T.Sq-rep n i (f .fst))

  reduced-word : (n : ℕ) (w : Word) → Red n → Red (output n w)
  reduced-word n [] x = x
  reduced-word n (a ∷ w) x = SqRed⁺ (output n w) a (reduced-word n w x)

  word-agrees : (n : ℕ) (w : Word) (x : Red n) → embed (output n w) .fst (reduced-word n w x) ≡ Words.evaluate w (embed n .fst x)
  word-agrees n [] x = refl
  word-agrees n (a ∷ w) x = square (output n w) a (reduced-word n w x) ∙ cong (T.T.Sq a .fst) (word-agrees n w x)
