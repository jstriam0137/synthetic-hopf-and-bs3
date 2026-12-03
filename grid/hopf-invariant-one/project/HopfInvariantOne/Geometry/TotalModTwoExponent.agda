{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.TotalModTwoExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; trivGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; 0ₕ; _+ₕ_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.SteenrodSource.TotalSquares as Total

module At {ℓ : Level} (X : Type ℓ) where
  private
    module T = Total.Construction X using (total; module H)
    module G = AbGroupStr (T.total .snd)
    doubles : (n : ℕ) (x : coHom n ℤ/2 X) → _+ₕ_ {n = n} {G = ℤ/2} {A = X} x x ≡ 0ₕ n {G = ℤ/2} {A = X}
    doubles n = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ t → +ₖ≡id-ℤ/2 n (f t))
  abstract
    double-zero : (x : T.total .fst) → x G.+ x ≡ G.0g
    double-zero = T.H.hom-agreement T.total (addGroupHom T.total T.total idGroupHom idGroupHom)
      trivGroupHom (λ n x → sym (IsGroupHom.pres· (T.H.ι-hom n .snd) x x)
        ∙ cong (T.H.ι n) (doubles n x) ∙ T.H.ι-zero n)
