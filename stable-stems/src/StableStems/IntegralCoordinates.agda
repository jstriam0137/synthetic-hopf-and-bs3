{-# OPTIONS --safe --cubical --guardedness #-}
module StableStems.IntegralCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; isEquiv; secEq)
open import Cubical.Data.Int using (ℤ; pos; -_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (1∈Im→isEquivℤ)
import HopfInvariantSection as Sections

-- An exact integer column and an invariant that reads its generator
-- as ±1 give product coordinates. The second coordinate is the boundary.
module Split {A D : Group₀} (column : GroupHom ℤGroup A) (boundary : GroupHom A D)
  (invariant : GroupHom A ℤGroup) (exact : IsExact column boundary)
  (onto : isSurjective boundary)
  (unit : let k = fst invariant (fst column (pos 1)) in (k ≡ pos 1) ⊎ (k ≡ - pos 1)) where

  private
    module S = Sections.Split column boundary invariant exact onto unit
    module B = GroupStr (snd A)
    module F = GroupStr (snd D)
    module Z = GroupStr (snd ℤGroup)
    open IsGroupHom

    orientation = compGroupHom column invariant
    orientation-equiv : isEquiv (fst orientation)
    orientation-equiv = 1∈Im→isEquivℤ orientation (at-one unit)
      where
      at-one : (fst orientation (pos 1) ≡ pos 1) ⊎ (fst orientation (pos 1) ≡ - pos 1)
        → isInIm orientation (pos 1)
      at-one (inl p) = T.∣ pos 1 , p ∣₁
      at-one (inr p) = T.∣ - pos 1 , presinv (snd orientation) (pos 1) ∙ cong -_ p ∣₁

    read : GroupHom A (DirProd ℤGroup D)
    fst read a = fst invariant a , fst boundary a
    snd read = makeIsGroupHom λ a b → ≡-× (pres· (snd invariant) a b) (pres· (snd boundary) a b)

    abstract
      inj : isInjective read
      inj a p = sym (S.section-unique a (cong fst p)) ∙ cong (fst S.section) (cong snd p)
        ∙ pres1 (snd S.section)

      surj : isSurjective read
      surj (z , d) = T.∣ (fst column k B.· fst S.section d) , ≡-×
        (pres· (snd invariant) _ _ ∙ cong₂ Z._·_ (secEq e z) (S.section-invariant d) ∙ Z.·IdR z)
        (pres· (snd boundary) _ _ ∙ cong₂ F._·_ (im∈ker (exact _) T.∣ k , refl ∣₁)
          (S.section-boundary d) ∙ F.·IdL d) ∣₁
        where
        e : ℤ ≃ ℤ
        e = fst orientation , orientation-equiv
        k : ℤ
        k = invEq e z

    bij : BijectionIso A (DirProd ℤGroup D)
    BijectionIso.fun bij = read
    BijectionIso.inj bij = inj
    BijectionIso.surj bij = surj

  coordinates : GroupEquiv A (DirProd ℤGroup D)
  coordinates = BijectionIsoToGroupEquiv bij

  coordinates-β : (a : fst A) → fst (fst coordinates) a ≡ (fst invariant a , fst boundary a)
  coordinates-β a = refl
