{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module TwoSphereSquareInjective where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivFun; invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (ℤ; pos; abs; _·_; ·IdR; ·rCancel)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (GroupHomℤ→ℤPres·)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Homotopy.HopfInvariant.Brunerie using (Brunerie≡2)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import HopfKernel.Brunerie using (module Critical)

module W = Critical 0

private
  -- An integer column with nonzero detected generator has trivial kernel.
  module Detect {A B : Group ℓ-zero} (d : GroupEquiv ℤGroup A)
    (f : GroupHom A B) (H : GroupHom B ℤGroup) where
    D = GroupEquiv→GroupHom d
    c = compGroupHom (compGroupHom D f) H
    at-one = fst c (pos 1)

    injective : ¬ (at-one ≡ pos 0) → isInjective f
    injective nonzero x null =
      sym (secEq (fst d) x) ∙ cong (fst D) z=0 ∙ IsGroupHom.pres1 (snd D)
      where
      z = invEq (fst d) x
      z=0 : z ≡ pos 0
      z=0 = ·rCancel at-one z (pos 0)
        (sym (GroupHomℤ→ℤPres· c z (pos 1)) ∙ cong (fst c) (·IdR z)
         ∙ cong (λ t → fst H (fst f t)) (secEq (fst d) x)
         ∙ cong (fst H) null ∙ IsGroupHom.pres1 (snd H))
        nonzero

  post = π'∘∙Hom 2 W.w
  H = GroupHom-HopfInvariant-π' 0
  module D = Detect (degree-basis 2) post H

  generator : D.at-one ≡ fst H W.square
  generator = cong (λ t → fst H (fst post t)) (degree-basis-at-one 2)
    ∙ cong (λ g → fst H ∣ g ∣₂) (∘∙-idˡ W.w)

abstract
  square-invariant : abs (fst H W.square) ≡ 2
  square-invariant = Brunerie≡2

  square-mono : isInjective (π'∘∙Hom 2 W.w)
  square-mono = D.injective λ p → snotz
    (sym square-invariant ∙ cong abs (sym generator ∙ p))
