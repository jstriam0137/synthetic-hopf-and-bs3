{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenCollapse where

-- The image of ν in the stable thirteenth group is the kernel
-- on the bottom cell. Surjectivity is detected by the top cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (isInKer; isInIm; isInjective; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import ThirteenImage using (ν-action)
open import ThirteenCells public using (Cν; inc; bottom; top; Zero; top-test)
import ThirteenCells as Cells

module Sequence {P Q X Y : Group₀}
  (s : GroupEquiv P Q) (f : GroupHom Q X) (h : GroupHom X Y)
  (hit : (x : fst X) → isInKer h x → isInIm f x)
  (kill : (v : fst Q) → isInKer h (fst f v)) where
  a = compGroupHom (GroupEquiv→GroupHom s) f
  module Y₀ = GroupStr (snd Y)
  abstract
    exact : (x : fst X) → isInKer h x ≡ isInIm a x
    exact x = hPropExt (Y₀.is-set _ _) T.squash₁
      (λ p → T.map (λ { (v , t) → invEq (fst s) v , cong (fst f) (secEq (fst s) v) ∙ t })
        (hit x p))
      (T.rec (Y₀.is-set _ _) λ { (v , t) → cong (fst h) (sym t) ∙ kill (fst (fst s) v) })

    test : isSurjective a ≡ ((x : fst X) → isInKer h x)
    test i = (x : fst X) → exact x (~ i)

module S = Sequence (Stem.stabilize 10 6) (π'∘∙Hom 27 (ν 10)) bottom Cells.hit Cells.composite

abstract
  criterion : isSurjective ν-action ≡ isInjective top
  criterion = S.test ∙ top-test
