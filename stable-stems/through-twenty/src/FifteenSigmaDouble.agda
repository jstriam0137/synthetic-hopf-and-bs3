{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSigmaDouble where

-- The square on S¹⁵ is a half Whitehead square for the canonical
-- choice of σ as well. Two lifts of the stable square have equal doubles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HopfLiftDesuspension using (suspend-composite-at)
open import FifteenSquareMark
open import MarkedSigmaSquare using (marked-product)
import StemSeven.TorsionTransfer as Transfer
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = GroupStr (snd G)
  module B = GroupStr (snd Stable)
  module C = GroupTheory G
  d = Transfer.Torsion.scale G (π'-comm 27 {A = S₊∙ 15}) 2

module Given (live : Live) where
  private
    abstract
      same : (x : fst G) → fst E x ≡ fst E half → isInKer d (x A.· A.inv half)
      same x z = Sum.rec (λ r → cong (fst d) r ∙ pres1 (snd d))
        (λ r → cong (fst d) r ∙ twice-square)
        (At.kernel live _ (pres· (snd E) x (A.inv half)
          ∙ cong₂ B._·_ z (presinv (snd E) half) ∙ B.·InvR _))

  abstract
    doubles : (x : fst G) → fst E x ≡ fst E half → fst d x ≡ square
    doubles x z = C.·CancelR (A.inv (fst d half))
      (sym (pres· (snd d) x (A.inv half) ∙ cong (fst d x A.·_) (presinv (snd d) half))
        ∙ same x z ∙ sym (A.·InvR (fst d half)) ∙ cong (A._· A.inv (fst d half)) twice)

    product : pos 2 ℤ[ G ]· ∣ σ 6 ∘∙ σ 13 ∣₂ ≡ square
    product = doubles ∣ σ 6 ∘∙ σ 13 ∣₂
      (cong ∣_∣₂ (suspend-composite-at 21 28 (σ 6) (σ 13)) ∙ marked-product ∙ sym (At.mark live))
