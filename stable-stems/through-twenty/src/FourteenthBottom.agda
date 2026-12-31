{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthBottom where

-- Identify the surviving binary candidate as an actual stable image
-- and show that its double vanishes integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemSeven.FourthStem using (q)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; module Post)
open import FourteenthCriterion using (EvenImage)
open import FourteenCircleImage using (Stable; odd) renaming (E to from-three)
open import FourteenQuaternionicImage using (G; H; from-four; by-ν; top)
open import FourteenQuaternionicAxis using (νd)
open import KappaIndependence using (projection)
import FourteenQuaternionicAxis as Axis
import ElevenStability as Eleven
import ElevenCanonicalTwo as D
import EleventhStemCandidate as E
open IsGroupHom

private
  module A = GroupStr (snd Stable)
  module B = Cokernel from-three (π'-comm 28 {A = S₊∙ 16})
  module R = Axis.Via B.project (λ x → B.kills _ T.∣ x , refl ∣₁)
  f = π'∘∙Hom 17 q

abstract
  realized : isInIm from-four νd
  realized = T.map (λ { (v , t) → fst f (fst (iterate 15 4 2) v) ,
    Post.natural 17 6 3 q 12 (fst (iterate 15 4 2) v) ∙ cong (fst by-ν) t })
    (Eleven.onto D.d)

  twice : Period 2 Stable νd
  twice = T.rec (A.is-set _ _) (λ { (x , t) →
    sym (snd (inverse 4 45 1 11 refl) Stable (pos 2 ℤ[ Stable ]· νd)
      (sym (multiply Stable νd 4 2) ∙ send {n = 8} by-ν D.d (E.eight D.candidate)))
      ∙ cong (pos 1 ℤ[ Stable ]·_) (cong (pos 45 ℤ[ Stable ]·_) (sym t) ∙ odd x)
      ∙ rUnitℤ· Stable (pos 1) }) (top D.d)

  split : (v : fst G) → isInIm from-three (fst from-four v)
    ⊎ isInIm from-three (fst from-four v A.· A.inv νd)
  split v = Sum.map (B.kernel _) (λ t → B.kernel _
    (pres· (snd B.project) _ _ ∙ cong₂ V._·_ t (presinv (snd B.project) νd) ∙ V.·InvR _))
    (R.cases v)
    where module V = GroupStr (snd B.Q)

  necessary : EvenImage → isInKer projection νd
  necessary p = T.rec (GroupStr.is-set (snd KappaIndependence.residues) _ _)
    (λ { (v , t) → cong (fst projection) (sym t) ∙ p (fst (iterate 17 3 1) v) }) realized
