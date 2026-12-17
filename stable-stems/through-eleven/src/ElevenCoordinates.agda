{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenCoordinates where

-- Residues of the three primary generators in the chart modulo 504.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import ElevenComplete using (Candidate; Root; parts; chart; module Two; module Three; module Seven)
open import ElevenStability using (Stable; stabilize)
open import CyclicResidues using (residues)
import ElevenTwoBound

module At (d : Candidate) (w : Root) where
  private
    module A = GroupStr (snd Stable)
    module B = ElevenTwoBound.Detected.Complete Two.nonzero d Two.upper
    module C = Three.Stable 0
    module D = Seven.Stable 0
    p = fst (fst (parts d w))
    zero₈ = cong fst (IsGroupHom.pres1 (snd B.chart))
    zero₉ = cong fst (IsGroupHom.pres1 (snd (C.marked w)))
    zero₇ = cong fst (IsGroupHom.pres1 (snd D.chart))
    abstract
      odd-zero : (x : fst Stable) → x A.· (fst (fst (fst (C.marked w)) (0 , tt)) A.·
        fst (fst (fst D.chart) (0 , tt))) ≡ x
      odd-zero x = cong (x A.·_) (cong₂ A._·_ zero₉ zero₇ ∙ A.·IdL _) ∙ A.·IdR _

  read = fst (fst (chart d w))

  abstract
    at-two : read (441 , tt) ≡ fst d
    at-two = cong p (residues 441) ∙ odd-zero _ ∙ B.mark

    at-three : read (280 , tt) ≡ fst stabilize (Three.x w)
    at-three = cong p (residues 280)
      ∙ cong₂ A._·_ zero₈ (cong₂ A._·_ (C.one w) zero₇ ∙ A.·IdR _) ∙ A.·IdL _

    at-seven : read (288 , tt) ≡ D.element
    at-seven = cong p (residues 288)
      ∙ cong₂ A._·_ zero₈ (cong₂ A._·_ zero₉ (cong fst D.at-one) ∙ A.·IdL _) ∙ A.·IdL _

    double : read (378 , tt) ≡ Two.twice-bracket
    double = cong p (residues 378) ∙ odd-zero _ ∙ sym (Two.computes d)

    half : read (252 , tt) ≡ Two.μη²
    half = cong p (residues 252) ∙ odd-zero _ ∙ Two.identity d
