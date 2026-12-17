{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTwoStable where

-- Compare η₃η₄μ₅ with the canonical μ η². Only the interchange
-- in stem ten is needed, once on either side of the composite.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Relation.Nullary using (¬_)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η)
open import SuspensionComposition using (iterate; raise; module Post)
open import MuClassification using (Candidate)
open import NineClassification using (μ)
import MuProduct as M
import EtaShift as Shift
import EtaTwoSurvival as Low
import EtaTwoCoordinates as C
import SeventhDetection as D
import NineNu
open ST using (∣_∣₂)
open IsGroupHom

E⁴ = iterate 13 2 4
E¹⁰ = iterate 13 2 10

private
  left = compGroupHom (iterate 21 11 2) (π'∘∙Hom 23 (η 10))
  abstract
    reorder : (u : fst M.Nine) → fst left (fst M.right u) ≡ fst M.again (fst Shift.left u)
    reorder = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst (π'∘∙Hom 23 (η 10))) (Post.natural 21 20 11 (raise 19 10 1 u) 2 ∣ η 18 ∣₂)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 10) (raise 19 10 3 u) (η 20))
          ∙ cong (_∘∙ η 20) (sym (suspend-composite-at 12 21 (η 9) (raise 19 10 2 u))))

module At (c : Candidate) where
  open Low.At c public
  at-seven = fst E⁴ z
  abstract
    marked : fst E¹⁰ z ≡ M.μη²
    marked = Post.natural 12 2 1 HopfMap 11 (C.With.y c)
      ∙ cong (fst left) (Post.natural 11 2 1 HopfMap 10 (D.On.m c) ∙ Shift.commutes (μ c))
      ∙ reorder (μ c) ∙ cong (fst M.again) (Shift.commutes (μ c)) ∙ sym (M.μη²-computes c)

    reflect : M.μη² ≡ 1π' 24 → at-seven ≡ 1π' 18
    reflect q = NineNu.reflect (fst (iterate 13 2 2) z) (marked ∙ q)

    preserve : at-seven ≡ 1π' 18 → M.μη² ≡ 1π' 24
    preserve q = sym marked ∙ cong (fst (iterate 17 6 6)) q ∙ pres1 (snd (iterate 17 6 6))

    detects : ¬ (at-seven ≡ 1π' 18) → ¬ (M.μη² ≡ 1π' 24)
    detects nz q = nz (reflect q)
