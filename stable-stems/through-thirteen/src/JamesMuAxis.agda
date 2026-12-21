{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesMuAxis where

-- The ν′₃ composite is defined on homotopy classes. Its double
-- suspension vanishes already on S⁵, by E²ν′₃ = 2ν₅.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import Cubical.Data.Int.Base using (pos)
open import ThreeByThree using (send; Period)
open import ThreeImage using (bottom)
open import EtaTwoFibre using (next)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThirdJamesMark using (module L)
open import PrimaryFactor using (d; equation)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import MuClassification using (module Charts; simultaneous)
open import StemSeven.FourthStem using (q)
open import HopfKernel.Brunerie using (module Quaternionic)
import StemSeven.EtaPre as Pre
import NineJamesFour
import ThirdJamesMark
import JamesTest
open S using (∣_∣₂)

G = π'Gr 15 (S₊∙ 3)
H = π'Gr 15 (S₊∙ 5)
C = π'Gr 12 (S₊∙ 3)
E² = iterate 15 2 2
read = compGroupHom (compGroupHom bottom next) (iterate 13 2 2)

private
  after : π' 6 (S₊∙ 3) → GroupHom C G
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 12 2 3) (π'∘∙Hom 15 a)

  abstract
    two : (x : fst A) → Period 2 A x
    two x = T.rec (S.squash₂ _ _) (λ t → NineJamesFour.Mark.exponent A b
      (Charts.twelve-three t , Charts.mark t) x) simultaneous

axis : GroupHom A G
axis = compGroupHom bottom (after d)

private
  module With (g : S₊∙ 13 →∙ S₊∙ 3) where
    pre = Pre.With.At.by (raise 12 2 4 g) (S₊∙ 5)
    abstract
      moves : (a : π' 6 (S₊∙ 3)) → fst E² (fst (after a) ∣ g ∣₂) ≡
        fst pre (fst (iterate 5 2 2) a)
      moves = S.elim (λ _ → S.isSetPathImplicit) λ u →
        Post.natural 15 5 2 u 2 ∣ raise 12 2 3 g ∣₂

      dies : Period 2 C ∣ g ∣₂ → isInKer E² (fst (after d) ∣ g ∣₂)
      dies p = moves d ∙ cong (fst pre) equation ∙ homPresℤ· pre (fst Quaternionic.E ∣ q ∣₂) (pos 2)
        ∙ send {n = 2} (π'∘∙Hom 17 (raise 6 3 1 q)) ∣ raise 12 2 5 g ∣₂
          (send {n = 2} (iterate 12 2 5) ∣ g ∣₂ p)

  abstract
    zero : (x : fst C) → Period 2 C x → isInKer E² (fst (after d) x)
    zero = S.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ λ _ → S.isSetPathImplicit)
      With.dies

abstract
  twice : (x : fst A) → Period 2 G (fst axis x)
  twice x = send {n = 2} axis x (two x)

  double : (x : fst A) → isInKer E² (fst axis x)
  double x = zero (fst bottom x) (send {n = 2} bottom x (two x))

  stable : (x : fst A) → isInKer (iterate 15 2 12) (fst axis x)
  stable x = cong (fst (iterate 17 4 10)) (double x) ∙ IsGroupHom.pres1 (snd (iterate 17 4 10))

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private
    abstract
      apply : (g : S₊∙ 13 →∙ S₊∙ 3) (a : π' 6 (S₊∙ 3)) →
        fst (L.H h 14) (fst (after a) ∣ g ∣₂) ≡
        S.map (_∘∙ raise 12 2 3 g) (fst (L.H h 4) a)
      apply g = S.elim (λ _ → S.isSetPathImplicit) λ a →
        L.Right.natural 14 4 (raise 12 2 2 g) h ∣ a ∣₂

      formula : (x : fst C) → fst (L.H h 14) (fst (after d) x) ≡ fst (iterate 13 2 2) (fst next x)
      formula = S.elim (λ _ → S.isSetPathImplicit) λ g → apply g d
        ∙ cong (S.map (_∘∙ raise 12 2 3 g)) (ThirdJamesMark.On.mark h p d equation)
        ∙ sym (Post.natural 12 2 1 HopfMap 3 ∣ g ∣₂)

  abstract
    reads : (x : fst A) → fst (L.H h 14) (fst axis x) ≡ fst read x
    reads x = formula (fst bottom x)
