{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryEpsilon where

-- The primary correction arriving from S⁵ is detected by the
-- James map in degree fourteen. The marked involution z lies in
-- its kernel, since z itself comes from S².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import UnstableClient using (quaternionic)
open import ThirdJamesMark using (module L)
open import PrimaryImage using (V; primary; E₆)
open import PrimaryFactor using (d; equation; formula)
open import LowClassification using (thirteen-five; generator; eleven-three; eleven-two; C₂)
open import SuspendedEtaChain using (η₅)
open import SuspensionComposition using (iterate; module Post)
open import MuClassification using (Candidate)
import FiveClassification as Five
import StemSeven.FourthStem
import NineGeometricKernel as N
import EtaTwoSurvival
import EtaTwoFibre
import JamesFibreComparison
import JamesTest
import ThirdJamesMark
import Cubical.Data.Empty as Empty
open import HopfLiftDesuspension using (lift-over-sphere)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open IsGroupHom
open S using (∣_∣₂)

E₅ = suspMapπ'Hom {A = S₊∙ 5} 12
ε₅ = fst (fst thirteen-five) (1 , tt)
ε₆ = fst E₅ ε₅
read = π'∘∙Hom 13 η₅
b = fst read ε₆

private
  module Hopf where
    f = π'∘∙Hom 10 HopfMap
    threeChart = fst eleven-three
    h = fst (fst eleven-two) (1 , tt)

    abstract
      preimage : (x : fst N.B) → isInIm f x
      preimage = S.elim (λ _ → isProp→isSet T.squash₁) λ u →
        let v , p = lift-over-sphere 8 u in T.∣ S.∣ v ∣₂ , cong S.∣_∣₂ p ∣₁

      hopf : h ≡ fst f generator
      hopf = T.rec (S.squash₂ _ _) (λ { (v , p) →
        decide (invEq threeChart v) (cong (fst f) (secEq threeChart v) ∙ p) }) (preimage h)
        where
        decide : (b : fst C₂) → fst f (fst threeChart b) ≡ h → h ≡ fst f generator
        decide = ℤ/2-elim {A = λ b → fst f (fst threeChart b) ≡ h → h ≡ fst f generator}
          (λ p → Empty.rec (N.survives (cong (fst N.E)
            (sym p ∙ cong (fst f) (pres1 (snd eleven-three)) ∙ pres1 (snd f))
            ∙ pres1 (snd N.E)))) sym

  module A = GroupStr (snd Five.A₄)
  g = π'∘∙Hom 12 StemSeven.FourthStem.q
  f = suspMapπ'Hom {A = S₊∙ 3} 11
  e = fst (quaternionic 11)
  abstract
    back : (x : fst (π'Gr 11 (S₊∙ 3))) → snd (invEq e (fst f x)) ≡ x
    back x = cong (λ z → snd (invEq e z)) (sym (cong (A._· fst f x) (pres1 (snd g)) ∙ A.·IdL _))
      ∙ cong snd (retEq e (1π' 13 , x))
    compute : fst Five.E₄ (fst f N.b) ≡ b
    compute = cong (fst (iterate 10 1 3)) Hopf.hopf
      ∙ Post.natural 10 2 1 HopfMap 3 generator

abstract
  nonzero : ¬ (b ≡ 1π' 14)
  nonzero q = N.survives (sym (back N.b)
    ∙ cong (λ z → snd (invEq e z)) (Five.injective _ (compute ∙ q) ∙ sym (pres1 (snd f)))
    ∙ back (1π' 12))

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = L.With h (JamesFibreComparison.On.j h p) (λ _ → refl) 12
  H = L.H h 12
  test = compGroupHom primary H
  abstract
    suspended : (x : fst (π'Gr 12 (S₊∙ 5))) → fst test (fst E₅ x) ≡ fst read (fst E₅ x)
    suspended = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong (fst H) (formula (Cubical.Homotopy.Group.SuspensionMap.suspMap 12 u))
      ∙ L.Right.natural 12 4 u h d
      ∙ cong (S.map (_∘∙ Cubical.Homotopy.Group.SuspensionMap.suspMap 12 u))
        (ThirdJamesMark.On.mark h p d equation)

    value : fst test ε₆ ≡ b
    value = suspended ε₅

    killed : (c : Candidate) → isInKer H (EtaTwoSurvival.At.z c)
    killed c = J.annihilate (fst EtaTwoFibre.post (EtaTwoSurvival.At.W.y c))

    misses : (c : Candidate) (x : fst (π'Gr 12 (S₊∙ 5))) →
      ¬ (fst primary (fst E₅ x) ≡ EtaTwoSurvival.At.z c)
    misses c x = cases (invEq (fst thirteen-five) x) (secEq (fst thirteen-five) x)
      where
      cases : (i : Fin 2) → fst (fst thirteen-five) i ≡ x →
        ¬ (fst primary (fst E₅ x) ≡ EtaTwoSurvival.At.z c)
      cases (0 , _) t r = EtaTwoSurvival.At.nonzero c (sym r
        ∙ cong (fst (compGroupHom E₅ primary)) (sym t ∙ pres1 (snd thirteen-five))
        ∙ pres1 (snd (compGroupHom E₅ primary)))
      cases (1 , _) t r = nonzero (sym value ∙ cong (fst test) (cong (fst E₅) t)
        ∙ cong (fst H) r ∙ killed c)
      cases (2 , ())
