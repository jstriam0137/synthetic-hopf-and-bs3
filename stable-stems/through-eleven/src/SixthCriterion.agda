{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthCriterion where

-- Reduce detection of μ η² to tests on S⁵ and S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν²)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (iterate)
open import EleventhDescent using (B; E₆)
open import SixthImage using (attaching; module W; trace)
open import MuClassification using (Candidate)
open import MuProduct using (μη²)
import StemSeven.EtaPre as Pre
import FifthImage
import EtaTwoStable
import ElevenReversal as R
import EleventhStemCandidate as E
open S using (∣_∣₂)
open IsGroupHom

wν² : fst B
wν² = ∣ W.w ∘∙ Stem.suspend 6 ν² 3 ∣₂

private
  e = fst (sixth-stem 3)
  pre = Pre.With.At.by (Stem.suspend 6 ν² 3) (S₊∙ 7)
  Cases : fst B → Type₀
  Cases x = (x ≡ 1π' 17) ⊎ (x ≡ wν²)
  abstract
    at : (i : Fin 2) → Cases (fst attaching (fst e i))
    at (0 , _) = inl (cong (fst attaching) (pres1 (snd (sixth-stem 3))) ∙ pres1 (snd attaching))
    at (1 , _) = inr (cong (fst attaching) (sixth-stem-at-one 3))
    at (2 , ())

abstract
  killed : isInKer E₆ wν²
  killed = cong ∣_∣₂ (suspend-composite-at 10 16 W.w (Stem.suspend 6 ν² 3))
    ∙ cong (fst pre) W.square-suspends-to-zero ∙ pres1 (snd pre)

  kernel : (x : fst B) → isInKer E₆ x ≡ T.∥ Cases x ∥₁
  kernel x = hPropExt (S.squash₂ _ _) T.squash₁
    (λ q → T.map (λ { (v , t) → subst Cases (cong (fst attaching) (secEq e v) ∙ t)
      (at (invEq e v)) }) (trace x q))
    (T.rec (S.squash₂ _ _) (Sum.rec (λ p → cong (fst E₆) p ∙ pres1 (snd E₆))
      (λ p → cong (fst E₆) p ∙ killed)))

module At (c : Candidate) where
  open EtaTwoStable.At c public
  at-five = fst (iterate 13 2 2) z
  at-six = fst (iterate 13 2 3) z
  Survives = ¬ (at-five ≡ 1π' 16)
  Separate = ¬ (at-six ≡ wν²)

  abstract
    sufficient : Survives → Separate → ¬ (μη² ≡ 1π' 24)
    sufficient nz neq = detects λ q → T.rec Empty.isProp⊥
      (Sum.rec (λ p → nz (FifthImage.reflect z p)) neq)
      (transport (kernel at-six) q)

    necessary : ¬ (μη² ≡ 1π' 24) → Survives × Separate
    necessary nz = (λ p → nz (preserve (cong (fst (iterate 15 4 2)) p
      ∙ pres1 (snd (iterate 15 4 2))))) ,
      (λ q → nz (preserve (cong (fst E₆) q ∙ killed)))

    order-eight : Survives → Separate → (d : E.Candidate) →
      isMono (R.OnSphere.With.candidate 0 d)
    order-eight nz neq d = R.OnSphere.With.injects 0 d (sufficient nz neq)
