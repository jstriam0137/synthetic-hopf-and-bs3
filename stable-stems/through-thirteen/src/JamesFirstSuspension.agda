{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFirstSuspension where

-- Precomposing ν′ by η gives an element detected by η². Since the
-- source is cyclic of order two, the first James invariant is
-- injective in degree seven and the preceding suspension is zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import ThirdJamesMark using (module L; module On)
open import PrimaryFactor using (d; equation)
open import SuspendedEtaChain using (η₅)
open import StemSeven.JamesEta using (η₆; η₇)
open import StemSeven.TwoRims using (eta-cube)
open import StemSeven.EtaPre using (module With)
open import StemSeven.RimRunJames using (extension)
open import UnstableEta using (cases-seven; a₇)
import JamesTest
import JamesFibreComparison
open IsGroupHom
open S using (∣_∣₂)

E = suspMapπ'Hom {A = S₊∙ 2} 5
product = fst (With.At.by η₅ (S₊∙ 3)) d

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  H = L.H h 5
  private module W = L.With h (JamesFibreComparison.On.j h p) (λ _ → refl) 5

  abstract
    reads : fst H product ≡ ∣ η₅ ∘∙ η₆ ∣₂
    reads = L.Right.natural 5 4 η₅ h d ∙ cong (S.map (_∘∙ η₆)) (On.mark h p d equation)

    survives : isInKer H product → ⊥
    survives z = eta-cube (cong ∣_∣₂ (sym (∘∙-assoc η₅ η₆ η₇))
      ∙ cong (fst (With.At.by η₆ (S₊∙ 5))) (sym reads ∙ z)
      ∙ pres1 (snd (With.At.by η₆ (S₊∙ 5))))

    identifies : product ≡ a₇
    identifies = T.rec (S.squash₂ _ _) (λ
      { (inl e) → Empty.rec (survives (cong (fst H) e ∙ pres1 (snd H)))
      ; (inr e) → e }) (cases-seven product)

    injective : isInjective H
    injective y z = T.rec (S.squash₂ _ _) (λ
      { (inl e) → e
      ; (inr e) → Empty.rec (survives (cong (fst H) (identifies ∙ sym e) ∙ z)) }) (cases-seven y)

    zero : (y : π' 6 (S₊∙ 2)) → isInKer E y
    zero y = injective _ (W.annihilate y)

abstract
  zero : (y : π' 6 (S₊∙ 2)) → isInKer E y
  zero y = T.rec (S.squash₂ _ _) (λ { (h , p) → At.zero h p y }) extension
