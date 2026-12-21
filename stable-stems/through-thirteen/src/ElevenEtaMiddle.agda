{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaMiddle where

-- The involution on S⁷ desuspends. At the lower level its right
-- product with η already vanishes, and five suspensions from S⁷
-- give exactly the middle entry of the marked stable bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.Projection using (D₇)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (fourteen-seven; thirteen-six; module Six)
open import ThreeByThree using (send; Period)
open import OctonionicInvolution using (a; twice; stable)
open import StableStems.Range using (module Stem)
open import LowProducts using (η)
open import MuProduct using (module Right)
open import SuspensionComposition using (iterate)
import StemSeven.EtaPre as Pre
import StemSeven.JamesDescent as D
import MooreToda
import NinthStemCandidate as N
open IsGroupHom

A = π'Gr 12 (S₊∙ 6)
E = suspMapπ'Hom {A = S₊∙ 6} 12
F = iterate 13 6 5

private
  module C = Chart 119 D₇ fourteen-seven
  module B = Chart 59 A thirteen-six

  abstract
    lift-class : T.∥ Σ[ v ∈ fst A ] fst E v ≡ ∣ a ∣₂ ∥₁
    lift-class = T.map (λ { (v , t) → v , t ∙ snd r }) (D.ToSeven.twice (fst r))
      where
      r : Σ[ z ∈ fst D₇ ] pos 2 ℤ[ D₇ ]· z ≡ ∣ a ∣₂
      r = C.divide 59 2 refl ∣ a ∣₂ (multiply D₇ ∣ a ∣₂ 30 2
        ∙ cong (pos 30 ℤ[ D₇ ]·_) twice ∙ rUnitℤ· D₇ _)

    last : (v : fst A) → fst E v ≡ ∣ a ∣₂ → isInKer (Right.by-η (S₊∙ 6) 10) v
    last v p = cong (fst h) (sym (snd r)) ∙ homPresℤ· h (fst r) (pos 2)
      ∙ Right.twice (S₊∙ 6) 10 (fst r)
      where
      h : GroupHom A (π'Gr 13 (S₊∙ 6))
      h = Right.by-η (S₊∙ 6) 10
      small : Period 2 A v
      small = Six.thirteen-mono _ (homPresℤ· E v (pos 2)
        ∙ cong (pos 2 ℤ[ D₇ ]·_) p ∙ twice)
      r : Σ[ z ∈ fst A ] pos 2 ℤ[ A ]· z ≡ v
      r = B.divide 29 2 refl v (multiply A v 15 2
        ∙ cong (pos 15 ℤ[ A ]·_) small ∙ rUnitℤ· A _)

    survives : ¬ isInKer (iterate 13 6 6) ∣ a ∣₂
    survives p = stable (sym (retEq e (fst (iterate 13 6 2) ∣ a ∣₂)) ∙ cong (invEq e)
      (p ∙ sym (pres1 (snd (Stem.stabilize 7 4)))) ∙ retEq e _)
      where
      e : fst (Stem.G 7 0) ≃ fst (Stem.G 7 4)
      e = fst (Stem.stabilize 7 4)

Input = Σ[ g ∈ (S₊∙ 13 →∙ S₊∙ 6) ]
  ((∣ suspMap 12 g ∣₂ ≡ ∣ a ∣₂) × (g ∘∙ η 10 ≡ const∙ _ _))

abstract
  inhabited : T.∥ Input ∥₁
  inhabited = T.rec T.squash₁ (λ { (v , p) → choose v p }) lift-class
    where
    choose : (v : fst A) → fst E v ≡ ∣ a ∣₂ → T.∥ Input ∥₁
    choose = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _)))
      λ g p → T.map (λ t → g , p , t) (Iso.fun ST.PathIdTrunc₀Iso (last ∣ g ∣₂ p))

  mark : fst F ∣ a ∣₂ ≡ ∣ N.right ∣₂
  mark = sym (retEq e (fst F ∣ a ∣₂)) ∙ cong (invEq e)
    (Sum.rec (λ p → Empty.rec (survives p))
      (λ p → p ∙ cong ∣_∣₂ (Pre.With.to-normal N.right))
      (MooreToda.Projection.either _ (send {n = 2} (iterate 13 6 6) ∣ a ∣₂ twice)))
    ∙ retEq e ∣ N.right ∣₂
    where
    e : fst (Stem.G 7 3) ≃ fst (Stem.G 7 4)
    e = fst (Stem.step 7 3)
