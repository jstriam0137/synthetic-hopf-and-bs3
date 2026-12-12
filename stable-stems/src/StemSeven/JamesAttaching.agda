{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesAttaching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; -_)
open import Cubical.Data.Sigma using (Σ≡Prop; ΣPathP)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
import StemSeven.JamesReading as J
import StemSeven.JamesTop as T
import StemSeven.JamesBoundary as B
import StemSeven.JamesLiftable as L
open import StemSeven.JamesInteger
open import StemSeven.JamesThirdCell using (DegreeThree; Nonzero; upper-from-cells)
open import StemSeven.JamesFibre using (Map; Chart)
import StemSeven.JamesThirdStem as Three
open Three using (Third; AtOne; EtaOnto)
import StemSeven.JamesDescent as Descent

open import StemSeven.JamesKernel public using (Lifts; killed; attaching; forget)
open import StemSeven.JamesKernel using (inject; higher)

private
  open IsGroupHom
  module U = GroupStr (snd G)
  module V = GroupStr (snd (π'Gr 11 (S₊∙ 5)))

abstract
  unique : isContr (π' 11 (S₊∙ 7)) → isContr Lifts
  unique c = PT.rec isPropIsContr (λ p → p , prop p) L.third-lift
    where
    prop : isProp Lifts
    prop x y = Σ≡Prop (λ _ → ST.squash₂ _ _)
      (isInjective→isMono forget (inject (higher c)) {x = fst x} {y = fst y} (snd x ∙ sym (snd y)))

  normalize : (x : Lifts) → abs (fst number (fst x)) ≡ 3 → DegreeThree
  normalize x p = polar (abs→⊎ (fst number (fst x)) 3 p)
    where
    polar : (fst number (fst x) ≡ pos 3) ⊎ (fst number (fst x) ≡ - pos 3) → DegreeThree
    polar (inl r) = PT.∣ fst x , r , killed x ∣₁
    polar (inr r) = PT.∣ U.inv (fst x) ,
       (presinv (snd number) (fst x) ∙ cong -_ r) ,
       (presinv (snd word) (fst x) ∙ cong V.inv (killed x)
       ∙ GroupTheory.inv1g (π'Gr 11 (S₊∙ 5))) ∣₁

module On (q : Map) (s : Chart q) (e : Third) (one : AtOne q e) (onto : EtaOnto) where
  point : Lifts
  point = fst (unique (Three.On.fourth-stem q s e one onto))
  coefficient : ℤ
  coefficient = fst number (fst point)

  upper : Nonzero → abs coefficient ≡ 3 → Bound 15 (π' 10 (S₊∙ 3))
    → ImageBound 30 (fst Descent.double)
  upper nz eval lower = upper-from-cells q s e one nz (normalize point eval) lower onto
