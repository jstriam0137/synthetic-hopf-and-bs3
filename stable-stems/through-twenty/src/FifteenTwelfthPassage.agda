{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenTwelfthPassage where

-- E₁₁ is an isomorphism, E₁₂ a monomorphism of index two.
-- The unique nonzero Hopf value is 12ν₂₃. All stable products
-- ηx with x in stem fourteen already lift on S¹².
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import SuspensionComposition using (iterate; module Post)
open import LowProducts using (η)
open import ThreeByThree using (Period)
open import FifteenUpperKernel using (B₁₃)
open import FourteenTwelfthColumn using (Null; d; mark; two; module U)
import FourteenthCorrection as Old
import FourteenthLifts
import JamesInvariant
import JamesSuspension
import FifteenEta as Eta
import FourteenBinary as Mark
open IsGroupHom

B₁₁ = π'Gr 25 (S₊∙ 11)
B₁₂ = π'Gr 26 (S₊∙ 12)
module Eleven = JamesSuspension.Next 9 23 using (module Current; module InRange; E)
module Twelve = JamesSuspension.Next 10 24
module J = JamesInvariant.James 10 24 (7 , refl) (6 , refl)
E₁₁ = Eleven.E
E₁₂ = Twelve.E
H = J.H
up = iterate 27 12 4

private
  abstract
    onto : isSurjective E₁₁
    onto = Eleven.InRange.onto (6 , refl) (5 , refl)
      λ x _ → isContr→isProp (fourth-stem 15) x _

    mono : isInjective E₁₁
    mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst Eleven.Current.attaching) (isContr→isProp (fifth-stem 14) v _)
      ∙ pres1 (snd Eleven.Current.attaching) })
      (Eleven.Current.preimage (5 , refl) (4 , refl) x p)

step : GroupEquiv B₁₁ B₁₂
step = BijectionIsoToGroupEquiv (bijIso E₁₁ mono onto)

abstract
  injective : isInjective E₁₂
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst Twelve.Current.attaching) (isContr→isProp (fourth-stem 17) v _)
    ∙ pres1 (snd Twelve.Current.attaching) })
    (Twelve.Current.preimage (7 , refl) (6 , refl) x p)

  period : (x : fst B₁₃) → Period 2 J.Z (fst H x)
  period x = two (fst H x) (J.killed x)

  hit : Null → isInIm H (pos 12 ℤ[ J.Z ]· U.generator)
  hit p = J.exact-P _ (homPresℤ· d U.generator (pos 12)
    ∙ cong (pos 12 ℤ[ Old.A₁₂ ]·_) mark ∙ p)

  nonzero : Null → ¬ ((x : fst B₁₃) → isInKer H x)
  nonzero p h = T.rec Empty.isProp⊥ (λ { (x , q) → snotz (U.detect 12 (sym q ∙ h x)) }) (hit p)

  lift : (x : fst (Stem.G 14 0)) → isInIm (iterate 26 11 5) (fst Eta.product x)
  lift x = T.map (λ { (u , t) → fst (π'∘∙Hom 26 (η 9)) (fst (iterate 25 11 1) u) ,
    Post.natural 26 12 11 (η 9) 5 (fst (iterate 25 11 1) u) ∙ cong (fst Eta.product) t })
    (FourteenthLifts.through x)

  short : isInIm (iterate 26 11 5) Eta.ηκ
  short = subst (isInIm (iterate 26 11 5)) Mark.eta (lift Mark.κ)
