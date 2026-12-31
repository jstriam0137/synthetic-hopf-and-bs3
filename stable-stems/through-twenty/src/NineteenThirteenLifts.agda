{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenThirteenLifts where

-- The two stable binary directions already lift to S¹³. For both
-- Toda symbols the left nullity is reflected by the isomorphism
-- π₂₈(S¹³) → π₆₁(S⁴⁶). The right nullities are in stable range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (iterate)
open import HopfWitnesses using (η₆₀; ν₆₁)
import RhoNuBracket
open RhoNuBracket.Entry using (eight; β)
module Long = RhoNuBracket.Choice using (computes; member; ξ)
import BarSigmaChoice as Short
import BarSigmaAxis as ShortAxis
import FifteenThroughThirteen as Fifteen
import FourteenthLifts as Fourteen
import IndexedSuspensions as I
import TodaImageLift
import TodaIndeterminacy
open IsGroupHom

up = iterate 31 12 33

private
  module Along {A B D : Group₀} (p : GroupEquiv A B) (q : GroupEquiv A D) (f : GroupHom B D)
      (triangle : (x : fst A) → fst f (fst (fst p) x) ≡ fst (fst q) x) where
    abstract
      onto : isSurjective f
      onto x = T.∣ fst (fst p) (invEq (fst q) x) , triangle _ ∙ secEq (fst q) x ∣₁

      mono : isInjective f
      mono x t = sym (secEq (fst p) x) ∙ cong (fst (fst p)) (sym (retEq (fst q) (invEq (fst p) x))
        ∙ cong (invEq (fst q)) (sym (triangle (invEq (fst p) x)) ∙ cong (fst f) (secEq (fst p) x)
          ∙ t ∙ sym (pres1 (snd q))) ∙ retEq (fst q) _) ∙ pres1 (snd p)

  module M = Along idGroupEquiv (compGroupEquiv Fifteen.stable (Stem.stabilize 15 29)) (iterate 27 12 33)
    (λ x → sym (I.Classes.unpack 60 45 _ _ (I.through 15 0 29 (fst (fst Fifteen.stable) x))))
    using (mono; onto)
  module N = Along (Stem.stabilize 3 23) (Stem.stabilize 3 56) (iterate 30 27 33)
    (λ x → sym (I.Classes.unpack 63 60 _ _ (I.through 3 23 33 x))) using (mono; onto)
  module O = Along (Stem.stabilize 0 26) (Stem.stabilize 0 59) (iterate 27 27 33)
    (λ x → sym (I.Classes.unpack 60 60 _ _ (I.through 0 26 33 x))) using (onto)
  module P = Along (Stem.stabilize 1 24) (Stem.stabilize 1 57) (iterate 27 26 33)
    (λ x → sym (I.Classes.unpack 60 59 _ _ (I.through 1 24 33 x))) using (onto)

  abstract
    square : isSurjective (iterate 26 12 33)
    square x = T.map (λ { (v , t) → fst (iterate 25 11 1) v ,
      sym (I.Classes.unpack 59 45 _ _ (I.through 14 0 30 (fst (iterate 25 11 4) v)))
      ∙ cong (fst (fst e)) t ∙ secEq (fst e) x })
      (Fourteen.through (invEq (fst e) x))
      where
      e : GroupEquiv (Stem.G 14 0) (Stem.G 14 30)
      e = Stem.stabilize 14 30

    trivial : isInjective (iterate 30 26 33)
    trivial x _ = isContr→isProp (fourth-stem 21) x _

  module L = TodaImageLift.At 30 27 27 12 using (module By; odd)
  module S = TodaImageLift.At 30 27 26 12 using (module By; odd)
  module Left = L.By.Given 33 (L.odd 16) M.mono N.mono using (image)
  module Right = S.By.Given 33 (S.odd 16) M.mono trivial using (image)
  module B = TodaIndeterminacy.Spheres ShortAxis.sq η₆₀ ν₆₁ using (agree)

abstract
  long : isInIm up Long.ξ
  long = T.rec T.squash₁ (λ { (f , p , m) → Left.image f eight β
    (M.onto _) (O.onto _) (N.onto _) _ m (λ y t → sym (Long.computes f p y t)) }) Long.member

  short : isInIm up Short.σ̄
  short = Right.image ShortAxis.sq η₆₀ ν₆₁ (square _) (P.onto _) (N.onto _)
    _ (transport (B.agree _) Short.member) (λ y t → Short.unique y (transport (sym (B.agree y)) t))
