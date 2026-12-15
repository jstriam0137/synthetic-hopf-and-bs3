{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeClass where

module Order where
  -- Doubling S¹⁰ extends to a map D : Cη → S¹⁰. Every composite Vh
  -- through S¹⁵ dies under D by the vanishing fifth stem. Thus a lift of
  -- 2Vh to S¹⁰ is killed by 2, regardless of the choice of lift.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isSetΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; ∙Π)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import StableStems.Vanishing using (fifth-stem)
  open import LowProducts using (module StableRight; unit-left)

  private
    S = S₊∙ 10
    G = π'Gr 17 S
    d : S →∙ S
    d = ∙Π (idfun∙ S) (idfun∙ S)

    double : ∣ d ∣₂ ≡ pos 2 ℤ[ π'Gr 9 S ]· ∣ idfun∙ S ∣₂
    double = sym (cong (M._·_ ∣ idfun∙ S ∣₂) (M.·IdR ∣ idfun∙ S ∣₂))
      where module M = GroupStr (snd (π'Gr 9 S))

    -- In this stable range precomposition is additive.
    action : (x : π' 18 S) → fst (π'∘∙Hom 17 d) x ≡ pos 2 ℤ[ G ]· x
    action = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst (StableRight.precompose 8 0 u S)) double
      ∙ homPresℤ· (StableRight.precompose 8 0 u S) ∣ idfun∙ S ∣₂ (pos 2)
      ∙ cong (pos 2 ℤ[ G ]·_) (unit-left u)

  module On (η : S₊∙ 11 →∙ S) (two : pos 2 ℤ[ π'Gr 10 S ]· ∣ η ∣₂ ≡ 1π' 11) where
    private
      module A = PointedArrow η using (Cofiber; quotient; specified-extension; specified-extension-codomain)
      C = A.Cofiber
      i = A.quotient

      null : PT.∥ (d ∘∙ η) ≡ const∙ _ _ ∥₁
      null = Iso.fun ST.PathIdTrunc₀Iso
        (cong (fst pre) double ∙ homPresℤ· pre ∣ idfun∙ S ∣₂ (pos 2)
         ∙ cong (pos 2 ℤ[ π'Gr 10 S ]·_) (unit-left η) ∙ two)
        where pre = StableRight.precompose 1 7 η S

      module Extension (p : d ∘∙ η ≡ const∙ _ _) where
        D = A.specified-extension d p
        post = π'∘∙Hom 17 D

        abstract
          restrict : (t : π' 18 S) → fst post (fst (π'∘∙Hom 17 i) t) ≡ pos 2 ℤ[ G ]· t
          restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (sym (∘∙-assoc D i u) ∙ cong (_∘∙ u) (A.specified-extension-codomain d p))
            ∙ action ∣ u ∣₂

          kills : (V : π' 15 C) (h : S₊∙ 18 →∙ S₊∙ 15) →
            fst post (ST.map (_∘∙ h) V) ≡ 1π' 18
          kills = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ v h →
            cong ∣_∣₂ (sym (∘∙-assoc D v h))
            ∙ cong (fst (StableRight.precompose 3 10 h S))
              (isContr→isProp (fifth-stem 3) ∣ D ∘∙ v ∣₂ (1π' 15))
            ∙ IsGroupHom.pres1 (snd (StableRight.precompose 3 10 h S))

    abstract
      twice : (V : π' 15 C) (h : S₊∙ 18 →∙ S₊∙ 15) (t : π' 18 S) →
        fst (π'∘∙Hom 17 i) t ≡ pos 2 ℤ[ π'Gr 17 C ]· ST.map (_∘∙ h) V →
        pos 2 ℤ[ G ]· t ≡ 1π' 18
      twice V h t eq = PT.rec (ST.squash₂ _ _) (λ p →
        sym (Extension.restrict p t) ∙ cong (fst (Extension.post p)) eq
        ∙ homPresℤ· (Extension.post p) (ST.map (_∘∙ h) V) (pos 2)
        ∙ cong (pos 2 ℤ[ G ]·_) (Extension.kills p V h)
        ∙ rUnitℤ· G (pos 2)) null

-- The coextension is unique as a homotopy class. Its composite with
-- ν₁₅ maps to ν² but is not annihilated by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.SixthRange using (module At)
import ConeMarked as M
import ConeDouble

module WithLift {B : Pointed₀} (q : B →∙ S₊∙ 12) (f : S₊∙ 15 →∙ S₊∙ 12)
  (h : S₊∙ 18 →∙ S₊∙ 15)
  (mono : isMono (π'∘∙Hom 14 q))
  (exists : PT.∥ Σ[ v ∈ (S₊∙ 15 →∙ B) ] q ∘∙ v ≡ f ∥₁)
  (detect : (v : S₊∙ 15 →∙ B) → q ∘∙ v ≡ f →
    ¬ (pos 2 ℤ[ π'Gr 17 B ]· ∣ v ∘∙ h ∣₂ ≡ 1π' 18)) where

  private
    Choices = Σ[ v ∈ (S₊∙ 15 →∙ B) ] q ∘∙ v ≡ f
    read : PT.∥ Choices ∥₁ → π' 15 B
    read = PT.rec→Set ST.squash₂ (λ c → ∣ fst c ∣₂)
      (λ c d → mono {∣ fst c ∣₂} {∣ fst d ∣₂} (cong ∣_∣₂ (snd c ∙ sym (snd d))))

  V : π' 15 B
  V = read exists

  Vν : π' 18 B
  Vν = ST.map (_∘∙ h) V

  double : π' 18 B
  double = pos 2 ℤ[ π'Gr 17 B ]· Vν

  abstract
    computes : (v : S₊∙ 15 →∙ B) → q ∘∙ v ≡ f → V ≡ ∣ v ∣₂
    computes v p = cong read (PT.squash₁ exists PT.∣ v , p ∣₁)

    projection : fst (π'∘∙Hom 17 q) Vν ≡ ∣ f ∘∙ h ∣₂
    projection = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (fst (π'∘∙Hom 17 q)) (cong (ST.map (_∘∙ h)) (computes v p))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc q v h) ∙ cong (_∘∙ h) p) }) exists

    double-nonzero : ¬ (double ≡ 1π' 18)
    double-nonzero z = PT.rec isProp⊥ (λ { (v , p) → detect v p
      (cong (pos 2 ℤ[ π'Gr 17 B ]·_) (cong (ST.map (_∘∙ h)) (sym (computes v p))) ∙ z) }) exists

    kernel : fst (π'∘∙Hom 17 q) double ≡ 1π' 18
    kernel = homPresℤ· (π'∘∙Hom 17 q) Vν (pos 2) ∙ At.exponent-two 4 _

module Marked (mono : isMono (π'∘∙Hom 14 M.q)) where
  private
    module Proof (v : S₊∙ 15 →∙ M.Cη₁₀) (p : M.q ∘∙ v ≡ M.ν₁₂) =
      ConeDouble.Test M.η₁₀ v M.ν₁₅ M.first (M.over v p) M.third
  open WithLift M.q M.ν₁₂ M.ν₁₅ mono M.lifts Proof.double-nonzero public
