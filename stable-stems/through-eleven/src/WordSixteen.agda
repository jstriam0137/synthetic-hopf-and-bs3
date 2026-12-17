{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordSixteen where

-- The fourth divided power of ΩS⁵ cannot detect an S¹⁶. First use
-- integral coefficients to cancel four, then change coefficients.
-- This order is essential when the target has torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; equiv-proof)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isPropΠ)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Nat using (snotz; predℕ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.GroupStructure using (0ₕ; coHomGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₕ-⌣)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.JamesPowers using (mul)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import EvenWordSquare using (module Four)
import FourthWordPower as W
open import FiveClasses using (encode)
open import JamesSixteenCoefficient using (fourth)
open import JamesSixteen using (module Classes16)

L = typ (Ω (S₊∙ 5))
K = coHomK-ptd 16

private
  S = S₊ 16
  d = fourth

  abstract
    linear-zero : (x : coHom 4 S) → x ≡ 0ₕ 4
    linear-zero x = isoFunInjective (fst (Hⁿ-Sᵐ≅0 3 15 (λ p → snotz (cong (λ n → predℕ (predℕ (predℕ n))) (sym p))))) x _ refl

    cancel : (x y : coHom 16 S) → mul 4 x ≡ mul 4 y → x ≡ y
    cancel x y p = isoFunInjective (fst (Hⁿ-Sⁿ≅ℤ 15)) x y
      (·lCancel (pos 4) (fst h x) (fst h y)
        (ℤ·≡· (pos 4) (fst h x) ∙ sym (homPresℤ· h x (pos 4))
          ∙ cong (fst h) p ∙ homPresℤ· h y (pos 4)
          ∙ sym (ℤ·≡· (pos 4) (fst h y))) (λ q → snotz (cong abs q)))
      where
      h : GroupHom (coHomGr 16 S) ℤGroup
      h = GroupIso→GroupHom (Hⁿ-Sⁿ≅ℤ 15)

abstract
  spherical-zero : (f : S → L) → ST.∣ d ∘ f ∣₂ ≡ 0ₕ 16
  spherical-zero f = cancel _ _ (sym (W.fourth w)
    ∙ cong (_⌣ ST.∣ W.cubic ∘ w ∣₂) (linear-zero ST.∣ Four.linear ∘ w ∣₂)
    ∙ 0ₕ-⌣ 4 12 ST.∣ W.cubic ∘ w ∣₂ ∙ sym (rUnitℤ· (coHomGr 16 S) (pos 4)))
    where
    w : S → Four.W
    w = fst encode ∘ f

-- A dimension bound gives both existence of the extension to the
-- quotient and uniqueness there of classes that agree on ΩS⁵.
private
  based : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
    (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
  based {X} {Y} (g , p) y h = J (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
    (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

  zero-post : {X Y Z : Pointed₀} (j : X →∙ Y) (q : Y →∙ Z)
    → ((f : S → typ X) → ST.∣ fst q ∘ fst j ∘ f ∣₂ ≡ ST.∣ (λ _ → pt Z) ∣₂)
    → (x : π' 16 X) → isInKer (π'∘∙Hom 15 q) (fst (π'∘∙Hom 15 j) x)
  zero-post {Z = Z} j q z = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ f → T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂
        (based (q ∘∙ (j ∘∙ f)) (pt Z) p))
      (Iso.fun ST.PathIdTrunc₀Iso (z (fst f)))

module Quotient {A : Type₀} (r : A → L) (c : isConnectedFun 16 r) (dim : Dim.Dimension ℓ-zero 12 A) where
  X = P.cofib∙ r
  private
    Y : Pointed₀
    Y = Tr.∥ typ X ∥ 18 , Tr.∣ pt X ∣ₕ
    truncate : X →∙ Y
    truncate = Tr.∣_∣ₕ , refl
    cy : isConnected 17 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 17 1))
      (isConnectedCofib 15 {f = r} c)

    abstract
      chart : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G 16 ≃∙ Y)
      chart = connected-truncated-model 14 Y cy (Tr.isOfHLevelTrunc 18)

      -- The universal integral fourth power also classifies degree
      -- sixteen cohomology with coefficients in π₁₆ of the quotient.
      factor : T.∥ Σ[ u ∈ (coHomK 16 → typ Y) ] ((z : L) → u (fourth z) ≡ fst truncate (P.inr z)) ∥₁
      factor = T.map (λ p → (fst e ∘ fst (fst coord)) , λ z →
        cong (fst e) (funExt⁻ p z) ∙ secEq e (fst truncate (P.inr z)))
        (Iso.fun ST.PathIdTrunc₀Iso (snd coord))
        where
        e : EM (fst chart) 16 ≃ typ Y
        e = fst (snd chart)
        s : L → EM (fst chart) 16
        s = invEq e ∘ fst truncate ∘ P.inr
        coord : Σ[ k ∈ (coHomK-ptd 16 →∙ EM∙ (fst chart) 16) ]
          ST.∣ fst k ∘ fourth ∣₂ ≡ ST.∣ s ∣₂
        coord = fst (equiv-proof (Classes16.lower (fst chart)) ST.∣ s ∣₂)

  Null = (a : A) → fourth (r a) ≡ pt K

  abstract
    exists : T.∥ Null ∥₁
    exists = dim (λ a → fourth (r a) ≡ pt K) (λ a → isConnectedSubtr 13 3
      (isConnectedPath 16 (isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 17 1))
        (sphereConnected 16)) _ _))

  module With (h : Null) where
    extend : typ X → coHomK 16
    extend (P.inl _) = pt K
    extend (P.inr z) = fourth z
    extend (P.push a i) = h a (~ i)

    q : X →∙ K
    q = extend , refl
    read = π'∘∙Hom 15 q

    private
      module LiftMap (u : coHomK 16 → typ Y)
        (e : (z : L) → u (fourth z) ≡ fst truncate (P.inr z)) where
        Face = u (pt K) ≡ pt Y

        match : A → (p : Face) → Type₀
        match a p = PathP (λ i → u (extend (P.push a i)) ≡ fst truncate (P.push a i)) p (e (r a))

        patch : (p : Face) → ((a : A) → match a p) →
          (x : typ X) → u (extend x) ≡ fst truncate x
        patch p l (P.inl _) = p
        patch p l (P.inr z) = e z
        patch p l (P.push a i) = l a i

        agrees : T.∥ ((x : typ X) → u (extend x) ≡ fst truncate x) ∥₁
        agrees = T.rec T.squash₁ (λ p → T.map (patch p)
          (dim (λ a → match a p) (λ a → isConnectedSubtr 13 2
            (isConnectedPathP 15 (isConnectedPath 16 cy _ _) _ _))))
          (Dim.inhabited (isConnectedSubtr 1 15 (isConnectedPath 16 cy _ _)))

    abstract
      detect : (x : π' 16 X) → isInKer read x → x ≡ 1π' 16
      detect = ST.elim (λ _ → isProp→isSet
        (isPropΠ λ _ → ST.squash₂ _ _))
        (λ f p → post-injective 15 truncate (truncation-unit-connected 18) ST.∣ f ∣₂
          (T.rec (ST.squash₂ _ _) (λ { (u , e) → T.rec2 (ST.squash₂ _ _)
            (λ t g → cong ST.∣_∣₂ (based (truncate ∘∙ f) (u (pt K))
              (funExt λ s → sym (t (fst f s)) ∙ cong u (cong (λ k → fst k s) g))))
            (LiftMap.agrees u e) (Iso.fun ST.PathIdTrunc₀Iso p) }) factor))

      bottom : (j : Ω (S₊∙ 5) →∙ X) → fst j ≡ P.inr →
        (x : π' 16 (Ω (S₊∙ 5))) → isInKer read (fst (π'∘∙Hom 15 j) x)
      bottom j e = zero-post j q (λ f →
        cong (λ z → ST.∣ extend ∘ z ∘ f ∣₂) e ∙ spherical-zero f)
