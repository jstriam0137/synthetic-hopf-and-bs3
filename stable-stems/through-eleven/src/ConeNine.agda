{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeNine where

-- Excision for the cone on a map S¹⁰ → S⁹, through dimension 17.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StableStems.Vanishing using (fifth-stem)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

-- Blakers–Massey supplies free lifts over the base of a cofiber.
-- Connectedness of the attaching map allows us to retain the chosen
-- basepoints. Use this once for η and once for the inclusion into Cη.
private
  module Excision {A B : Pointed₀} (f : A →∙ B)
    (source : isConnected 10 (typ A)) (connected : isConnectedFun 10 (fst f)) where
    j = fst f
    module BM = BlakersMassey□ (λ (_ : typ A) → tt) j 9 9
      (isConnected→isConnectedFun _ source) connected

    module Range (n : ℕ) (r : suc (suc n) ≤ 18) where
      Image : π' (suc n) B → Type₀
      Image x = PT.∥ Σ[ z ∈ π' (suc n) A ] (fst (π'∘∙Hom n f) z ≡ x) ∥₁

      abstract
        -- A free lift gives a pointed factorization with a moving
        -- basepoint. Move the entire pair (point, path) in the fiber of j.
        via : (u : S₊∙ (suc n) →∙ B) (z : S₊ (suc n) → typ A) →
          ((x : S₊ (suc n)) → j (z x) ≡ fst u x) → Image ST.∣ u ∣₂
        via u z h = Tr.rec PT.squash₁ (λ p → PT.∣ subst Factor p start ∣₁)
          (fst (isConnectedPath 1 (isConnectedSubtr' 8 2 (connected (pt B)))
            (b , v ∙ snd u) (pt A , snd f)))
          where
          b : typ A
          b = z (ptSn (suc n))
          v : j b ≡ fst u (ptSn (suc n))
          v = h (ptSn (suc n))
          g : (typ A , b) →∙ B
          g = j , v ∙ snd u
          Factor : fiber j (pt B) → Type₀
          Factor (a , p) = Σ[ y ∈ π' (suc n) (typ A , a) ]
            (fst (π'∘∙Hom {A = typ A , a} {B = B} n (j , p)) y ≡ ST.∣ u ∣₂)
          z∙ : S₊∙ (suc n) →∙ (typ A , b)
          z∙ = z , refl
          match : g ∘∙ z∙ ≡ u
          match = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ t → compPath-filler' v (snd u) (~ t)))
          start : Factor (b , v ∙ snd u)
          start = ST.∣ z∙ ∣₂ , cong ST.∣_∣₂ match

        factor : (u : S₊∙ (suc n) →∙ B) →
          ((x : S₊ (suc n)) → Path (P.cofib j) (P.inl tt) (P.inr (fst u x))) →
          Image ST.∣ u ∣₂
        factor u p = PT.rec PT.squash₁
          (λ h → via u (λ x → fst (h x)) (λ x → cong (snd ∘ fst) (snd (h x))))
          (Dim.sphere (suc n) (λ x → fiber BM.toPullback ((tt , fst u x) , p x))
            (λ x → isConnectedFun≤ _ _ _ r BM.isConnected-toPullback ((tt , fst u x) , p x)))

        exact : (x : π' (suc n) B) →
          fst (π'∘∙Hom n (PointedArrow.quotient f)) x ≡ 1π' (suc n) → Image x
        exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ u p →
          PT.rec PT.squash₁ (λ null → factor u (λ x → sym (cong (λ t → fst t x) null)))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = PointedArrow.quotient f ∘∙ u} {b = const∙ _ _}) p)

module On (η : S₊∙ 10 →∙ S₊∙ 9) where
  private
    C = P.cofib∙ (fst η)
    i = PointedArrow.quotient η

  q : C →∙ S₊∙ 11
  q = connecting∙ (fst η)

  private
    j = inc (fst η)
    connected : isConnectedFun 11 j
    connected = inrConnected _ (λ _ → tt) (fst η)
      (isConnected→isConnectedFun _ (sphereConnected 10))

    module Upper = Excision i (sphereConnected 9) (isConnectedFunSubtr 10 1 j connected)

    e = Under.sphere (fst η)

    agrees : (x : typ C) → fst q x ≡ collapse x
    agrees (P.inl tt) = refl
    agrees (P.inr _) = refl
    agrees (P.push _ t) = refl

    abstract
      raise : (x : typ C) → fst e (P.inl tt) ≡ fst q x →
        Path (P.cofib j) (P.inl tt) (P.inr x)
      raise x p = sym (retEq e _) ∙ cong (invEq e)
        (p ∙ agrees x ∙ sym (Under.law (fst η) x)) ∙ retEq e _

    module Range (n : ℕ) (r : suc (suc n) ≤ 18) where
      open Upper.Range n r using (Image; factor)
      abstract
        lift : (u : S₊∙ (suc n) →∙ C) →
          q ∘∙ u ≡ const∙ _ _ → Image ST.∣ u ∣₂
        lift u null = Tr.rec PT.squash₁
          (λ p → factor u (λ x → raise (fst u x) (p ∙ sym (cong (λ f → fst f x) null))))
          (fst (isConnectedPath 1 (isConnectedSubtr' 10 2 (sphereConnected 11))
            (fst e (P.inl tt)) north))

        exact : (x : π' (suc n) C) → fst (π'∘∙Hom n q) x ≡ 1π' (suc n) → Image x
        exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ u p →
          PT.rec PT.squash₁ (lift u)
            (Iso.fun (ST.PathIdTrunc₀Iso {a = q ∘∙ u} {b = const∙ _ _}) p)

  abstract
    injective : isInjective (π'∘∙Hom 13 q)
    injective x p = PT.rec (ST.squash₂ _ _)
      (λ { (z , eq) → sym eq ∙ cong (fst (π'∘∙Hom 13 i))
        (isContr→isProp (fifth-stem 2) z (1π' 14)) ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 13 i)) })
      (Range.exact 13 (3 , refl) x p)

    mono : isMono (π'∘∙Hom 13 q)
    mono = isInjective→isMono (π'∘∙Hom 13 q) injective

    image : (n : ℕ) → suc (suc n) ≤ 18 → (x : π' (suc n) C) →
      fst (π'∘∙Hom n q) x ≡ 1π' (suc n) →
      PT.∥ Σ[ z ∈ π' (suc n) (S₊∙ 9) ] (fst (π'∘∙Hom n i) z ≡ x) ∥₁
    image n r = Range.exact n r
