{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryBottomTest where

-- A map out of K(ℤ,8) with values in a 10-type is determined by
-- its bottom cell when all loops of the target have exponent three.
-- The extension obstruction is a function on the fibre. Its only
-- possible degree is nine, where the source has exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Path using (compPathl-isEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import PointwiseSpherePowers using (module Powers)
open import IntegralEightCell using (F; X; o; s; conn; Coordinate; module On)
open IsGroupHom using (pres1)

Cubic : Pointed₀ → Type₀
Cubic Y = (p : typ (Ω Y)) → p ∙ (p ∙ p) ≡ refl

module Mapping (A Y : Pointed₀) (h : isHomogeneous Y) (e : Cubic Y) where
  private M = A →∙ Y ∙

  abstract
    cubic : Cubic M
    cubic p = →∙Homogeneous≡Path {A∙ = A} {B∙ = Y} h _ _ λ i j a →
      (cong-∙ (λ m → fst m a) p (p ∙ p)
        ∙ cong (cong (λ m → fst m a) p ∙_) (cong-∙ (λ m → fst m a) p p)
        ∙ e (cong (λ m → fst m a) p)) i j

module Over (e : Coordinate) (Y : Pointed₀) (l : isOfHLevel 12 (typ Y)) (k : Cubic Y) where
  private
    G = π'Gr 8 (Ω Y)
    module V = GroupStr (snd G)
    right : {y : typ Y} (p : pt Y ≡ y) → p ∙ refl ≡ p
    right = J (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = pt Y})))

    loops : HSpace (Ω Y)
    HSpace.μ loops = _∙_
    HSpace.μₗ loops p = sym (lUnit p)
    HSpace.μᵣ loops = right
    HSpace.μₗᵣ loops = sym (JRefl (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = pt Y}))))

    left : LeftInvHSpace loops
    LeftInvHSpace.μ-equiv left p = compPathl-isEquiv p
    module P = Powers (Ω Y) 8 loops left
    module C = On e

    abstract
      sphere-test : (f : F →∙ Ω Y) (g : S₊∙ 9 →∙ F) → f ∘∙ g ≡ const∙ _ _
      sphere-test f g = cong (S.rec (isConnected→∙ {A = S₊∙ 9} {B = Ω Y} 10 1
        (sphereConnected 9) (isOfHLevelPath' 11 l _ _)) (λ x → x)) proof
        where
        u : S₊∙ 9 →∙ Ω Y
        u = f ∘∙ g
        two : pos 2 ℤ[ G ]· S.∣ u ∣₂ ≡ 1π' 9
        two = sym (homPresℤ· (π'∘∙Hom 8 f) S.∣ g ∣₂ (pos 2))
          ∙ cong (fst (π'∘∙Hom 8 f)) (C.order _) ∙ pres1 (snd (π'∘∙Hom 8 f))
        three : pos 3 ℤ[ G ]· S.∣ u ∣₂ ≡ 1π' 9
        three = sym (P.pointwisePower-class 3 u) ∙ cong S.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
            cong (fst u a ∙_) (cong (fst u a ∙_) (sym (rUnit _))) ∙ k (fst u a)))
        proof : S.∣ u ∣₂ ≡ 1π' 9
        proof = sym (V.·IdR _) ∙ cong (S.∣ u ∣₂ V.·_) (sym two) ∙ three

      null : (f : F →∙ Ω Y) → T.∥ ((z : typ F) → fst f z ≡ refl) ∥₁
      null f = T.map (λ { (g , c) → Iso.inv (elim.isIsoPrecompose (fst g) 10
        (λ z → (fst f z ≡ refl) , isOfHLevelPath' 10 (isOfHLevelPath' 11 l _ _) _ _) c)
        (funExt⁻ (cong fst (sphere-test f g))) }) C.cell

  module Given (f : X → typ Y) (p : (a : S₊ 8) → f (s a) ≡ pt Y) where
    private
      L : X → Type₀
      L x = f x ≡ pt Y
      τ : (x : X) → fiber s x → L x
      τ x (a , u) = sym (cong f u) ∙ p a
      Ext : X → Type₀
      Ext x = fiber (λ (r : Unit → L x) (_ : fiber s x) → r tt) (τ x)

      abstract
        prop : (x : X) → isProp (Ext x)
        prop x = isOfHLevelPrecomposeConnected 1 10
          (λ (_ : Unit) → L x , isOfHLevelPath' 11 l _ _)
          (λ _ → tt) (isConnected→isConnectedFun 10 (conn x)) (τ x)

        start : Ext o
        start = T.rec (prop o) (λ q → (λ _ → a) , funExt λ z → rUnit a
          ∙ cong (a ∙_) (sym (q z)) ∙ assoc _ _ _
          ∙ cong (_∙ τ o z) (rCancel a) ∙ sym (lUnit _))
          (null ((λ z → sym a ∙ τ o z) , lCancel a))
          where
          a : L o
          a = τ o (pt F)

        solve : (x : X) → Ext x
        solve = Tr.elim (λ x → isOfHLevelPlus 9 (prop x))
          λ a → Tr.rec (prop _) (λ u → subst Ext (cong s u) start)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8)) _ a))

    abstract
      trivial : (x : X) → f x ≡ pt Y
      trivial x = fst (solve x) tt
