{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernaryMixedReadout where

-- A cohomology operation in the stable range respects addition.
-- Thus its composite with a map determined up to an even summand
-- still determines the odd part of the composite.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; -ₖ_; rCancelₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import StemSeven.OddPlane using (trivial-at)

module Auto (B T : Pointed₀) (c : isConnected 27 (typ (Ω B)))
  (level : isOfHLevel 32 (typ (Ω T))) (f : Ω B →∙ Ω T) where
  K = Ω B
  X = typ K
  b = pt K
  L = typ (Ω T)
  u = fst f
  F G : X → X → L
  F x y = u (x ∙ y)
  G x y = u x ∙ u y
  right : (x : X) → F x b ≡ G x b
  right x = cong u (sym (rUnit x)) ∙ rUnit (u x) ∙ cong (u x ∙_) (sym (snd f))
  left : (y : X) → F b y ≡ G b y
  left y = cong u (sym (lUnit y)) ∙ lUnit (u y) ∙ cong (_∙ u y) (sym (snd f))
  U V : X → K →∙ Ω T
  U x = (λ y → F x y ∙ sym (G x b)) ,
    cong (_∙ sym (G x b)) (right x) ∙ rCancel _
  V x = (λ y → G x y ∙ sym (G x b)) , rCancel _
  small : isOfHLevel 6 (K →∙ Ω T)
  small = isConnected→∙ {A = K} {B = Ω T} 27 5 c level

  abstract
    additive : (x y : X) → u (x ∙ y) ≡ u x ∙ u y
    additive x y = sym (compPathr-cancel (G x b) (F x y)) ∙
      cong (λ h → fst h y ∙ G x b) (eq x) ∙ compPathr-cancel (G x b) (G x y)
      where
      eq : (t : X) → U t ≡ V t
      eq t = Tr.rec (isOfHLevelPath' 5 small _ _)
        (λ p → cong U p ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ z → cong (_∙ sym (G b b)) (left z))) ∙ sym (cong V p))
        (fst (isConnectedSubtr 5 21 (isConnectedPath 26 c t b)))

abstract
  invert : {A : Type₀} {a : A} (p q : a ≡ a) → p ∙ q ≡ refl → q ≡ sym p
  invert p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

module On (B T : Pointed₀) (c : isConnected 27 (typ (Ω B))) (l : isOfHLevel 32 (typ (Ω T)))
  (e : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl) (f : Ω B →∙ Ω T)
  (ρ : coHomK-ptd 26 →∙ Ω B)
  (a : (x y : coHomK 26) → fst ρ (x +ₖ y) ≡ fst ρ x ∙ fst ρ y) where
  open Auto B T c l f using (additive)
  op : coHomK 26 → typ (Ω T)
  op x = fst f (fst ρ x)
  private
    D : typ (Ω B) → coHomK 26 → typ (Ω B)
    D x y = x ∙ sym (fst ρ y)

    abstract
      read : (x : typ (Ω B)) (y : coHomK 26) →
        fst f (D x y) ≡ fst f x ∙ sym (op y)
      read x y = additive _ _ ∙ cong (fst f x ∙_)
        (invert (op y) _ (sym (additive _ _) ∙ cong (fst f) (rCancel _) ∙ snd f))

      cancel : (p q r : typ (Ω T)) → p ∙ q ≡ p ∙ r → q ≡ r
      cancel p q r t = sym (compPathl-cancel (sym p) q)
        ∙ cong (sym p ∙_) t ∙ compPathl-cancel (sym p) r

  abstract
    plus : (x y : coHomK 26) → op (x +ₖ y) ≡ op x ∙ op y
    plus x y = cong (fst f) (a x y) ∙ additive _ _

    zero : (x z : typ (Ω B)) (y : coHomK 26) →
      fst f x ≡ fst f z →
      D x y ∙ sym (D z (-ₖ y)) ≡ refl → op y ≡ refl
    zero x z y p t = trivial-at T e (op y) (cong sym
      (cancel (fst f x) (sym (op y)) (sym (op (-ₖ y)))
        (sym (read x y) ∙ cong (fst f) (cong sym (sym (invert (D x y) (sym (D z (-ₖ y))) t)))
          ∙ read z (-ₖ y) ∙ cong (_∙ sym (op (-ₖ y))) (sym p)))
      ∙ invert (op y) (op (-ₖ y))
        (sym (plus y (-ₖ y)) ∙ cong op (rCancelₖ 26 y) ∙ cong (fst f) (snd ρ) ∙ snd f))
