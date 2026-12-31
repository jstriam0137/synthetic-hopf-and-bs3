{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesJoinDetector where

-- The ordered-pair reader with values in the join. Reading a pair
-- after a suspended map detects the self-join of that map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path using (compPath→Square; compPathr-cancel)
open import Cubical.HITs.Susp using (toSusp; merid; Susp∙; suspFun)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.James.Base as W
import Cubical.HITs.Join as J
import Cubical.HITs.James.LoopSuspEquiv as Loop
import OrderedJamesPairs as Pairs

module For (X : Pointed₀) (c : isConnected 2 (typ X)) where
  private
    x₀ = pt X
    j = J.inl {B = typ X} x₀
    p : (x y : typ X) → J.inl x ≡ J.inr y
    p = J.push
    l : (x : typ X) → j ≡ J.inl x
    l x = p x₀ x₀ ∙ sym (p x x₀)
    r = p x₀

  Y : Pointed₀
  Y = J.join (typ X) (typ X) , j

  pair : typ X → typ X → typ (Ω Y)
  pair x y = (l x ∙ p x y) ∙ sym (r y)

  private
    right : (x : typ X) → pair x x₀ ≡ refl
    right x = cong (_∙ sym (r x₀)) (compPathr-cancel (p x x₀) (r x₀)) ∙ rCancel (r x₀)
    left : (y : typ X) → pair x₀ y ≡ refl
    left y = cong (_∙ sym (r y)) (cong (_∙ p x₀ y) (rCancel (r x₀)) ∙ sym (lUnit (r y))) ∙ rCancel (r y)

    module O = Pairs.Pairs X Y pair right left
    code = Loop.Code X c
    encode = Loop.ΩΣ≃J X c

    merid-code : (x : typ X) (w : W.James X) → subst code (merid x) w ≡ x W.∷ w
    merid-code x w = uaβ (_ , Loop.isEquiv∷ X c x) w

    prefix : (x : typ X) (w : W.James X) → subst code (toSusp X x) w ≡ x W.∷ w
    prefix x w = substComposite code (merid x) (sym (merid x₀)) w
      ∙ cong (subst code (sym (merid x₀)))
          (merid-code x w ∙ W.unit (x W.∷ w) ∙ sym (merid-code x₀ _))
      ∙ transport⁻Transport (cong code (merid x₀)) _

  read : Ω (Susp∙ (typ X)) →∙ Ω Y
  read = (λ u → O.all-pairs (fst encode u)) , refl

  abstract
    one : (x : typ X) → fst read (toSusp X x) ≡ refl
    one x = cong O.all-pairs (prefix x W.[]) ∙ O.one-law x

    two : (x y : typ X) → fst read (toSusp X x ∙ toSusp X y) ≡ pair y x
    two x y = cong O.all-pairs
      (substComposite code (toSusp X x) (toSusp X y) W.[]
        ∙ cong (subst code (toSusp X y)) (prefix x W.[]) ∙ prefix y (x W.∷ W.[]))
      ∙ O.two-law y x

  module Pull {A : Pointed₀} (f : A →∙ X) where
    test : typ (Ω (Susp∙ (typ A))) → typ (Ω Y)
    test t = fst read (cong (suspFun (fst f)) t)

    private
      letter : (u : typ A) → cong (suspFun (fst f)) (toSusp A u) ≡ toSusp X (fst f u)
      letter u = cong-∙ (suspFun (fst f)) (merid u) (sym (merid (pt A)))
        ∙ cong (λ z → merid (fst f u) ∙ sym (merid z)) (snd f)

    abstract
      single : (u : typ A) → test (toSusp A u) ≡ refl
      single u = cong (fst read) (letter u) ∙ one (fst f u)

      double : (u v : typ A) → test (toSusp A u ∙ toSusp A v) ≡ pair (fst f v) (fst f u)
      double u v = cong (fst read)
        (cong-∙ (suspFun (fst f)) (toSusp A u) (toSusp A v) ∙ cong₂ _∙_ (letter u) (letter v))
        ∙ two (fst f u) (fst f v)

    module Vanishes (zero : (u v : typ A) → test (toSusp A u ∙ toSusp A v) ≡ refl) where
      private
        square : (u v : typ A) → l (fst f u) ∙ p (fst f u) (fst f v) ≡ refl ∙ r (fst f v)
        square u v = sym (compPathr-cancel (r (fst f v)) (l (fst f u) ∙ p (fst f u) (fst f v)))
          ∙ cong (_∙ r (fst f v)) (sym (double v u) ∙ zero v u)

      null : (z : J.join (typ A) (typ A)) → j ≡ J.join→ (fst f) (fst f) z
      null (J.inl u) = l (fst f u)
      null (J.inr v) = r (fst f v)
      null (J.push u v i) k = compPath→Square (square u v) k i
