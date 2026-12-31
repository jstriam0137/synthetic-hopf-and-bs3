{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CofibrePowers where

-- A small calculus of homotopy exponents in the excision range.
-- The spaces on either side may be given up to unpointed equivalence.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (north; merid; Susp)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CellObstruction using (pointed)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
import FibreConeExcision
open IsGroupHom

Power : ℕ → ℕ → Type₀ → Type₀
Power n k X = (x : X) → Exponent k (π'Gr n (X , x))

abstract
  along : (n k : ℕ) {A B : Type₀} → A ≃ B → Power n k B → Power n k A
  along n k e = subst (Power n k) (sym (ua e))

  based : (n k : ℕ) {X : Pointed₀} → isConnected 2 (typ X) → Exponent k (π'Gr n X) → Power n k (typ X)
  based n k {X} c = move-exp n k (idEquiv _) c (pt X)

  transfer : {A B : Group₀} (h : GroupHom A B) (k l : ℕ) →
    ((x : fst A) → pos k ℤ[ B ]· fst h x ≡ GroupStr.1g (snd B)) →
    ((x : fst B) → isInIm h (pos l ℤ[ B ]· x)) → Exponent (k · l) B
  transfer {B = B} h k l e f x = multiply B x k l ∙ T.rec (GroupStr.is-set (snd B) _ _)
    (λ { (v , t) → cong (pos k ℤ[ B ]·_) (sym t) ∙ e v }) (f x)

  projects : {A B : Group₀} (h : GroupHom A B) (k : ℕ) → Exponent k A →
    (x : fst A) → pos k ℤ[ B ]· fst h x ≡ GroupStr.1g (snd B)
  projects h k e x = sym (homPresℤ· h x (pos k)) ∙ cong (fst h) (e x) ∙ pres1 (snd h)

  onto : {A B : Group₀} (h : GroupHom A B) (k : ℕ) → Exponent k A → isSurjective h → Exponent k B
  onto {B = B} h k e sur x = T.rec (GroupStr.is-set (snd B) _ _) (λ { (v , t) →
    cong (pos k ℤ[ B ]·_) (sym t) ∙ projects h k e v }) (sur x)

module Cut (n a b : ℕ) (range : a + b ≡ suc n + 1)
    {A B : Pointed₀} (f : A →∙ B) (ca : isConnected (suc a) (typ A))
    (cf : isConnectedFun (suc b) (fst f)) where
  module E = FibreConeExcision.Attachment n a b range ca f cf
  h = π'∘∙Hom n f
  j = π'∘∙Hom n E.j
  G = π'Gr n B
  abstract
    lift : (k : ℕ) → Power n k (typ E.Y) → (x : fst G) → isInIm h (pos k ℤ[ G ]· x)
    lift k e x = E.kernel _ (homPresℤ· j x (pos k) ∙ e (pt E.Y) _)

    power : (k l : ℕ) → Power n k (typ A) → Power n l (typ E.Y) → Exponent (k · l) G
    power k l e t = transfer h k l (projects h k (e (pt A))) (lift l t)

module Cone (n a b : ℕ) (range : a + b ≡ suc n + 1)
    {A B : Pointed₀} (f : A →∙ B) (ca : isConnected (suc b) (typ A))
    (cb : isConnected (suc a) (typ B)) (cc : isConnected 2 (P.cofib (fst f))) where
  module R = Rotation f
  module E = Cut n a b range R.C.quotient cb
    (inrConnected (suc b) (λ _ → tt) (fst f) (isConnected→isConnectedFun _ ca))

  private
    module Split (r : typ B → typ A) (p : (x : typ A) → r (fst f x) ≡ x) where
      zero : (x : P.cofib (fst f)) → R.to-suspension (P.inr x) ≡ north
      zero (P.inl _) = refl
      zero (P.inr y) = sym (merid (r y))
      zero (P.push x i) j = square x i j
        where
        square : (x : typ A) → PathP (λ i → merid x i ≡ north) refl (sym (merid (r (fst f x))))
        square x = subst (λ u → PathP (λ i → merid u i ≡ north) refl (sym (merid (r (fst f x)))))
          (p x) (λ i j → merid (r (fst f x)) (i ∧ ~ j))

      abstract
        sur : isSurjective E.h
        sur x = E.E.kernel x (ST.elim {B = λ v → isInKer E.j v} (λ _ → ST.isSetPathImplicit) (λ g →
          pointed (E.E.j ∘∙ g) T.∣ R.from-suspension north ,
            funExt (λ t → sym (R.from-to _) ∙ cong R.from-suspension (zero (fst g t))) ∣₁) x)

  abstract
    quotient : (k l : ℕ) → Power n k (typ B) → Power n l (Susp (typ A)) →
      Power n (k · l) (P.cofib (fst f))
    quotient k l e t = based n _ {X = R.C.Cofiber} cc
      (E.power k l e (along n l (fst R.rotation-equivalence) t))

    split-onto : (r : typ B → typ A) (p : (x : typ A) → r (fst f x) ≡ x) → isSurjective E.h
    split-onto = Split.sur

    split : (r : typ B → typ A) (p : (x : typ A) → r (fst f x) ≡ x) →
      (k : ℕ) → Power n k (typ B) → Power n k (P.cofib (fst f))
    split r p k e = based n k {X = R.C.Cofiber} cc (onto E.h k (e (pt B)) (Split.sur r p))
