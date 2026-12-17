{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreObstruction where

-- Localize an obstruction over a highly connected base. The fibres
-- of k need only be truncated below the connectivity of the base.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import FibrewiseEmbedding using (sections; descend)
import SectionDescent as D

import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import TorsionSections using (Kills)
open import Cubical.Data.Unit using (Unit; tt)

private
  reflect : {A B C : Type₀} (f : A → B) (r : B → C) → isEmbedding (r ∘ f)
    → (a : A) (b : B) (p : f a ≡ b) (u v : b ≡ b) → cong r u ≡ cong r v
    → Path (fiber f b) (a , p ∙ u) (a , p ∙ v) → u ≡ v
  reflect {A} {B} {C} f r e a b p = J (λ z t → (u v : z ≡ z) → cong r u ≡ cong r v
    → Path (fiber f z) (a , t ∙ u) (a , t ∙ v) → u ≡ v) at-base p
    where
    close : (u v : f a ≡ f a) → cong r u ≡ cong r v
      → Path (fiber f (f a)) (a , u) (a , v) → u ≡ v
    close u v eq h = rUnit u ∙ sym w ∙ cong (_∙ v) (cong (cong f) zero) ∙ sym (lUnit v)
      where
      open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; assoc)
      k = cong fst h
      w : cong f k ∙ v ≡ u ∙ refl
      w = Square→compPath (λ i → snd (h i))
      s : cong (r ∘ f) k ∙ cong r v ≡ refl ∙ cong r v
      s = sym (cong-∙ r _ v) ∙ cong (cong r) (w ∙ sym (rUnit u)) ∙ eq ∙ lUnit _
      cancel : (x y z : r (f a) ≡ r (f a)) → x ∙ z ≡ y ∙ z → x ≡ y
      cancel x y z d = rUnit x ∙ cong (x ∙_) (sym (rCancel z)) ∙ assoc x z (sym z)
        ∙ cong (_∙ sym z) d ∙ sym (assoc y z (sym z)) ∙ cong (y ∙_) (rCancel z) ∙ sym (rUnit y)
      zero : k ≡ refl
      zero = isoFunInjective (equivToIso (cong (r ∘ f) , e a a)) _ _ (cancel _ _ _ s)

    at-base : (u v : f a ≡ f a) → cong r u ≡ cong r v
      → Path (fiber f (f a)) (a , refl ∙ u) (a , refl ∙ v) → u ≡ v
    at-base u v eq h = close u v eq (cong (a ,_) (lUnit u) ∙ h ∙ cong (a ,_) (sym (lUnit v)))

  -- A section of a map with k-truncated fibres has (k−1)-truncated fibres.
  split : (n : ℕ) {A B : Type₀} (f : A → B) (r : B → A) (s : (x : A) → r (f x) ≡ x)
    → ((x : A) → isOfHLevel (suc n) (fiber r x)) → (b : B) → isOfHLevel n (fiber f b)
  split n {A} {B} f r s h b = isOfHLevelRetract n into back (λ z → law (fst z) (snd z))
    (isOfHLevelPath' n (h (r b)) _ _)
    where
    L : B → Type₀
    L y = Path (fiber r (r y)) (f (r y) , s (r y)) (y , refl)
    base : (x : A) → L (f x)
    base x i = f (s x i) , λ j → hcomp (λ k → λ {
      (i = i0) → s (r (f x)) j
      ; (i = i1) → s x (j ∧ ~ k)
      ; (j = i0) → r (f (s x i))
      ; (j = i1) → s x (i ∧ ~ k) }) (s (s x i) j)
    into : fiber f b → L b
    into (x , q) = J (λ y _ → L y) (base x) q
    back : L b → fiber f b
    back p = r b , cong fst p
    law : (x : A) {y : B} (q : f x ≡ y) →
      Path (fiber f y) (r y , cong fst (J (λ y _ → L y) (base x) q)) (x , q)
    law x = J (λ y q → Path (fiber f y)
      (r y , cong fst (J (λ y _ → L y) (base x) q)) (x , q))
      (cong (λ p → r (f x) , cong fst p) (JRefl (λ y _ → L y) (base x))
        ∙ λ i → s x i , λ j → f (s x (i ∨ j)))

module Over (n : ℕ) {X A : Type₀} (B : X → Type₀) (c : isConnected (suc (suc n)) X)
  (f : (x : X) → A → B x) (d : A → A)
  (g : (x : X) → B x → B x) (nat : (x : X) (a : A) → f x (d a) ≡ g x (f x a))
  (ann : Kills (sections f) (d ∘_))
  (quiet : (x : X → A) (p q : sections f x ≡ sections f x) → T.∥ p ≡ q ∥₁)
  (o : X) (r : B o → A) (s : (x : A) → r (f o x) ≡ x)
  (h : (x : A) → isOfHLevel (suc n) (fiber r x)) (a : A) where
  private
    P : X → Type₀
    P x = fiber (f x) (f x a)

    small : (x : X) → isOfHLevel n (P x)
    small x = Tr.rec (isPropIsOfHLevel n) (λ p → subst (λ y → isOfHLevel n (P y)) p
       (split n (f o) r s h (f o a))) (fst (isConnectedPath 1
         (Cubical.Homotopy.Connected.isConnectedSubtr' n 2 c) o x))

    up : P o → (x : X) → P x
    up u x = Tr.rec {n = suc n} (isOfHLevelSuc n (small x)) (λ p → subst P p u)
      (fst (isConnectedPath (suc n) c o x))

    back : (u : P o) → up u o ≡ u
    back u = cong (Tr.rec {n = suc n} (isOfHLevelSuc n (small o)) (λ p → subst P p u))
      (snd (isConnectedPath (suc n) c o o) Tr.∣ refl ∣ₕ) ∙ transportRefl u

    act : (x : X) → P x → fiber (f x) (g x (f x a))
    act x (b , p) = d b , nat x b ∙ cong (g x) p

    equal : (u v : P o) → T.∥ act o u ≡ act o v ∥₁
    equal u v = T.map (λ q → sym (cong (act o) (back u)) ∙ cong (λ z → fst z o , funExt⁻ (snd z) o) q
      ∙ cong (act o) (back v)) (total (up u) (up v))
      where
      y : (x : X) → B x
      y x = g x (f x a)
      pair : ((x : X) → P x) → fiber (sections f) y
      pair w = (λ x → fst (act x (w x))) , funExt λ x → snd (act x (w x))
      agree : (i j : X → A) (t : i ≡ j) (p : sections f i ≡ y) (q : sections f j ≡ y) →
        T.∥ Path (fiber (sections f) y) (i , p) (j , q) ∥₁
      agree i j t = J (λ j _ → (p : sections f i ≡ y) (q : sections f j ≡ y) →
        T.∥ Path (fiber (sections f) y) (i , p) (j , q) ∥₁)
        (λ p q → T.map (cong (i ,_)) (J (λ z l → (u : sections f i ≡ z) → T.∥ l ≡ u ∥₁)
          (quiet i refl) p q)) t
      total : (w t : (x : X) → P x) → T.∥ pair w ≡ pair t ∥₁
      total w t = T.rec T.squash₁ (λ i → agree _ _ i (snd (pair w)) (snd (pair t)))
        (ann (λ x → fst (w x)) (λ x → fst (t x)) (funExt λ x → snd (w x) ∙ sym (snd (t x))))

  abstract
    reduce : (u v : f o a ≡ f o a) → cong (r ∘ g o) u ≡ cong (r ∘ g o) v
      → T.∥ cong (g o) u ≡ cong (g o) v ∥₁
    reduce u v eq = T.map (reflect (f o) r
      (isEquiv→isEmbedding (subst isEquiv (sym (funExt s)) (snd (idEquiv _))))
      (d a) _ (nat o a) _ _ eq) (equal (a , u) (a , v))
