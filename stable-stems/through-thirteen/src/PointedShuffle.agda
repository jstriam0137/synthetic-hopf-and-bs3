{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointedShuffle where

-- Retain the pointed homotopy from the shuffle square, including
-- its point path. The earlier square was private to TodaShuffle.
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡; invSphere'; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Group.Base using (∙Π; -Π)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import SuspendedClasses using (pointed)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using
  (Susp; Susp∙; north; south; merid; suspFun; suspFun∙; invSusp)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.Toda as Toda

private
  -- The path algebra in a shuffle square.  Path induction leaves only
  -- the arbitrary loop u, so this does not assert commutativity of paths.
  module Word {X : Type₀} {x : X} where
    Law : {y z w : X} → (v : x ≡ y) → (s : y ≡ z) →
      (t : z ≡ w) → (u : x ≡ z) → Type₀
    Law v s t u = Square (sym (v ∙ s ∙ t) ∙ u ∙ t)
      (sym (sym u ∙ v ∙ s)) (sym t) (sym t)

    zero : (u : x ≡ x) → Law refl refl refl u
    zero u = left ∙ sym right
      where
      units : refl {x = x} ∙ refl ∙ refl ≡ refl
      units = cong (refl ∙_) (sym (rUnit refl)) ∙ sym (rUnit refl)

      left : sym (refl ∙ refl ∙ refl) ∙ u ∙ refl ≡ u
      left = cong (λ p → sym p ∙ u ∙ refl) units
        ∙ cong (refl ∙_) (sym (rUnit u)) ∙ sym (lUnit u)

      right : sym (sym u ∙ refl ∙ refl) ≡ u
      right = cong sym
        (cong (sym u ∙_) (sym (rUnit refl)) ∙ sym (rUnit (sym u)))

    one : {w : X} → (t : x ≡ w) → (u : x ≡ x) → Law refl refl t u
    one = J (λ w t → (u : x ≡ x) → Law refl refl t u) zero

    two : {z : X} → (s : x ≡ z) →
      {w : X} → (t : z ≡ w) → (u : x ≡ z) → Law refl s t u
    two = J (λ z s → {w : X} → (t : z ≡ w) →
      (u : x ≡ z) → Law refl s t u) one

    square : {y : X} → (v : x ≡ y) → {z w : X} →
      (s : y ≡ z) → (t : z ≡ w) → (u : x ≡ z) → Law v s t u
    square = J (λ y v → {z w : X} → (s : y ≡ z) →
      (t : z ≡ w) → (u : x ≡ z) → Law v s t u)
      (λ {z} {w} s t u → two {z} s {w} t u)

module For {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where

  module Outer = Toda.Bracket f g h
  module Inner = Toda.Bracket g h k

  module With (p : Outer.LeftNull) (q : Outer.RightNull)
    (r : Inner.RightNull) where

    P : (b : typ B) → f .fst (g .fst b) ≡ pt D
    P b i = p i .fst b

    Q : (w : typ W) → g .fst (h .fst (k .fst w)) ≡ pt C
    Q w i = q i .fst (k .fst w)

    R : (w : typ W) → h .fst (k .fst w) ≡ pt B
    R w i = r i .fst w

    U : (w : typ W) → f .fst (g .fst (h .fst (k .fst w))) ≡ f .fst (pt C)
    U w = cong (f .fst) (Q w)

    V : (w : typ W) → f .fst (g .fst (h .fst (k .fst w))) ≡ f .fst (g .fst (pt B))
    V w = cong (λ b → f .fst (g .fst b)) (R w)

    S : f .fst (g .fst (pt B)) ≡ f .fst (pt C)
    S = cong (f .fst) (g .snd)

    -- The pointed equality p includes precisely the coherence needed
    -- at the endpoint of r.  A free nullhomotopy of f g would not suffice.
    at-base : P (pt B) ≡ S ∙ f .snd
    at-base = rUnit (P (pt B))
      ∙ Square→compPath (λ i j → p i .snd j)
      ∙ sym (rUnit (S ∙ f .snd))

    along : (w : typ W) → P (h .fst (k .fst w)) ≡ V w ∙ S ∙ f .snd
    along w = rUnit (P (h .fst (k .fst w)))
      ∙ sym (Square→compPath (λ i j → p j .fst (R w i)))
      ∙ cong (V w ∙_) at-base

    upper : (w : typ W) → Outer.loop p q (k .fst w)
      ≡ sym (V w ∙ S ∙ f .snd) ∙ U w ∙ f .snd
    upper w = cong (λ a → sym a ∙ U w ∙ f .snd) (along w)

    inner-word : (w : typ W) → cong (f .fst) (sym (Inner.loop q r w))
      ≡ sym (sym (U w) ∙ V w ∙ S)
    inner-word w = cong sym
      (cong-∙ (f .fst) (sym (Q w)) (cong (g .fst) (R w) ∙ g .snd)
        ∙ cong (sym (U w) ∙_)
          (cong-∙ (f .fst) (cong (g .fst) (R w)) (g .snd)))

    square : (w : typ W) → Square (Outer.loop p q (k .fst w))
      (cong (f .fst) (sym (Inner.loop q r w))) (sym (f .snd)) (sym (f .snd))
    square w = subst (λ u → Square u
        (cong (f .fst) (sym (Inner.loop q r w))) (sym (f .snd)) (sym (f .snd)))
      (sym (upper w))
      (subst (λ v → Square
          (sym (V w ∙ S ∙ f .snd) ∙ U w ∙ f .snd) v
          (sym (f .snd)) (sym (f .snd)))
        (sym (inner-word w)) (Word.square (V w) S (f .snd) (U w)))

    -- The two free maps are homotopic, with the point path of f at both
    -- poles and inverse meridians on the inner Toda representative.
    comparison : (x : Susp (typ W)) →
      Outer.representative p q .fst (suspFun (k .fst) x)
        ≡ f .fst (Inner.representative q r .fst (invSusp x))
    comparison north = sym (f .snd)
    comparison south = sym (f .snd)
    comparison (merid w i) j = square w j i

    reverse : Susp∙ (typ W) →∙ C
    reverse = (λ x → fst (Inner.representative q r) (invSusp x)) , refl

    abstract
      shuffle : ((λ x → fst (Outer.representative p q) (suspFun (fst k) x)) , refl)
        ≡ (f ∘∙ reverse)
      shuffle = ΣPathP (funExt comparison , λ i j → snd f (~ i ∨ j))
        ∙ ΣPathP (refl , lUnit (snd f))

module Pull {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) (A : Pointed₀) where
  pre : (S₊∙ (suc (suc n)) →∙ A) → S₊∙ (suc (suc m)) →∙ A
  pre f = (λ x → fst f (suspFun (fst β) x)) , snd f
  loop-naturality : (x : S₊ (suc m)) →
    cong (suspFun (fst β)) (toSusp (S₊∙ (suc m)) x) ≡ toSusp (S₊∙ (suc n)) (fst β x)
  loop-naturality x = cong-∙ (suspFun (fst β)) (merid x) (sym (merid (pt (S₊∙ (suc m)))))
    ∙ cong (λ z → merid (fst β x) ∙ sym (merid z)) (snd β)

  loop-part : (f : S₊∙ (suc (suc n)) →∙ A) (x : S₊ (suc m)) →
    (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ (suc n)) (fst β x)) ∙∙ snd f)
    ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ (suc m)) x) ∙∙ snd f)
  loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (loop-naturality x))

  pre-product : (f g : S₊∙ (suc (suc n)) →∙ A) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
  pre-product f g k .fst north = pt A
  pre-product f g k .fst south = pt A
  pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
  pre-product f g k .snd = refl
