{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SelectedJamesPairs where

-- The dimension estimate for the cup lift has one degree to spare.
-- Thus the space of choices of lift and axis contractions is connected.
-- Any set-valued construction on the associated James maps descends.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (_≃_; fiber; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_; ≡-×; ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp; toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.James.Base as J
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; sphere)
open import SyntheticGeometry.Cellular.DimensionFibrations using (sigma-dimension)
import OrderedJamesPairs as Pairs
import JamesCupLift

Connected : Type₀ → Type₀
Connected A = T.∥ A ∥₁ × ((x y : A) → T.∥ x ≡ y ∥₁)

abstract
  sections : {X : Type₀} {m : ℕ} (dim : Dimension ℓ-zero m X)
    (P : X → Type₀) → ((x : X) → isConnected (2 + m) (P x)) →
    Connected ((x : X) → P x)
  sections {m = m} dim P high = dim P (λ x → isConnectedSubtr (suc m) 1 (high x)) ,
    λ f g → T.map funExt (dim (λ x → f x ≡ g x) (λ x → isConnectedPath (suc m) (high x) _ _))

  both : {A B : Type₀} → Connected A → Connected B → Connected (A × B)
  both a b = T.map2 _,_ (fst a) (fst b) ,
    λ u v → T.map2 ≡-× (snd a (fst u) (fst v)) (snd b (snd u) (snd v))

  total : {A : Type₀} (B : A → Type₀) → Connected A → ((x : A) → Connected (B x)) →
    Connected (Σ A B)
  total {A} B a b = T.rec T.squash₁ (λ x → T.map (x ,_) (fst (b x))) (fst a) ,
    λ u v → T.rec T.squash₁ (λ e → T.map (λ p → ΣPathP (e , toPathP p))
      (snd (b (fst v)) (subst B e (snd u)) (snd v))) (snd a (fst u) (fst v))

module At (d : ℕ) where
  module Cup = JamesCupLift.At d
  private
    n = 2 + d
    m = 2 + (suc d + suc d)
    S = S₊ n
    X = S₊∙ n
    Y = S₊∙ (suc m)
    V = typ (Ω Y)
    σ = toSuspPointed X

    product : S → S → coHomK m
    product x y = _⌣ₖ_ {n = n} {m = n} Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ

    Fibre : S × S → Type₀
    Fibre (x , y) = fiber (Tr.∣_∣ₕ {A = S₊ m} {n = 2 + m}) (product x y)

    Representative = (p : S × S) → Fibre p
    pair : Representative → S → S → V
    pair f x y = toSusp (S₊∙ m) (fst (f (x , y)))

    Axis : (S → V) → Type₀
    Axis f = (x : S) → f x ≡ refl
    Axes : Representative → Type₀
    Axes f = Axis (λ x → pair f x (pt X)) × Axis (pair f (pt X))

  Choice = Σ Representative Axes

  private
    abstract
      lifts : Connected Representative
      lifts = sections dim Fibre (λ p → truncation-unit-connected (2 + m) (product (fst p) (snd p)))
        where
        dim : Dimension ℓ-zero m (S × S)
        dim = subst (λ k → Dimension ℓ-zero k (S × S)) (cong suc (+-suc (suc d) (suc d)))
          (sigma-dimension n n (sphere n) (λ _ → sphere n))

      axis : (f : S → V) → Connected (Axis f)
      axis f = sections (sphere n) (λ x → f x ≡ refl)
        (λ x → isConnectedPath (2 + n) (isConnectedPath (3 + n)
          (isConnectedSubtr' d (4 + n) (subst (λ k → isConnected k (typ Y))
            (cong (5 +_) (+-suc d d)) (sphereConnected (suc m)))) _ _) _ _)

  abstract
    connected : Connected Choice
    connected = total Axes lifts λ f → both (axis (λ x → pair f x (pt X))) (axis (pair f (pt X)))

  module With (e : typ (Ω (S₊∙ (suc n))) ≃ J.James X)
      (unit : (x : S) → fst e (fst σ x) ≡ x J.∷ J.[])
      (v : V → coHomK m)
      (rule : (x : S₊ m) → v (toSusp (S₊∙ m) x) ≡ Tr.∣ x ∣ₕ) where
    module On (c : Choice) where
      private
        f = fst c
        module P = Pairs.Pairs X Y (pair f) (fst (snd c)) (snd (snd c))
        read : typ (Ω (S₊∙ (suc n))) → V
        read x = P.all-pairs (fst e x)

        bottom : (x : S) → read (fst σ x) ≡ refl
        bottom x = cong P.all-pairs (unit x) ∙ P.one-law x

      h : Cup.James
      h = read , cong read (sym (snd σ)) ∙ bottom (pt X)

      abstract
        agree : Cup.Agreement e v h
        agree = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt bottom) ,
          λ x y → cong v (cong P.all-pairs (secEq e (x J.∷ y J.∷ J.[])) ∙ P.two-law x y)
            ∙ rule (fst (f (x , y))) ∙ snd (f (x , y))

    module Value {Z : Type₀} (z : isSet Z) (F : (h : Cup.James) → Cup.Agreement e v h → Z) where
      private
        get : T.∥ Choice ∥₁ → Z
        get = T.rec→Set z (λ c → F (On.h c) (On.agree c)) λ a b → T.rec (z _ _)
          (cong (λ c → F (On.h c) (On.agree c))) (snd connected a b)

      value : Z
      value = get (fst connected)
      computes : (c : Choice) → value ≡ F (On.h c) (On.agree c)
      computes c = cong get (T.squash₁ (fst connected) T.∣ c ∣₁)

      possible : T.∥ Σ[ h ∈ Cup.James ] Σ[ a ∈ Cup.Agreement e v h ] value ≡ F h a ∥₁
      possible = T.map (λ c → On.h c , On.agree c , computes c) (fst connected)
