{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteApproximations where

-- Finite approximations in a bounded homotopy range. No size or
-- decidability assumption on equality of higher homotopy classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (ΣUnit; _×_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun)

data Presentation (n : ℕ) : Type₀ → Type₁ where
  void : Presentation n ⊥
  point : Presentation n Unit
  glue : {A B C : Type₀} (f : A → B) (g : A → C) →
    Presentation n A → Presentation n B → Presentation n C → Presentation n (P.Pushout f g)
  cover : {A B : Type₀} (f : A → B) → isConnectedFun n f → Presentation n A → Presentation n B

Approx : ℕ → Type₀ → Type₁
Approx n A = T.∥ Presentation n A ∥₁

FiniteType : Type₀ → Type₁
FiniteType A = (n : ℕ) → Approx n A

private
  variable
    n : ℕ
    A B C : Type₀

via : A ≃ B → Approx n A → Approx n B
via {n = n} e = subst (Approx n) (ua e)

pushout : (f : A → B) (g : A → C) → Approx n A → Approx n B → Approx n C → Approx n (P.Pushout f g)
pushout f g a b c = T.rec T.squash₁ (λ p → T.map2 (glue f g p) b c) a

module BaseChange {A B : Type₀} (f : A → B) (Y : B → Type₀) where
  map : Σ[ x ∈ A ] Y (f x) → Σ B Y
  map (x , y) = f x , y

  -- Explicit base change for the fibres of a connected map.
  module At (b : B) (y : Y b) where
    compare : Iso (fiber map (b , y)) (fiber f b)
    Iso.fun compare ((x , _) , p) = x , cong fst p
    Iso.inv compare (x , p) = (x , q i0) , (λ i → p i , q i)
      where
      q : (i : I) → Y (p i)
      q i = transp (λ j → Y (p (i ∨ ~ j))) i y
    Iso.sec compare _ = refl
    Iso.ret compare ((x , u) , p) t = (x , q t i0) , (λ i → fst (p i) , q t i)
      where
      q : (t i : I) → Y (fst (p i))
      q t i = transp (λ j → Y (fst (p (i ∨ (~ j ∧ ~ t))))) (i ∨ t) (snd (p (i ∨ ~ t)))

  connected : isConnectedFun n f → isConnectedFun n map
  connected {n} c (b , y) = subst (isConnected n) (sym (ua (isoToEquiv (At.compare b y)))) (c b)

private
  empty-sum : (F : ⊥ → Type₀) → ⊥ ≃ Σ ⊥ F
  empty-sum F = isoToEquiv e
    where
    e : Iso ⊥ (Σ ⊥ F)
    Iso.fun e ()
    Iso.inv e (x , _) = x
    Iso.sec e (() , _)
    Iso.ret e ()

  dependent : {A : Type₀} → Presentation n A → (F : A → Type₀) →
    ((x : A) → Approx n (F x)) → Approx n (Σ A F)
  dependent void F c = via (empty-sum F) T.∣ void ∣₁
  dependent point F c = via (invEquiv (ΣUnit F)) (c tt)
  dependent (glue f g x y z) F c = via (invEquiv (P.ΣPushout≃PushoutΣ f g F))
    (pushout (P.PushoutΣL f g F) (P.PushoutΣR f g F)
      (dependent x (λ a → F (P.inl (f a))) (λ a → c (P.inl (f a))))
      (dependent y (λ a → F (P.inl a)) (λ a → c (P.inl a)))
      (dependent z (λ a → F (P.inr a)) (λ a → c (P.inr a))))
  dependent (cover f h x) F c = T.map (cover (BaseChange.map f F) (BaseChange.connected f F h))
    (dependent x (λ a → F (f a)) (λ a → c (f a)))

sum : (F : A → Type₀) → Approx n A → ((x : A) → Approx n (F x)) → Approx n (Σ A F)
sum F a c = T.rec T.squash₁ (λ p → dependent p F c) a

product : Approx n A → Approx n B → Approx n (A × B)
product {B = B} a b = sum (λ _ → B) a (λ _ → b)
