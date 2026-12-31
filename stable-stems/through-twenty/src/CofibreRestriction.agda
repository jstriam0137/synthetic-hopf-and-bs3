{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CofibreRestriction where

-- For maps out of a cofibre the connectivity cost of forgetting
-- the nullhomotopy is one level of the map space on the subspace.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (fiberProjIso; _×_)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Wedge using (_⋁_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import Cubical.Foundations.Function using (idfun)

abstract
  total : (n : ℕ) {A B : Type} (f : A → B) →
    isConnected n B → isConnectedFun n f → isConnected n A
  total n f c h = isConnectedFun→isConnected n (isConnectedComp (λ _ → tt) f n
    (isConnected→isConnectedFun n c) h)

  sum : (n : ℕ) {A : Type} {B : A → Type} → isConnected n A →
    ((x : A) → isConnected n (B x)) → isConnected n (Σ A B)
  sum n {A} {B} c h = total n fst c
    (λ x → isConnectedRetractFromIso n (invIso (fiberProjIso A B x)) (h x))

  loops : (n d : ℕ) (Y : Pointed₀) → isConnected (d + n) (typ Y) →
    isConnected n (typ ((Ω^ d) Y))
  loops n zero Y c = c
  loops n (suc d) Y c = isConnectedPath n (loops (suc n) d Y
    (subst (λ j → isConnected j (typ Y)) (sym (+-suc d n)) c)) _ _

  sphere : (n d : ℕ) {Y : Type} → isConnected (d + n) Y → isConnected n (S₊ d → Y)
  sphere n d c = total n (λ f → f (pt (S₊∙ d))) (isConnectedSubtr n d c)
    (λ y → isConnectedRetractFromIso n (IsoSphereMapΩ {A = _ , y} d) (loops n d (_ , y) c))

module Wedge (X : Pointed₀) (Y : Type) where
  private
    M = typ X → Y
    W = X ⋁ X → Y
    D = Σ[ f ∈ M ] Σ[ g ∈ M ] f (pt X) ≡ g (pt X)
    read : W → D
    read f = (λ x → f (inl x)) , (λ y → f (inr y)) , λ i → f (push tt i)
    build : D → W
    build (f , g , p) (inl x) = f x
    build (f , g , p) (inr y) = g y
    build (f , g , p) (push tt i) = p i
    back : (f : W) → build (read f) ≡ f
    back f = funExt λ { (inl _) → refl ; (inr _) → refl ; (push tt _) → refl }

  abstract
    connected : (n : ℕ) → isConnected (suc n) Y → isConnected n M → isConnected n W
    connected n c h = isConnectedRetract n read build back
      (sum n h λ _ → sum n h λ _ → isConnectedPath n c _ _)

module At {A B : Type} (i : A → B) (Y : Pointed₀) where
  C : Pointed₀
  C = cofib i , inl tt
  restrict : (C →∙ Y) → B → typ Y
  restrict f b = fst f (inr b)
  private
    D : (B → typ Y) → Type
    D v = Σ[ z ∈ fiber (idfun _) (pt Y) ] Path (A → typ Y) (λ _ → fst z) (λ x → v (i x))
    read : (v : B → typ Y) → fiber restrict v → D v
    read v ((f , p) , t) = (f (inl tt) , p) ,
      (λ j x → f (push x j)) ∙ (λ j x → t j (i x))

    build : (v : B → typ Y) → D v → fiber restrict v
    build v ((y , p) , q) = (f , p) , refl
      where
      f : cofib i → typ Y
      f (inl tt) = y
      f (inr b) = v b
      f (push a j) = q j a

    back : (v : B → typ Y) (t : fiber restrict v) → build v (read v t) ≡ t
    back v ((f , p) , q) = J (λ u r → build u (read u ((f , p) , r)) ≡ ((f , p) , r))
      (cong (build _) (cong ((f (inl tt) , p) ,_) (sym (rUnit (λ j x → f (push x j))))) ∙ base) q
      where
      w : D (restrict (f , p))
      w = (f (inl tt) , p) , λ j x → f (push x j)
      g : fst (fst (build (restrict (f , p)) w)) ≡ f
      g = funExt λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }
      base : build (restrict (f , p)) w ≡ ((f , p) , refl)
      base j = (g j , p) , refl

  abstract
    connected : (n : ℕ) → isConnected (suc n) (A → typ Y) → isConnectedFun n restrict
    connected n c v = isConnectedRetract n (read v) (build v) (back v)
      (sum n (isConnectedId {n = n} (pt Y)) (λ _ → isConnectedPath n c _ _))
