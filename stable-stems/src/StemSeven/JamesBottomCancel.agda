{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomCancel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Wedge using (_⋁_; proj⋁ᵣ; cofibInl-⋁)
import Cubical.HITs.Pushout as P
import StemSeven.JamesBottomAxes as A
import StemSeven.JamesBottomCollapse as R
open import Cubical.Homotopy.Connected using (isEquiv→isConnected; isConnectedComp; isConnectedFun)

private
  term : {X : Type₀} → X → Unit
  term _ = tt

inc : {X N : Type₀} (u : X → N) → N → P.cofib u
inc u = P.inr

-- Cancel a wedge axis which maps by the identity into the south vertex.
module Cancel (X Y : Pointed₀) {N : Type₀} (v : X ⋁ Y → N) where
  private
    W = X ⋁ Y
    l : typ X → W
    l = P.inl
    u : W → Unit × typ Y
    u w = tt , proj⋁ᵣ {A = X} {B = Y} w
    S = P.Pushout l term
    back : S ≃ (Unit × typ Y)
    back = compEquiv (P.symPushout l term) (compEquiv (isoToEquiv (cofibInl-⋁ {A = X} {B = Y}))
        (isoToEquiv (iso (tt ,_) snd (λ _ → refl) (λ _ → refl))))
    back-law : fst back ∘ P.inl ≡ u
    back-law = funExt λ { (P.inl x) → refl ; (P.inr y) → refl ; (P.push tt i) → refl }
    replace : P.Pushout {C = S} v P.inl ≃ P.Pushout v u
    replace = P.pushoutEquiv v P.inl v u (idEquiv W) (idEquiv N) back refl back-law
    push-rev = P.symPushout term (v ∘ l)
    expand = invEquiv (isoToEquiv (P.PushoutDistr.PushoutDistrIso v l term))

  from-horizontal : P.cofib (v ∘ l) ≃ P.Pushout u v
  from-horizontal = compEquiv push-rev (compEquiv expand (compEquiv replace (P.symPushout v u)))

  on-north : (n : N) → fst from-horizontal (P.inr n) ≡ P.inr n
  on-north n = refl

-- Two independent cone attachments can be performed in either order.
module Swap {X Y N : Type₀} (x : X → N) (y : Y → N) where
  upper : P.cofib (inc x ∘ y) → P.cofib (inc y ∘ x)
  upper (P.inl tt) = P.inr (P.inl tt)
  upper (P.inr (P.inl tt)) = P.inl tt
  upper (P.inr (P.inr n)) = P.inr (P.inr n)
  upper (P.inr (P.push a i)) = P.push a i
  upper (P.push b i) = P.inr (P.push b i)

private
  module Reorder {X Y N : Type₀} (x : X → N) (y : Y → N) where
    q = Swap.upper x y
    p = Swap.upper y x
    back : (z : P.cofib (inc x ∘ y)) → p (q z) ≡ z
    back (P.inl tt) = refl
    back (P.inr (P.inl tt)) = refl
    back (P.inr (P.inr n)) = refl
    back (P.inr (P.push a i)) = refl
    back (P.push a i) = refl

swap : {X Y N : Type₀} (x : X → N) (y : Y → N)
  → P.cofib (inc x ∘ y) ≃ P.cofib (inc y ∘ x)
swap x y = isoToEquiv (iso (Swap.upper x y) (Swap.upper y x)
  (Reorder.back y x) (Reorder.back x y))

horizontal : A.K → S₊ 4 × A.North
horizontal k = A.right (k , A.s₀)
bottom : S₊ 4 → S₊ 4 × A.North
bottom x = x , refl
Half = P.cofib bottom

private
  module Axis = Cancel A.K∙ A.South∙ (A.right ∘ A.axes)
  proj : (w : A.Axes) → A.left (A.axes w) ≡ (tt , proj⋁ᵣ {A = A.K∙} {B = A.South∙} w)
  proj (P.inl x) = refl
  proj (P.inr y) = refl
  proj (P.push tt i) = refl
  first : P.cofib horizontal ≃ A.Model
  first = compEquiv Axis.from-horizontal
    (P.pushoutEquiv _ _ (A.left ∘ A.axes) (A.right ∘ A.axes) (idEquiv _) (idEquiv _) (idEquiv _)
      (funExt (λ w → sym (proj w))) refl)

  axis-base : S₊ 4 → A.Model
  axis-base x = P.inr (bottom x)
  add-bottom : P.cofib (inc horizontal ∘ bottom) ≃ typ A.Reduced
  add-bottom = P.pushoutEquiv term (inc horizontal ∘ bottom)
    term axis-base
    (idEquiv (S₊ 4)) (idEquiv Unit) first refl refl

OneCone : Pointed₀
OneCone = P.cofib∙ (inc bottom ∘ horizontal)

to-axes : typ OneCone ≃ typ A.Reduced
to-axes = compEquiv (swap bottom horizontal) add-bottom
