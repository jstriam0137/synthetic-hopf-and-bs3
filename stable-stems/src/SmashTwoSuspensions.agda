{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SmashTwoSuspensions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.HITs.Sn using (S₊∙; IsoSucSphereSusp; IsoSucSphereSusp∙')
open import Cubical.HITs.Susp using (Susp; Susp∙; north; congSuspIso)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪)
open import Cubical.HITs.SmashProduct using (_⋀_; ⋀-fun≡; SuspSmashCommIso; ⋀≃)
open import Cubical.HITs.Pushout using (inl; inr; push)

module For (L : Pointed₀) where
  private
    base : S₊∙ 0 ⋀ L → typ L
    base (inl tt) = pt L
    base (inr (false , x)) = x
    base (inr (true , x)) = pt L
    base (push (inl false) i) = pt L
    base (push (inl true) i) = pt L
    base (push (inr x) i) = pt L
    base (push (push tt j) i) = pt L

    axis : (w : S₊∙ 0 ⋁ L) → Path (S₊∙ 0 ⋀ L) (inl tt) (inr (⋁↪ {A = S₊∙ 0} {B = L} w))
    axis = push
    seam : Path (S₊∙ 0 ⋁ L) (inl true) (inr (pt L))
    seam = push tt

    unit : Iso (S₊∙ 0 ⋀ L) (typ L)
    Iso.fun unit = base
    Iso.inv unit x = inr (false , x)
    Iso.sec unit _ = refl
    Iso.ret unit = ⋀-fun≡ {A = S₊∙ 0} {B = L} _ _
      (sym (axis (inl false)))
      (λ { (false , y) → refl ; (true , y) → sym (axis (inl false)) ∙ push (inr y) })
      (λ { false i j → push (inl false) (i ∨ ~ j)
         ; true → compPath-filler (sym (axis (inl false))) (axis (inl true))
           ▷ cong (sym (axis (inl false)) ∙_) (λ i → axis (seam i)) })
      (λ x → compPath-filler (sym (axis (inl false))) (push (inr x)))

    circle : Iso (S₊∙ 1 ⋀ L) (Susp (typ L))
    circle = compIso
      (equivToIso (⋀≃ (isoToEquiv (IsoSucSphereSusp 0) , IsoSucSphereSusp∙' 0) (idEquiv (typ L) , refl)))
      (compIso (SuspSmashCommIso {A = S₊∙ 0} {B = L}) (congSuspIso unit))

  two : Iso (S₊∙ 2 ⋀ L) (Susp (Susp (typ L)))
  two = compIso (SuspSmashCommIso {A = S₊∙ 1} {B = L}) (congSuspIso circle)

  point : Iso.fun two (inl tt) ≡ north
  point = refl
