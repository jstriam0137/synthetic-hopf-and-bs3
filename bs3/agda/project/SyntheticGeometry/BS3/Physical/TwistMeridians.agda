{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.TwistMeridians where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Polar.JoinMaps as Maps
import SyntheticGeometry.BS3.Physical.MixedMeridians as Mixed
import SyntheticGeometry.BS3.Physical.MeridianCube as Cube

private
  map-hcomp : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} {φ}
    (f : X → Y) (u : I → Partial φ X) (x : X [ φ ↦ u i0 ])
    → (f (hcomp u (outS x)) ≡ hcomp (λ k o → f (u k o)) (f (outS x)))
      [ φ ↦ (λ { (φ = i1) → refl }) ]
  map-hcomp f u x = inS (sym (outS (hcomp-unique
    (λ k o → f (u k o)) (inS (f (outS x)))
    (λ k → inS (f (hfill u x k))))))

module Twist {N A U : Type} where
  move : Jn.join A (Jn.join N U) → Jn.join N (Jn.join A U)
  move = Maps.twist .fst

  rim : (z : Jn.join N U) → Jn.join→ (λ n → n) Jn.inr z ≡ move (Jn.inr z)
  rim (Jn.inl n) = refl
  rim (Jn.inr u) = refl
  rim (Jn.push n u i) = refl

  rim-normal : (n : N) → rim (Jn.inl n) ≡ refl
  rim-normal n = refl
  rim-transverse : (u : U) → rim (Jn.inr u) ≡ refl
  rim-transverse u = refl

  actual : (a : A) (z : Jn.join N U)
    → Jn.join→ (λ n → n) Jn.inr z ≡ Jn.inr (Jn.inl a)
  actual a z = rim z ∙ cong move (sym (Jn.push a z))

  actual-normal : (a : A) (n : N) → actual a (Jn.inl n) ≡ Jn.push n (Jn.inl a)
  actual-normal a n = sym (lUnit (Jn.push n (Jn.inl a)))
  actual-transverse : (a : A) (u : U)
    → actual a (Jn.inr u) ≡ cong Jn.inr (sym (Jn.push a u))
  actual-transverse a u = sym (lUnit (cong Jn.inr (sym (Jn.push a u))))

  edge-expansion : (a : A) (n : N) (u : U)
    → (λ i t → move (Jn.push a (Jn.push n u i) (~ t)))
      ≡ Cube.nested n (sym (Jn.push a u))
  edge-expansion a n u h i t = outS
    (map-hcomp after-back walls (inS (Jn.push (Jn.push a n (~ t)) u i))) h
    where
    after-back : Jn.join (Jn.join A N) U → Jn.join N (Jn.join A U)
    after-back z = Jn.joinAssocDirect .fst
      (Jn.join→ Jn.join-commFun (λ u → u) z)
    walls : I → Partial (t ∨ ~ t ∨ ~ i ∨ i) (Jn.join (Jn.join A N) U)
    walls k = λ
      { (t = i1) → Jn.push (Jn.inl a) u (i ∧ ~ k)
      ; (t = i0) → Jn.push (Jn.inr n) u i
      ; (i = i0) → Jn.inl (Jn.push a n (~ t))
      ; (i = i1) → Jn.push (Jn.inl a) u (~ t ∨ ~ k) }

  edge-comparison : (a : A) (n : N) (u : U)
    → (λ i t → move (Jn.push a (Jn.push n u i) (~ t)))
      ≡ Mixed.edge Jn.inr (Jn.inl a) (λ u → sym (Jn.push a u)) n u
  edge-comparison a n u = edge-expansion a n u
    ∙ Cube.coherence n (sym (Jn.push a u))

  meridian : (a : A) (z : Jn.join N U) → actual a z ≡ Mixed.axial a z
  meridian a (Jn.inl n) = actual-normal a n ∙ refl
  meridian a (Jn.inr u) = actual-transverse a u ∙ refl
  meridian a (Jn.push n u i) =
    sym (lUnit (cong move (sym (Jn.push a (Jn.push n u i)))))
    ∙ (λ h t → edge-comparison a n u h i t)
