{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveMonodromy where

-- The simultaneous action on the two equatorial labels is a rotation.
-- This proves its full universe path trivial and retains the resulting
-- marked-member change as an actual loop of the projective line.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not; _⊕_)
open import Cubical.Data.Sigma
open import Cubical.HITs.RPn.Base using (isContrBoolPointedEquiv)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Polar.FlagQuarterTurn as Quarter
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.PlaneCofiber

module Rotation (T : TwoPointSets) where
  module Q = Quarter.Construction T using (quarter-turn; plane-reverse; rotate-paths)
  twice : (z : Square T) → Q.quarter-turn .fst (Q.quarter-turn .fst z) ≡ Q.plane-reverse .fst z
  twice (J.inl a) = refl
  twice (J.inr b) = refl
  twice (J.push a b i) = refl
  half-turn : (z : Square T) → Q.plane-reverse .fst z ≡ z
  half-turn z = sym (Q.rotate-paths z ∙ cong (Q.quarter-turn .fst) (Q.rotate-paths z) ∙ twice z)

private
  join-id : {A : Type₀} (z : J.join A A) → J.join→ (idfun A) (idfun A) z ≡ z
  join-id (J.inl a) = refl
  join-id (J.inr b) = refl
  join-id (J.push a b i) = refl
  labels : {A B : Type₀} {f g : A → B} → ((x : A) → f x ≡ g x)
    → (z : J.join A A) → J.join→ f f z ≡ J.join→ g g z
  labels p (J.inl a) = cong J.inl (p a)
  labels p (J.inr b) = cong J.inr (p b)
  labels p (J.push a b i) j = J.push (p a j) (p b j) i

bool-half-turn : (z : Square two-point-origin) → J.join→ not not z ≡ z
bool-half-turn z = sym (labels (Two.flip-bool (two-point-origin .snd)) z)
  ∙ Rotation.half-turn two-point-origin z

private
  xor-action : (b : Bool) (z : J.join Bool Bool) → J.join→ (b ⊕_) (b ⊕_) z ≡ z
  xor-action false = join-id
  xor-action true = bool-half-turn
  equiv-action : (e : Bool ≃ Bool) (z : J.join Bool Bool) → J.join→ (e .fst) (e .fst) z ≡ z
  equiv-action e z = cong (λ f → J.join→ f f z) (sym classified)
    ∙ xor-action (e .fst false) z
    where
    classified : (e .fst false ⊕_) ≡ e .fst
    classified = cong (λ v → v .fst .fst)
      (isContrBoolPointedEquiv (e .fst false) .snd (e , refl))

  join-along : {A B : Type₀} (p : A ≡ B) (z : J.join A A)
    → PathP (λ i → J.join (p i) (p i)) z (J.join→ (transport p) (transport p) z)
  join-along p (J.inl a) i = J.inl (transport-filler p a i)
  join-along p (J.inr b) i = J.inr (transport-filler p b i)
  join-along p (J.push a b j) i = J.push (transport-filler p a i) (transport-filler p b i) j

square-action : (p : Bool ≡ Bool) → cong (λ T → J.join T T) p ≡ refl
square-action p = isoFunInjective univalenceIso _ _ (equivEq (funExt (λ z →
  fromPathP (join-along p z) ∙ equiv-action (pathToEquiv p) z ∙ sym (transportRefl z))))

northmark southmark : Marked
northmark = two-point-origin , true
southmark = two-point-origin , false
switch : northmark ≡ southmark
switch = marked-contractible .snd southmark

V : Marked → Type₀
V m = Square (m .fst)
change : (q : Square two-point-origin) → subst V switch q ≡ q
change q = cong (λ p → transport p q)
  (square-action (cong (λ m → m .fst .fst) switch)) ∙ transportRefl q

moving : (q : Square two-point-origin) → Path (Σ Marked V) (northmark , q) (southmark , q)
moving q = ΣPathP (switch , toPathP (change q))
forget : Σ Marked V → Line
forget (m , q) = m .fst , q

equator-turn : (q : Square two-point-origin) → cover q ≡ cover q
equator-turn q = cong forget (moving q)
