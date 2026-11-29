{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.HopfPlaneClutching where

-- A multiplication-preserving loop coordinate supplies a real extension
-- of the Hopf family over its attaching cofiber.  The resulting associator
-- is extracted from that extension, rather than chosen as input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.HopfPlaneAssociativity as PlaneAssoc

module Construction {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X))
  (product : (x y : typ X) → e .fst .fst (multiply x y) ≡ e .fst .fst x ∙ e .fst .fst y) where

  module H = Hopf.Construction X multiply left-unit right-unit connected using (Family; left)
  module A = PlaneAssoc.Construction X multiply left-unit right-unit connected using (Plane; module Extension)
  open H using (Family)
  open A using (Plane) public

  classifier : S.Susp (typ X) → typ B
  classifier S.north = pt B
  classifier S.south = pt B
  classifier (S.merid a i) = e .fst .fst a (~ i)

  read : (b : S.Susp (typ X)) → Family b → pt B ≡ classifier b
  read S.north x = sym (e .fst .fst x)
  read S.south x = sym (e .fst .fst x)
  read (S.merid a i) = ua→ {e = H.left a}
    {B = λ i → pt B ≡ e .fst .fst a (~ i)}
    {f₀ = λ x → sym (e .fst .fst x)} {f₁ = λ x → sym (e .fst .fst x)}
    (λ x → transport⁻
      (PathP≡compPath (sym (e .fst .fst x)) (sym (e .fst .fst a))
        (sym (e .fst .fst (multiply a x))))
      (sym (symDistr (e .fst .fst a) (e .fst .fst x))
        ∙ cong sym (sym (product a x)))) i

  read-is-equiv : (b : S.Susp (typ X)) → isEquiv (read b)
  read-is-equiv S.north = compEquiv (e .fst)
    (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))) .snd
  read-is-equiv S.south = compEquiv (e .fst)
    (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))) .snd
  read-is-equiv (S.merid a i) = isProp→PathP
    (λ i → isPropIsEquiv (read (S.merid a i)))
    (read-is-equiv S.north) (read-is-equiv S.south) i

  fiber-coordinate : (b : S.Susp (typ X)) → Family b ≃ (pt B ≡ classifier b)
  fiber-coordinate b = read b , read-is-equiv b

  extended-classifier : Plane → typ B
  extended-classifier (P.inl tt) = pt B
  extended-classifier (P.inr b) = classifier b
  extended-classifier (P.push (b , x) i) = read b x i

  extension : Plane → Type ℓB
  extension z = pt B ≡ extended-classifier z

  module Derived = A.Extension extension fiber-coordinate (invEquiv (e .fst)) using (charts; associator)
  open Derived renaming (charts to plane-charts; associator to plane-associator) public
