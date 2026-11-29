{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TransverseConeChart where

-- The actual direct associator presents each transverse closed cone.
-- Naturality includes its two-dimensional cell; the comparison is not
-- replaced by an independently selected sphere equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Back

private
  variable ℓA ℓB ℓC ℓD : Level
  hcomp-natural : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) {φ : I}
    (u : I → Partial φ A) (u₀ : A [ φ ↦ u i0 ])
    → f (hcomp u (outS u₀)) ≡ hcomp (λ k o → f (u k o)) (f (outS u₀))
  hcomp-natural f {φ} u u₀ i = hcomp
    (λ j → λ { (i = i0) → f (hfill u u₀ j)
              ; (i = i1) → hfill (λ k o → f (u k o)) (inS (f (outS u₀))) j
              ; (φ = i1) → f (u j 1=1) }) (f (outS u₀))

module Chart (A : Type ℓA) (B : Type ℓB) (C : Type ℓC) where
  Cone = J.join (J.join A B) C
  Nested = J.join A (J.join B C)

  equivalence : Cone ≃ Nested
  equivalence = J.joinAssocDirect
  read : Cone → Nested
  read = equivalence .fst
  write : Nested → Cone
  write = invEq equivalence

  plane : J.join A B → Nested
  plane (J.inl a) = J.inl a
  plane (J.inr b) = J.inr (J.inl b)
  plane (J.push a b i) = J.push a (J.inl b) i

  equator : (q : J.join A B) → read (J.inl q) ≡ plane q
  equator (J.inl a) = refl
  equator (J.inr b) = refl
  equator (J.push a b i) = refl

  plane-write : (q : J.join A B) → write (plane q) ≡ J.inl q
  plane-write (J.inl a) = refl
  plane-write (J.inr b) = refl
  plane-write (J.push a b i) = refl

  spoke : (c : C) (q : J.join A B) → plane q ≡ J.inr (J.inr c)
  spoke c q = sym (equator q) ∙ cong read (J.push q c)

module Include {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} {D : Type ℓD}
  (k : D → C) where
  module Source = Chart A B D
  module Target = Chart A B C
  module N = Back.Maps (λ (a : A) → a) (λ (b : B) → b) k using (natural)

  cone : Source.Cone → Target.Cone
  cone = J.join→ (λ q → q) k
  nested : Source.Nested → Target.Nested
  nested = J.join→ (λ a → a) (J.join→ (λ b → b) k)
  chart : Source.Cone → Target.Nested
  chart = Target.read ∘ cone

  natural : (z : Source.Cone) → chart z ≡ nested (Source.read z)
  natural (J.inl (J.inl a)) = refl
  natural (J.inl (J.inr b)) = refl
  natural (J.inl (J.push a b i)) = refl
  natural (J.inr d) = refl
  natural (J.push (J.inl a) d j) = refl
  natural (J.push (J.inr b) d j) = refl
  natural (J.push (J.push a b i) d j) t = hcomp-natural nested
    (λ r → λ { (i = i0) → J.push a (J.inr d) (j ∧ r)
              ; (i = i1) → J.inr (J.push b d j)
              ; (j = i0) → J.push a (J.inl b) i
              ; (j = i1) → J.push a (J.inr d) (i ∨ r) })
    (inS (J.push a (J.push b d j) i)) (~ t)

  compare : (x : Source.Nested) → chart (Source.write x) ≡ nested x
  compare x = natural (Source.write x) ∙ cong nested (secEq Source.equivalence x)

  compare-left : (a : A) → compare (J.inl a) ≡ refl
  compare-left a = sym (rUnit refl)

  -- Normalize only the comparison path, relative to every original
  -- vertex and edge.  Its complete comparison with `compare` is kept.
  comparison : (x : Source.Nested) → chart (Source.write x) ≡ nested x
  comparison (J.inl a) = refl
  comparison (J.inr (J.inl b)) = refl
  comparison (J.inr (J.inr d)) = refl
  comparison (J.inr (J.push b d j)) = refl
  comparison (J.push a (J.inl b) i) = refl
  comparison (J.push a (J.inr d) i) = refl
  comparison (J.push a (J.push b d j) i) k = hcomp
    (λ r → λ { (i = i0) → rUnit (refl {x = nested (J.inl a)}) (~ r) k
              ; (i = i1) → rUnit (refl {x = nested (J.inr (J.push b d j))}) (~ r) k
              ; (j = i0) → rUnit (refl {x = nested (J.push a (J.inl b) i)}) (~ r) k
              ; (j = i1) → rUnit (refl {x = nested (J.push a (J.inr d) i)}) (~ r) k
              ; (k = i0) → chart (Source.write (J.push a (J.push b d j) i))
              ; (k = i1) → nested (J.push a (J.push b d j) i) })
    (compare (J.push a (J.push b d j) i) k)

  comparison-original : (x : Source.Nested) → comparison x ≡ compare x
  comparison-original (J.inl a) = rUnit refl
  comparison-original (J.inr (J.inl b)) = rUnit refl
  comparison-original (J.inr (J.inr d)) = rUnit refl
  comparison-original (J.inr (J.push b d j)) = rUnit refl
  comparison-original (J.push a (J.inl b) i) = rUnit refl
  comparison-original (J.push a (J.inr d) i) = rUnit refl
  comparison-original (J.push a (J.push b d j) i) h k = hfill
    (λ r → λ { (i = i0) → rUnit (refl {x = nested (J.inl a)}) (~ r) k
              ; (i = i1) → rUnit (refl {x = nested (J.inr (J.push b d j))}) (~ r) k
              ; (j = i0) → rUnit (refl {x = nested (J.push a (J.inl b) i)}) (~ r) k
              ; (j = i1) → rUnit (refl {x = nested (J.push a (J.inr d) i)}) (~ r) k
              ; (k = i0) → chart (Source.write (J.push a (J.push b d j) i))
              ; (k = i1) → nested (J.push a (J.push b d j) i) })
    (inS (compare (J.push a (J.push b d j) i) k)) (~ h)

  on-equator : (q : J.join A B) → chart (J.inl q) ≡ Target.plane q
  on-equator (J.inl a) = refl
  on-equator (J.inr b) = refl
  on-equator (J.push a b i) = refl
