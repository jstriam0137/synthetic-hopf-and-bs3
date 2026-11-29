{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MeridianCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath; compPath→Square-faces; Square→compPathΩ²)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Physical.MixedMeridians as Mixed

private
  variable ℓ ℓN ℓQ : Level

nested : {N : Type ℓN} {Q : Type ℓQ} (n : N) {u q : Q} (p : u ≡ q)
  → Square (Jn.push n q) (cong Jn.inr p) (Jn.push n u) refl
nested n p i t = hcomp
  (λ k → λ
    { (t = i1) → Jn.inr (p (~ i ∨ k))
    ; (t = i0) → Jn.push n (p i0) i
    ; (i = i0) → Jn.push n (p i1) t
    ; (i = i1) → Jn.inr (p (t ∧ k)) })
  (hcomp
    (λ k → λ
      { (t = i0) → Jn.push n (p i0) (i ∧ k)
      ; (t = i1) → Jn.inr (p (~ i))
      ; (i = i0) → Jn.push n (p i1) t
      ; (i = i1) → Jn.push n (p i0) (t ∨ k) })
    (Jn.push n (p (~ i)) t))

canonical : {N : Type ℓN} {Q : Type ℓQ} (n : N) {u q : Q} (p : u ≡ q)
  → Square (Jn.push n q) (cong Jn.inr p) (Jn.push n u) refl
canonical n p = compPath→Square (Mixed.triangle n p ∙ rUnit (Jn.push n (p i1)))

private
  constant-nested : {X : Type ℓ} {x y : X} (r : x ≡ y) → Square r refl r refl
  constant-nested {y = y} r i t = hcomp
    (λ k → λ
      { (t = i1) → y
      ; (t = i0) → r i
      ; (i = i0) → r t
      ; (i = i1) → y })
    (hcomp
      (λ k → λ
        { (t = i0) → r (i ∧ k)
        ; (t = i1) → y
        ; (i = i0) → r t
        ; (i = i1) → r (t ∨ k) })
      (r t))

  constant-canonical : {X : Type ℓ} {x y : X} (r : x ≡ y) → Square r refl r refl
  constant-canonical r = compPath→Square
    ((sym (Square→compPath (λ i j → r j)) ∙ sym (lUnit r)) ∙ rUnit r)

  -- Both conversions retain the whole square.  Their round trip is the
  -- cancellation of a Kan filling followed by its reverse, relative to all
  -- four boundary faces.
  square-roundtrip : {X : Type ℓ} {a b c d : X}
    {p : a ≡ c} {q : b ≡ d} {r : a ≡ b} {s : c ≡ d}
    (sq : Square r s p q)
    → compPath→Square (Square→compPath sq) ≡ sq
  square-roundtrip {p = p} {q} {r} {s} sq h i j = outS
    (hcomp-unique u
      (inS (Square→compPath sq j i))
      (λ k → inS (hfill (λ t → u (~ t)) (inS (sq i j)) (~ k)))) h
    where
    u = compPath→Square-faces p q r s i j

  nested-unit : {X : Type ℓ} (x : X)
    → constant-nested (refl {x = x}) ≡ refl
  nested-unit x = shrink-outer ∙ shrink-inner
    where
    inner : Square (refl {x = x}) refl refl refl
    inner i j = hcomp
      (λ k → λ { (j = i0) → x; (j = i1) → x
                 ; (i = i0) → x; (i = i1) → x }) x
    shrink-outer : constant-nested (refl {x = x}) ≡ inner
    shrink-outer h i j = hfill
      (λ k → λ { (j = i1) → x; (j = i0) → x
                 ; (i = i0) → x; (i = i1) → x })
      (inS (inner i j)) (~ h)
    shrink-inner : inner ≡ refl
    shrink-inner h i j = hfill
      (λ k → λ { (j = i0) → x; (j = i1) → x
                 ; (i = i0) → x; (i = i1) → x }) (inS x) (~ h)

  units-at-refl : {X : Type ℓ} (x : X)
    → lUnit (refl {x = x}) ≡ rUnit refl
  units-at-refl x = refl

  canonical-unit : {X : Type ℓ} (x : X)
    → constant-canonical (refl {x = x}) ≡ refl
  canonical-unit x = cong compPath→Square input ∙ square-roundtrip refl
    where
    S = Square→compPath (refl {x = refl {x = x}})
    S-refl : S ≡ refl
    S-refl = Square→compPathΩ² refl
    input : ((sym S ∙ sym (lUnit (refl {x = x}))) ∙ rUnit refl) ≡ S
    input = cong₂ (λ s u → (sym s ∙ sym u) ∙ rUnit refl)
        S-refl (units-at-refl x)
      ∙ cong (_∙ rUnit refl) (sym (lUnit (sym (rUnit refl))))
      ∙ lCancel (rUnit refl)
      ∙ sym S-refl

  constant-coherence : {X : Type ℓ} {x y : X} (r : x ≡ y)
    → constant-nested r ≡ constant-canonical r
  constant-coherence {X = X} {x = x} = J
    (λ y r → constant-nested r ≡ constant-canonical r)
    (nested-unit x ∙ sym (canonical-unit x))

coherence : {N : Type ℓN} {Q : Type ℓQ} (n : N) {u q : Q} (p : u ≡ q)
  → nested n p ≡ canonical n p
coherence n {u = u} = J (λ q p → nested n p ≡ canonical n p)
  (constant-coherence (Jn.push n u))
