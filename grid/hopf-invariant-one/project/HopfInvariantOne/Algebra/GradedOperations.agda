{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.GradedOperations where

-- Degree-changing additive operations act on the genuine direct sum.
-- Its component inclusions reflect equality and zero; moving to the
-- total group therefore preserves the nonvanishing obstruction.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.DirectSumHIT
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DSP
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP

module Total {ℓ} (G : ℕ → AbGroup ℓ) where
  Carrier : ℕ → Type ℓ
  Carrier n = G n .fst

  structure : (n : ℕ) → AbGroupStr (Carrier n)
  structure n = G n .snd

  total : AbGroup ℓ
  total = ⊕HIT-AbGr ℕ Carrier structure

  ι : (n : ℕ) → Carrier n → total .fst
  ι = DS.base

  ι-hom : (n : ℕ) → AbGroupHom (G n) total
  ι-hom n = ι n , makeIsGroupHom (λ x y → sym (DS.base-add n x y))

  ι-zero : (n : ℕ) → ι n (AbGroupStr.0g (G n .snd)) ≡ AbGroupStr.0g (total .snd)
  ι-zero = DS.base-neutral

  ι-injective : (n : ℕ) {x y : Carrier n} → ι n x ≡ ι n y → x ≡ y
  ι-injective n = DSP.DecIndec-BaseProperties.base-inj ℕ discreteℕ Carrier structure

  ι-reflects-zero : (n : ℕ) (x : Carrier n)
    → ι n x ≡ AbGroupStr.0g (total .snd) → x ≡ AbGroupStr.0g (G n .snd)
  ι-reflects-zero n x p = ι-injective n (p ∙ sym (ι-zero n))

  hom-agreement : ∀ {ℓ′} (H : AbGroup ℓ′) (f g : AbGroupHom total H)
    → ((n : ℕ) (x : Carrier n) → f .fst (ι n x) ≡ g .fst (ι n x))
    → (x : total .fst) → f .fst x ≡ g .fst x
  hom-agreement H f g generators = DS.DS-Ind-Prop.f ℕ Carrier structure
    (λ x → f .fst x ≡ g .fst x) (λ _ → AbGroupStr.is-set (H .snd) _ _)
    (IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (g .snd)))
    generators
    (λ {x} {y} px py → IsGroupHom.pres· (f .snd) x y
      ∙ cong₂ (AbGroupStr._+_ (H .snd)) px py
      ∙ sym (IsGroupHom.pres· (g .snd) x y))

module Map {ℓ ℓ′} (G : ℕ → AbGroup ℓ) (H : ℕ → AbGroup ℓ′)
  (degree : ℕ → ℕ)
  (f : (n : ℕ) → AbGroupHom (G n) (H (degree n))) where
  module Source = Total G
  module Target = Total H

  private
    components : (n : ℕ) → AbGroupHom (G n) Target.total
    components n = compGroupHom (f n) (Target.ι-hom (degree n))

  extend : AbGroupHom Source.total Target.total
  extend = UP.⊕HIT→H-hom ℕ Source.Carrier Source.structure Target.total components

  extend-inclusion : (n : ℕ) (x : G n .fst)
    → extend .fst (Source.ι n x) ≡ Target.ι (degree n) (f n .fst x)
  extend-inclusion n x = refl

-- Keeping the bounded case split abstract prevents elaboration from
-- unfolding a large geometric operation when comparing its index proofs.
module Bounded {ℓ} (G : ℕ → AbGroup ℓ) (degree : ℕ → ℕ → ℕ)
  (f : (n i : ℕ) → i ≤ n → AbGroupHom (G n) (G (degree n i))) where

  operation : (n i : ℕ) → AbGroupHom (G n) (G (degree n i))
  operation n i with ≤Dec i n
  ... | yes p = f n i p
  ... | no _ = trivGroupHom

  below : (n i : ℕ) (p : i ≤ n) (x : G n .fst)
    → operation n i .fst x ≡ f n i p .fst x
  below n i p x with ≤Dec i n
  ... | yes q = cong (λ r → f n i r .fst x) (isProp≤ q p)
  ... | no not-below = Empty.rec (not-below p)

  above : (n i : ℕ) → ¬ (i ≤ n) → (x : G n .fst)
    → operation n i .fst x ≡ AbGroupStr.0g (G (degree n i) .snd)
  above n i not-below x with ≤Dec i n
  ... | yes p = Empty.rec (not-below p)
  ... | no _ = refl

module BoundedNaturality {ℓ ℓ′}
  (G : ℕ → AbGroup ℓ) (H : ℕ → AbGroup ℓ′) (degree : ℕ → ℕ → ℕ)
  (f : (n i : ℕ) → i ≤ n → AbGroupHom (G n) (G (degree n i)))
  (g : (n i : ℕ) → i ≤ n → AbGroupHom (H n) (H (degree n i)))
  (h : (n : ℕ) → AbGroupHom (G n) (H n))
  (commutes : (n i : ℕ) (p : i ≤ n) (x : G n .fst)
    → h (degree n i) .fst (f n i p .fst x) ≡ g n i p .fst (h n .fst x)) where
  private
    module Source = Bounded G degree f
    module Target = Bounded H degree g

  natural : (n i : ℕ) (x : G n .fst)
    → h (degree n i) .fst (Source.operation n i .fst x)
      ≡ Target.operation n i .fst (h n .fst x)
  natural n i x with ≤Dec i n
  ... | yes p = commutes n i p x
  ... | no _ = IsGroupHom.pres1 (h (degree n i) .snd)

module BoundedTotal {ℓ} (G : ℕ → AbGroup ℓ) (degree : ℕ → ℕ → ℕ)
  (f : (n i : ℕ) → i ≤ n → AbGroupHom (G n) (G (degree n i))) where
  module H = Total G
  open H public using (total; ι; ι-hom; ι-zero; ι-injective; ι-reflects-zero)
  module Bound = Bounded G degree f
  open Bound public renaming (operation to unstable; below to unstable-below; above to unstable-above)
  module Extension (i : ℕ) = Map G G (λ n → degree n i) (λ n → unstable n i)

  Sq : ℕ → AbGroupHom total total
  Sq i = Extension.extend i

  Sq-inclusion : (n i : ℕ) (u : G n .fst)
    → Sq i .fst (ι n u) ≡ ι (degree n i) (unstable n i .fst u)
  Sq-inclusion n i u = refl

  Sq-below : (n i : ℕ) (p : i ≤ n) (u : G n .fst)
    → Sq i .fst (ι n u) ≡ ι (degree n i) (f n i p .fst u)
  Sq-below n i p u = cong (ι (degree n i)) (unstable-below n i p u)

  Sq-above : (n i : ℕ) → ¬ (i ≤ n) → (u : G n .fst)
    → Sq i .fst (ι n u) ≡ AbGroupStr.0g (total .snd)
  Sq-above n i not-below u =
    cong (ι (degree n i)) (unstable-above n i not-below u) ∙ ι-zero (degree n i)

  Sq-reflects-nonzero : (n i : ℕ) (p : i ≤ n) (u : G n .fst)
    → ¬ (f n i p .fst u ≡ AbGroupStr.0g (G (degree n i) .snd))
    → ¬ (Sq i .fst (ι n u) ≡ AbGroupStr.0g (total .snd))
  Sq-reflects-nonzero n i p u nonzero equality =
    nonzero (ι-reflects-zero (degree n i) (f n i p .fst u) (sym (Sq-below n i p u) ∙ equality))

  Sq-lifts-zero : (n i : ℕ) (p : i ≤ n) (u : G n .fst)
    → f n i p .fst u ≡ AbGroupStr.0g (G (degree n i) .snd)
    → Sq i .fst (ι n u) ≡ AbGroupStr.0g (total .snd)
  Sq-lifts-zero n i p u equality = Sq-below n i p u
    ∙ cong (ι (degree n i)) equality ∙ ι-zero (degree n i)

module BoundedTotalNaturality {ℓ ℓ′}
  (G : ℕ → AbGroup ℓ) (H : ℕ → AbGroup ℓ′) (degree : ℕ → ℕ → ℕ)
  (f : (n i : ℕ) → i ≤ n → AbGroupHom (G n) (G (degree n i)))
  (g : (n i : ℕ) → i ≤ n → AbGroupHom (H n) (H (degree n i)))
  (h : (n : ℕ) → AbGroupHom (G n) (H n))
  (commutes : (n i : ℕ) (p : i ≤ n) (x : G n .fst)
    → h (degree n i) .fst (f n i p .fst x) ≡ g n i p .fst (h n .fst x)) where
  module Source = BoundedTotal G degree f
  module Target = BoundedTotal H degree g
  module Pullback = Map G H (λ n → n) h
  module Bounds = BoundedNaturality G H degree f g h commutes

  pullback : AbGroupHom Source.total Target.total
  pullback = Pullback.extend

  Sq-natural : (i : ℕ) (x : Source.total .fst)
    → pullback .fst (Source.Sq i .fst x) ≡ Target.Sq i .fst (pullback .fst x)
  Sq-natural i = Source.H.hom-agreement Target.total
    (compGroupHom (Source.Sq i) pullback) (compGroupHom pullback (Target.Sq i))
    (λ n u → cong (Target.ι (degree n i)) (Bounds.natural n i u))
