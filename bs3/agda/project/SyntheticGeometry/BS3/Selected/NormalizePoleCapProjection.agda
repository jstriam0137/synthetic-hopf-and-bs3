{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.NormalizePoleCapProjection where

-- Normalize/repoint endpoint data with abstract data and path arguments.
-- This exposes the exact square projections without expanding a concrete
-- carrier comparison during transport algebra.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.NormalizePoleCaps as N
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TransportReflNaturality as Return

private
  project : ∀ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
    (f : B → C) (g : A → B) {a b c : A} {d : B}
    (p : a ≡ b) (q : b ≡ c) (r : g c ≡ d)
    → cong f (refl ∙ cong g p ∙ cong g q ∙ r)
      ≡ cong (f ∘ g) p ∙ cong (f ∘ g) q ∙ cong f r
  project f g p q r = cong (cong f) (sym (lUnit (cong g p ∙ cong g q ∙ r)))
    ∙ congFunct f (cong g p) (cong g q ∙ r)
    ∙ cong (cong (f ∘ g) p ∙_) (congFunct f (cong g q) r)

  combine : ∀ {ℓ} {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → cong Return.hold p ∙ cong Return.hold q ∙ transportRefl z
      ≡ transportRefl x ∙ (p ∙ q)
  combine p q = assoc (cong Return.hold p) (cong Return.hold q) (transportRefl _)
    ∙ cong (_∙ transportRefl _) (sym (congFunct Return.hold p q))
    ∙ Return.natural (p ∙ q)

module Comparison {ℓ} {A : Type ℓ} (c d e : N.Data A) (p : c ≡ d) (q : d ≡ e) where
  target : N.Data A
  target = Squares.replace (N.normalize e) (transportRefl (e .fst .fst))
    (transportRefl (e .snd .fst))
  complete : N.normalize c ≡ target
  complete = refl ∙ cong N.normalize p ∙ cong N.normalize q
    ∙ Squares.replacement (N.normalize e) (transportRefl (e .fst .fst))
      (transportRefl (e .snd .fst))

  north : cong (λ c → c .fst .fst) complete
    ≡ transportRefl (c .fst .fst)
      ∙ (cong (λ c → c .fst .fst) p ∙ cong (λ c → c .fst .fst) q)
  north = project (λ c → c .fst .fst) N.normalize p q
      (Squares.replacement (N.normalize e) (transportRefl (e .fst .fst))
        (transportRefl (e .snd .fst)))
    ∙ combine (cong (λ c → c .fst .fst) p) (cong (λ c → c .fst .fst) q)

  south : cong (λ c → c .snd .fst) complete
    ≡ transportRefl (c .snd .fst)
      ∙ (cong (λ c → c .snd .fst) p ∙ cong (λ c → c .snd .fst) q)
  south = project (λ c → c .snd .fst) N.normalize p q
      (Squares.replacement (N.normalize e) (transportRefl (e .fst .fst))
        (transportRefl (e .snd .fst)))
    ∙ combine (cong (λ c → c .snd .fst) p) (cong (λ c → c .snd .fst) q)
