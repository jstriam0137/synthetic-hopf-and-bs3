{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.Join2Calibration where

-- Rebase all four vertices and edges of a two-variable join diagram.
-- The interchange is carried through the full cubical filling, so this
-- changes the whole diagram rather than just its boundary labels.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.Join2 as J2
open J2.Data

private
  variable
    ℓA ℓB ℓC ℓD ℓP : Level
    A : Type ℓA
    B : Type ℓB
    C : Type ℓC
    D : Type ℓD
    P : Type ℓP

change : {x x′ y y′ : P} → x ≡ x′ → y ≡ y′ → x ≡ y → x′ ≡ y′
change p q r = sym p ∙∙ r ∙∙ q
formula : {x x′ y y′ : P} (p : x ≡ x′) (q : y ≡ y′) (r : x ≡ y)
  → change p q r ≡ (sym p ∙ r) ∙ q
formula p q r = doubleCompPath-elim (sym p) r q
from-id : {x y z : P} (p : x ≡ y) (q : y ≡ z) → change refl q p ≡ p ∙ q
from-id p q = formula refl q p ∙ cong (_∙ q) (sym (lUnit p))
at-id : {x y : P} (p : x ≡ y) → change refl refl p ≡ p
at-id p = from-id p refl ∙ sym (rUnit p)

module Corners (r : J2.Data A B C D P)
  (ac : A → C → P) (ad : A → D → P) (bc : B → C → P) (bd : B → D → P)
  (hAC : (a : A) (c : C) → ll r a c ≡ ac a c)
  (hAD : (a : A) (d : D) → lr r a d ≡ ad a d)
  (hBC : (b : B) (c : C) → rl r b c ≡ bc b c)
  (hBD : (b : B) (d : D) → rr r b d ≡ bd b d) where

  private
    left : (a : A) (c : C) (d : D) → PathP (λ t → hAC a c t ≡ hAD a d t)
      (left-edge r a c d) (change (hAC a c) (hAD a d) (left-edge r a c d))
    left a c d = doubleCompPath-filler (sym (hAC a c)) (left-edge r a c d) (hAD a d)
    right : (b : B) (c : C) (d : D) → PathP (λ t → hBC b c t ≡ hBD b d t)
      (right-edge r b c d) (change (hBC b c) (hBD b d) (right-edge r b c d))
    right b c d = doubleCompPath-filler (sym (hBC b c)) (right-edge r b c d) (hBD b d)
    lower : (c : C) (a : A) (b : B) → PathP (λ t → hAC a c t ≡ hBC b c t)
      (lower-edge r c a b) (change (hAC a c) (hBC b c) (lower-edge r c a b))
    lower c a b = doubleCompPath-filler (sym (hAC a c)) (lower-edge r c a b) (hBC b c)
    upper : (d : D) (a : A) (b : B) → PathP (λ t → hAD a d t ≡ hBD b d t)
      (upper-edge r d a b) (change (hAD a d) (hBD b d) (upper-edge r d a b))
    upper d a b = doubleCompPath-filler (sym (hAD a d)) (upper-edge r d a b) (hBD b d)

    variation : I → J2.Data A B C D P
    variation t .ll a c = hAC a c t
    variation t .lr a d = hAD a d t
    variation t .rl b c = hBC b c t
    variation t .rr b d = hBD b d t
    variation t .left-edge a c d = left a c d t
    variation t .right-edge b c d = right b c d t
    variation t .lower-edge c a b = lower c a b t
    variation t .upper-edge d a b = upper d a b t
    variation t .interchange a b c d i j = hfill
      (λ k → λ { (i = i0) → left a c d k j ; (i = i1) → right b c d k j
                 ; (j = i0) → lower c a b k i ; (j = i1) → upper d a b k i })
      (inS (interchange r a b c d i j)) t

  rebase : J2.Data A B C D P
  rebase = variation i1
  path : r ≡ rebase
  path t = variation t

module Edges (r : J2.Data A B C D P)
  (left : (a : A) (c : C) (d : D) → ll r a c ≡ lr r a d)
  (right : (b : B) (c : C) (d : D) → rl r b c ≡ rr r b d)
  (lower : (c : C) (a : A) (b : B) → ll r a c ≡ rl r b c)
  (upper : (d : D) (a : A) (b : B) → lr r a d ≡ rr r b d)
  (hL : (a : A) (c : C) (d : D) → left-edge r a c d ≡ left a c d)
  (hR : (b : B) (c : C) (d : D) → right-edge r b c d ≡ right b c d)
  (hD : (c : C) (a : A) (b : B) → lower-edge r c a b ≡ lower c a b)
  (hU : (d : D) (a : A) (b : B) → upper-edge r d a b ≡ upper d a b) where

  private
    variation : I → J2.Data A B C D P
    variation t .ll = ll r
    variation t .lr = lr r
    variation t .rl = rl r
    variation t .rr = rr r
    variation t .left-edge a c d = hL a c d t
    variation t .right-edge b c d = hR b c d t
    variation t .lower-edge c a b = hD c a b t
    variation t .upper-edge d a b = hU d a b t
    variation t .interchange a b c d i j = hfill
      (λ k → λ { (i = i0) → hL a c d k j ; (i = i1) → hR b c d k j
                 ; (j = i0) → hD c a b k i ; (j = i1) → hU d a b k i })
      (inS (interchange r a b c d i j)) t

  normalize : J2.Data A B C D P
  normalize = variation i1
  path : r ≡ normalize
  path t = variation t
