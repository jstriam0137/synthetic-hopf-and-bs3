{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.TriangleMeridianRotation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (symIso)
import HopfInvariantOne.Geometry.NaturalTotalConeTriangle as Rot

pad : ∀ {ℓ} {Z : Type ℓ} {x y : Z} (p : x ≡ y) → p ≡ (p ∙ refl) ∙ refl
pad p = rUnit p ∙ rUnit (p ∙ refl)

Pad : ∀ {ℓ} {Z : Type ℓ} {x y : Z} (p : x ≡ y) (z : Z) (e : y ≡ z) → Type ℓ
Pad p z e = p ≡ (p ∙ e) ∙ sym e

padAlong : ∀ {ℓ} {Z : Type ℓ} {x y z : Z} (l : x ≡ y) (e : y ≡ z) → Pad l z e
padAlong l = J (Pad l) (pad l)

pad-refl : ∀ {ℓ} {Z : Type ℓ} {x y : Z} (l : x ≡ y) → padAlong l refl ≡ pad l
pad-refl l = JRefl (Pad l) (pad l)

module At {ℓ : Level} (X Z : Type ℓ) (x : X) (n : X → Z) where
  module T = Rot.At X x
  module On (d t : singl x) (w : d ≡ t) where
    module C = T.Cells d t w
    module Boundary (l : n x ≡ n (d .fst)) (k : C.Side n l) where
      raw : (j : I) → n x ≡ n (d .snd j)
      raw j = ((λ s → l (j ∧ s)) ∙ (λ i → k i j)) ∙ sym (λ i → n (w i .snd j))
      e : n (d .fst) ≡ n (t .fst)
      e i = n (w i .fst)
      calibrates : C.Front n l → Type ℓ
      calibrates a = PathP (λ s → PathP (λ j → n x ≡ n (d .snd j)) (pad refl s) (padAlong l e s)) a (λ j → raw j)
    Property : C.Rotation → Type ℓ
    Property r = (l : n x ≡ n (d .fst)) (k : C.Side n l) → Boundary.calibrates l k (Iso.fun (C.Rotation.iso r n l) k)
  private
    center : singl x
    center = x , refl
    module O = On center center refl
    base : O.C.Rotation
    O.C.Rotation.iso base n l = symIso
    O.C.Rotation.natural base h n l k = refl
    core : O.Property base
    core l k = J (λ l q → O.Boundary.calibrates l (sym q) q) initial (sym k)
      where
      initial : O.Boundary.calibrates refl refl refl
      initial = subst (λ q → PathP (λ s → PathP (λ j → n x ≡ n x) (pad refl s) (q s)) refl (λ j → O.Boundary.raw refl refl j))
        (sym (pad-refl refl)) (λ s j → pad refl s)
    atr : (d : singl x) → T.Cells.Rotation d d refl
    atr (y , p) = J (λ y p → T.Cells.Rotation (y , p) (y , p) refl) base p
    evaluates : T.rotation center center refl ≡ base
    evaluates = JRefl (λ t w → T.Cells.Rotation center t w) (atr center)
      ∙ JRefl (λ y p → T.Cells.Rotation (y , p) (y , p) refl) base
    begin : O.Property (T.rotation center center refl)
    begin = subst O.Property (sym evaluates) core
    diagonal : (d : singl x) → On.Property d d refl (T.rotation d d refl)
    diagonal (y , p) = J (λ y p → On.Property (y , p) (y , p) refl (T.rotation (y , p) (y , p) refl)) begin p
  rotation : (d t : singl x) (w : d ≡ t) → On.Property d t w (T.rotation d t w)
  rotation d t = J (λ t w → On.Property d t w (T.rotation d t w)) (diagonal d)
