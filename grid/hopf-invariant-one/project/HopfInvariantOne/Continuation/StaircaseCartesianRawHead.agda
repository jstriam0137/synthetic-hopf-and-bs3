{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianRawHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.VerticalRawHead as GridHead
import HopfInvariantOne.Continuation.StaircaseRawPoint as Point
import HopfInvariantOne.Continuation.StaircaseSplitHeadSource as Split
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseCartesianHeadSource as Compare

private
  paste : {A : Type₀} (x y z : A) → x ≡ y → y ≡ z → x ≡ z
  paste x y z p q = p ∙ q
  after : {A B : Type₀} (h : A → B) (x : B) (y z : A) → x ≡ h y → y ≡ z → x ≡ h z
  after h x y z p q = p ∙ cong h q

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  private module K = Compare.At F G f g n i j using (module H; module C)
  private module L = Layers.At F G f g using (grid; module L)
  private module S = Slot.At F G f g using (CF; CG; raw; cell; layer; wedge)
  private module P = Point.At F G f g using (unfolds; head; back)
  private module H = GridHead.At L.grid n i j using (enters)
  private module T = Split.At L.grid n i j using (enter; named-entry; entry-computes)
  private
    r = suc (n + j)
    A = S.CF i ⋀∙ S.CG r
    back = ≃∙map (invEquiv∙ K.C.X.equivalence)
    rev = P.back (suc n) i j
    Z = L.L.V.Cell i r
    as-cell : (l : typ A) → S.cell i r .fst l ≡ K.C.vertex .fst (back .fst l)
    as-cell l = refl
    start : (l : typ A) → S.raw 0 (suc n) i j .fst l ≡ rev (inl (S.cell i r .fst l))
    start l = after rev (S.raw 0 (suc n) i j .fst l) (S.wedge 0 (suc n) i j .fst l)
      (inl (S.cell i r .fst l)) (P.unfolds 0 (suc n) i j l) (P.head n i j l)
    names : (x : typ Z) → T.named-entry x ≡ K.H.named-entry x
    names x = refl
    at-head : (x : typ Z) → T.enter x ≡ K.H.enter x
    at-head x = paste (T.enter x) (T.named-entry x) (K.H.enter x) (T.entry-computes x)
      (paste (T.named-entry x) (K.H.named-entry x) (K.H.enter x) (names x) (sym (K.H.entry-computes x)))
  abstract
    aligns : (l : typ A) → S.raw 0 (suc n) i j .fst l ≡ K.H.enter (K.C.vertex .fst (back .fst l))
    aligns l = paste x u final (start l) (paste u v final (H.enters z)
      (after K.H.enter v z z′ (at-head z) (as-cell l)))
      where
      z z′ : typ Z
      z = S.cell i r .fst l
      z′ = K.C.vertex .fst (back .fst l)
      x u v final : typ (S.layer (suc n) i j)
      x = S.raw 0 (suc n) i j .fst l
      u = rev (inl z)
      v = T.enter z
      final = K.H.enter z′
