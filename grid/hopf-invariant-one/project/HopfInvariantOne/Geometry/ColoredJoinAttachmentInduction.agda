{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps as Cell
import HopfInvariantOne.Geometry.ColoredJoinAttachmentBase as Base
import HopfInvariantOne.Geometry.ColoredJoinAttachmentUpdate as Step

module Successor (P : Type₀) (ps : Colors) (s : ℕ) where
  private
    module L = Base.Actual ps s
    module H = Base.Actual ps (suc s)
    module W = Base.Actual (P ∷ ps) (suc s)
    module Q = Step.At {T = Label ps s}
      (λ _ → Cell.boundary (Cell.pair s)) (λ _ → Disk s)
      (λ l → Cell.attach (Cell.attachment ps s l)) (λ _ → Cell.into (Cell.pair s)) H.face P
    module M = Q.Layer (Stage (skeleton ps) (suc s)) L.named H.wall
    module N = M.Next (Stage (skeleton ps) (suc (suc s))) H.named

    Old = Pushout W.wall W.face
    Reindexed = Pushout N.wall N.enter
    pack : Old → Reindexed
    pack (inl x) = inl x
    pack (inr ((Sum.inl t , z) , d)) = inr (Sum.inl ((t , z) , d))
    pack (inr ((Sum.inr t , z , p) , d)) = inr (Sum.inr ((t , z) , p , d))
    pack (push ((Sum.inl t , z) , b) j) = push (Sum.inl ((t , z) , b)) j
    pack (push ((Sum.inr t , z , p) , (inl d)) j) = push (Sum.inr ((t , z) , p , (inl d))) j
    pack (push ((Sum.inr t , z , p) , (inr (inl b))) j) = push (Sum.inr ((t , z) , p , (inr (inl b)))) j
    pack (push ((Sum.inr t , z , p) , (inr (inr tt))) j) = push (Sum.inr ((t , z) , p , (inr (inr tt)))) j
    pack (push ((Sum.inr t , z , p) , (inr (push b i))) j) = push (Sum.inr ((t , z) , p , (inr (push b i)))) j
    pack (push ((Sum.inr t , z , p) , (push b i)) j) = push (Sum.inr ((t , z) , p , (push b i))) j

    unpack : Reindexed → Old
    unpack (inl x) = inl x
    unpack (inr (Sum.inl ((t , z) , d))) = inr ((Sum.inl t , z) , d)
    unpack (inr (Sum.inr ((t , z) , p , d))) = inr ((Sum.inr t , z , p) , d)
    unpack (push (Sum.inl ((t , z) , b)) j) = push ((Sum.inl t , z) , b) j
    unpack (push (Sum.inr ((t , z) , p , (inl d))) j) = push ((Sum.inr t , z , p) , (inl d)) j
    unpack (push (Sum.inr ((t , z) , p , (inr (inl b)))) j) = push ((Sum.inr t , z , p) , (inr (inl b))) j
    unpack (push (Sum.inr ((t , z) , p , (inr (inr tt)))) j) = push ((Sum.inr t , z , p) , (inr (inr tt))) j
    unpack (push (Sum.inr ((t , z) , p , (inr (push b i)))) j) = push ((Sum.inr t , z , p) , (inr (push b i))) j
    unpack (push (Sum.inr ((t , z) , p , (push b i))) j) = push ((Sum.inr t , z , p) , (push b i)) j

    indexing : Iso Old Reindexed
    Iso.fun indexing = pack
    Iso.inv indexing = unpack
    Iso.sec indexing (inl x) = refl
    Iso.sec indexing (inr (Sum.inl ((t , z) , d))) = refl
    Iso.sec indexing (inr (Sum.inr ((t , z) , p , d))) = refl
    Iso.sec indexing (push (Sum.inl ((t , z) , b)) j) = refl
    Iso.sec indexing (push (Sum.inr ((t , z) , p , (inl d))) j) = refl
    Iso.sec indexing (push (Sum.inr ((t , z) , p , (inr (inl b)))) j) = refl
    Iso.sec indexing (push (Sum.inr ((t , z) , p , (inr (inr tt)))) j) = refl
    Iso.sec indexing (push (Sum.inr ((t , z) , p , (inr (push b i)))) j) = refl
    Iso.sec indexing (push (Sum.inr ((t , z) , p , (push b i))) j) = refl
    Iso.ret indexing (inl x) = refl
    Iso.ret indexing (inr ((Sum.inl t , z) , d)) = refl
    Iso.ret indexing (inr ((Sum.inr t , z , p) , d)) = refl
    Iso.ret indexing (push ((Sum.inl t , z) , b) j) = refl
    Iso.ret indexing (push ((Sum.inr t , z , p) , (inl d)) j) = refl
    Iso.ret indexing (push ((Sum.inr t , z , p) , (inr (inl b))) j) = refl
    Iso.ret indexing (push ((Sum.inr t , z , p) , (inr (inr tt))) j) = refl
    Iso.ret indexing (push ((Sum.inr t , z , p) , (inr (push b i))) j) = refl
    Iso.ret indexing (push ((Sum.inr t , z , p) , (push b i)) j) = refl

    agrees : (x : Old) → N.present (pack x) ≡ W.geometric x
    agrees (inl (inl a)) = refl
    agrees (inl (inr p)) = refl
    agrees (inl (push (a , p) i)) = refl
    agrees (inr ((Sum.inl u , z) , d)) = refl
    agrees (inr ((Sum.inr u , z , p) , inl d)) = refl
    agrees (inr ((Sum.inr u , z , p) , inr tt)) = refl
    agrees (inr ((Sum.inr u , z , p) , push d i)) = refl
    agrees (push ((Sum.inl u , z) , b) j) = refl
    agrees (push ((Sum.inr t , z , p) , (inl d)) j) = refl
    agrees (push ((Sum.inr t , z , p) , (inr (inl b))) j) = refl
    agrees (push ((Sum.inr t , z , p) , (inr (inr tt))) j) = refl
    agrees (push ((Sum.inr t , z , p) , (inr (push b i))) j) = refl
    agrees (push ((Sum.inr t , z , p) , (push b i)) j) = refl

  update : L.Universal → H.Universal → W.Universal
  update low high = subst isEquiv (funExt agrees)
    (compEquiv (isoToEquiv indexing)
      (N.present , Q.update _ L.named low H.wall _ H.named high) .snd)

universal : (ps : Colors) (s : ℕ) → Base.Actual.Universal ps s
universal [] s = Base.empty-family s
universal (P ∷ ps) zero = Base.vertices (P ∷ ps)
universal (P ∷ ps) (suc s) = Successor.update P ps s (universal ps s) (universal ps (suc s))
