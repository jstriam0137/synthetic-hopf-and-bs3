{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read; skip)
import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps as Cell
import HopfInvariantOne.Geometry.ColoredJoinAttachmentPresentation as Pres

module Actual (ps : Colors) (s : ℕ) where
  K = Label ps s × Cell.boundary (Cell.pair s)
  D = Label ps s × Disk s
  wall : K → Stage (skeleton ps) s
  wall (l , b) = Cell.attach (Cell.attachment ps s l) b
  face : K → D
  face (l , b) = l , Cell.into (Cell.pair s) b
  module M = Pres.At wall face
  named : M.Data (Stage (skeleton ps) (suc s))
  M.Data.old named = step (skeleton ps) s
  M.Data.cell named (l , d) = read ps s l d
  M.Data.square named (l , b) = Cell.square (Cell.attachment ps s l) b
  geometric = M.realize named
  Universal = isEquiv geometric

empty-family : (s : ℕ) → Actual.Universal [] s
empty-family s = isoToIsEquiv e
  where
  e : Iso (Pushout (Actual.wall [] s) (Actual.face [] s)) (Stage (skeleton []) (suc s))
  Iso.fun e = Actual.geometric [] s
  Iso.inv e ()
  Iso.sec e ()
  Iso.ret e (inl ())
  Iso.ret e (inr ((() , _) , _))
  Iso.ret e (push ((() , _) , _) t)

private
  decode : (ps : Colors) → Stage (skeleton ps) 1 → Label ps 0
  decode [] ()
  decode (P ∷ ps) (inl x) = skip ps 0 (decode ps x)
  decode (P ∷ ps) (inr p) = S.inr tt , p
  decode (P ∷ []) (push (() , p) i)
  decode (P ∷ Q ∷ ps) (push (() , p) i)
  sec : (ps : Colors) (x : Stage (skeleton ps) 1) → read ps 0 (decode ps x) tt ≡ x
  sec [] ()
  sec (P ∷ ps) (inl x) = cong inl (sec ps x)
  sec (P ∷ ps) (inr p) = refl
  sec (P ∷ []) (push (() , p) i)
  sec (P ∷ Q ∷ ps) (push (() , p) i)
  ret : (ps : Colors) (l : Label ps 0) → decode ps (read ps 0 l tt) ≡ l
  ret [] (() , _)
  ret (P ∷ ps) (S.inl u , z) = cong (skip ps 0) (ret ps (u , z))
  ret (P ∷ ps) (S.inr tt , z) = refl

vertices : (ps : Colors) → Actual.Universal ps 0
vertices ps = isoToIsEquiv e
  where
  e : Iso (Pushout (Actual.wall ps 0) (Actual.face ps 0)) (Stage (skeleton ps) 1)
  Iso.fun e = Actual.geometric ps 0
  Iso.inv e x = inr (decode ps x , tt)
  Iso.sec e = sec ps
  Iso.ret e (inl x) = Empty.rec (zero-empty ps x)
  Iso.ret e (inr (l , tt)) = cong (λ m → inr (m , tt)) (ret ps l)
  Iso.ret e (push (l , ()) i)
