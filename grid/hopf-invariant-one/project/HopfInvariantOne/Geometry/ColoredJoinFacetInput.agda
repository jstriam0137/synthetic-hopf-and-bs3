{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinFacetInput where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as Fin
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (pair; boundary)
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O

entry : (U : Type₀) (s : ℕ) (Z : Pointed₀) (h : U → typ (Loops s Z))
  (i : Fin.Fin (suc (suc s))) → plus (U × boundary (pair (suc s))) →∙ Z
entry U s Z h i .fst (real (x , a)) = I.evaluate s i Z (h x) (O.orientation s i .fst a)
entry U s Z h i .fst (extra tt) = pt Z
entry U s Z h i .snd = refl
