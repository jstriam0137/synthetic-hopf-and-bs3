{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CellCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P

collapse : {A B : Type₀} {u : A → B} → P.cofib u → Susp A
collapse (P.inl tt) = north
collapse (P.inr b) = south
collapse (P.push a i) = merid a i
