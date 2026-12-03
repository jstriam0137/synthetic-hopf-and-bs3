{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberPushoutConeFaces where

-- The cone-face computations live beside the public equivalence so
-- their squares use its specified vertex homotopies by definition.
import HopfInvariantOne.Geometry.CofiberPushoutMap as Raw
module Construction = Raw.Construction
