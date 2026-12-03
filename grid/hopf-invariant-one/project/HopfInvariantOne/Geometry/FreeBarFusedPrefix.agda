{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarFusedPrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationBarChains as Ch
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as P

module At (range : G.Cutoffs) (a b : ℕ) (α : BasisWord (suc a)) (β : BasisWord (suc b)) (t : ℕ) where
  u = suc b + t
  v = suc a + u
  private
    module A = P.At.Prefix range a α using (module In)
    module B = P.At.Prefix range b β using (module In)
    module S (n d : ℕ) = G.In.At range n d using (Bar)
  double-prefix : (s : ℕ) → AbGroupHom (S.Bar s t) (S.Bar (suc (suc s)) v)
  double-prefix s = compGroupHom (B.In.prefix s t) (A.In.prefix (suc s) u)
  fused : (s : ℕ) → AbGroupHom (S.Bar s t) (S.Bar (suc s) v)
  fused s = compGroupHom (double-prefix s) (Ch.At.face range (suc s) v F.zero)

