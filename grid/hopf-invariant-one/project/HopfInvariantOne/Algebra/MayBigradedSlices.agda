{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedSlices where

-- Restrict the *actual* normalized May weight splitting to the actual
-- internal-degree kernel. Every diagonal weight selector commutes with
-- the degree-discard selector, including on arbitrary polynomial sums.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (not)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayNormalizedFiltration as NF
import HopfInvariantOne.Algebra.MayNormalizedWeightSlices as Old
import HopfInvariantOne.Algebra.PolynomialDiagonal as Diagonal
import HopfInvariantOne.Algebra.SplitImageQuotient as Split

module Positive (d p q : ℕ) where
  module A = May.InDegree.Associated d
  module F = May.InDegree.Filtration d
  module G = Internal.At q
  module Q = Old.Positive p q
  module D = Diagonal.Construction Q.F.W.Variable

  stage-ext : ∀ {k} {x y : F.Filtered k q .fst} → x .fst .fst .fst ≡ y .fst .fst .fst → x ≡ y
  stage-ext {k} s = kerGroup≡ (F.discard k q) (kerGroup≡ (BG.discard d q) (kerGroup≡ (MN.Normalized.tests q) s))

  forget : (k : ℕ) → AbGroupHom (F.Filtered k q) (NF.Filtered k q)
  forget k .fst x = x .fst .fst , x .snd
  forget k .snd = makeIsGroupHom λ x y → kerGroup≡ (NF.discard k q) refl

  raw : AbGroupHom Q.Slice (Full.A q)
  raw = compGroupHom Q.Exact.inclusion (MN.include q)

  discard : AbGroupHom Q.Slice (Full.A q)
  discard = compGroupHom raw (G.G.Level.discard d)

  Slice : AbGroup ℓ-zero
  Slice = Group→AbGroup (kerGroup discard)
    (λ x y → kerGroup≡ discard (AbGroupStr.+Comm (Q.Slice .snd) _ _))

  slice-ext : ∀ {x y : Slice .fst} → x .fst .fst .fst ≡ y .fst .fst .fst → x ≡ y
  slice-ext equal = kerGroup≡ discard (kerGroup≡ Q.Exact.discard (kerGroup≡ (MN.Normalized.tests q) equal))

  selected-homogeneous : ∀ keep (x : G.G.Homogeneous d .fst)
    → G.G.Level.discard d .fst (Q.F.S.select keep .fst (x .fst)) ≡ Q.F.R.0r
  selected-homogeneous keep x = D.select-commutes (λ m → not (G.G.in-degree d m)) keep (x .fst)
    ∙ cong (Q.F.S.select keep .fst) (x .snd) ∙ IsGroupHom.pres1 (Q.F.S.select keep .snd)

  projection : AbGroupHom (F.Filtered (suc p) q) Slice
  projection .fst x = Q.projection .fst (forget (suc p) .fst x) ,
    selected-homogeneous Q.exact (BG.asHomogeneous d q .fst (x .fst))
  projection .snd = makeIsGroupHom λ x y → kerGroup≡ discard
    (cong (Q.projection .fst) (IsGroupHom.pres· (forget (suc p) .snd) x y)
      ∙ IsGroupHom.pres· (Q.projection .snd) _ _)

  section : AbGroupHom Slice (F.Filtered (suc p) q)
  section .fst x = (x .fst .fst , x .snd) , Q.section .fst (x .fst) .snd
  section .snd = makeIsGroupHom λ x y → stage-ext refl

  lower : (x : F.Filtered (suc p) q .fst) → F.Filtered p q .fst
  lower x = (old .fst , selected-homogeneous (Q.F.within p) (BG.asHomogeneous d q .fst (x .fst))) , old .snd
    where old = Q.lowerProjection .fst (forget (suc p) .fst x)

  annihilates : (x : F.Filtered p q .fst) → projection .fst (A.lowerInclusion (suc p) q .fst x)
    ≡ AbGroupStr.0g (Slice .snd)
  annihilates x = slice-ext (cong (λ v → v .fst .fst) (Q.projection-lower-zero (forget p .fst x)))

  projection-section : (x : Slice .fst) → projection .fst (section .fst x) ≡ x
  projection-section x = slice-ext (cong (λ v → v .fst .fst) (Q.projection-section (x .fst)))

  decomposition : (x : F.Filtered (suc p) q .fst) → A.lowerInclusion (suc p) q .fst (lower x)
    ≡ AbGroupStr._-_ (F.Filtered (suc p) q .snd) x (section .fst (projection .fst x))
  decomposition x = stage-ext (cong (λ v → v .fst .fst) (Q.decomposition (forget (suc p) .fst x)))

  module Result = Split.Construction (F.Filtered p q) (F.Filtered (suc p) q) Slice
    (A.lowerInclusion (suc p) q) projection section lower annihilates projection-section decomposition

  equivalence : AbGroupEquiv (A.Gr (suc p) q) Slice
  equivalence = Result.equivalence
