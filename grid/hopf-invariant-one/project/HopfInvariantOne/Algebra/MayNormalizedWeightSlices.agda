{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayNormalizedWeightSlices where

-- The genuine normalized associated graded is equivalent to the
-- actual normalized subgroup of exact May weight. Transporting its
-- differential gives precisely the top-weight part of the original
-- normalized Milnor differential, with all-arity square-zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorSelection as Selection
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayNormalizedFiltration as Filtered
import HopfInvariantOne.Algebra.MayNormalizedGraded as Graded
import HopfInvariantOne.Algebra.MayWeightSlices as Slices
import HopfInvariantOne.Algebra.SplitImageQuotient as Split

module Positive (p n : ℕ) where
  module F = Filtration.Construction n
  module Q = Slices.Positive p n
  module S = Selection.Normalized n
  module Exact = S.Subset Q.exact
  open Q public using (exact; exact-sound; exact-complete)

  Slice : AbGroup ℓ-zero
  Slice = Exact.Group

  projection : AbGroupHom (Filtered.Filtered (suc p) n) Slice
  projection = compGroupHom (Filtered.include (suc p) n) Exact.project

  section : AbGroupHom Slice (Filtered.Filtered (suc p) n)
  section .fst x = x .fst ,
    Q.B.HighEmbedding.restrict .fst (x .fst .fst , x .snd) .snd
  section .snd = makeIsGroupHom λ x y → kerGroup≡ (Filtered.discard (suc p) n) refl

  lowerProjection : AbGroupHom (Filtered.Filtered (suc p) n) (Filtered.Filtered p n)
  lowerProjection .fst x = S.select (F.within p) .fst (x .fst) ,
    F.S.complement-annihilates (F.within p) (x .fst .fst)
  lowerProjection .snd = makeIsGroupHom λ x y → kerGroup≡ (Filtered.discard p n)
    (IsGroupHom.pres· (S.select (F.within p) .snd) (x .fst) (y .fst))

  projection-section : (x : Slice .fst) → projection .fst (section .fst x) ≡ x
  projection-section = Exact.retract

  projection-lower-zero : (x : Filtered.Filtered p n .fst)
    → projection .fst (Graded.lowerInclusion (suc p) n .fst x)
      ≡ AbGroupStr.0g (Slice .snd)
  projection-lower-zero x = kerGroup≡ Exact.discard (kerGroup≡ (MN.Normalized.tests n)
    (cong fst (Q.Result.high-annihilates-low (Filtered.asFiltered p n .fst x))))

  decomposition : (x : Filtered.Filtered (suc p) n .fst)
    → Graded.lowerInclusion (suc p) n .fst (lowerProjection .fst x)
      ≡ AbGroupStr._-_ (Filtered.Filtered (suc p) n .snd)
          x (section .fst (projection .fst x))
  decomposition x = kerGroup≡ (Filtered.discard (suc p) n)
    (kerGroup≡ (MN.Normalized.tests n)
      (cong fst (Q.Result.decomposition (Filtered.asFiltered (suc p) n .fst x))))

  module Result = Split.Construction (Filtered.Filtered p n) (Filtered.Filtered (suc p) n) Slice
    (Graded.lowerInclusion (suc p) n) projection section (lowerProjection .fst)
    projection-lower-zero projection-section decomposition

  equivalence : AbGroupEquiv (Graded.Gr (suc p) n) Slice
  equivalence = Result.equivalence

  toSlice : AbGroupHom (Graded.Gr (suc p) n) Slice
  toSlice = Result.quotientProjectHom

  fromSlice : AbGroupHom Slice (Graded.Gr (suc p) n)
  fromSlice = Result.quotientSection

  to-from : (x : Slice .fst) → toSlice .fst (fromSlice .fst x) ≡ x
  to-from = Result.project-section

  from-to : (x : Graded.Gr (suc p) n .fst) → fromSlice .fst (toSlice .fst x) ≡ x
  from-to = Result.section-project

  monomialFiltered : (m : F.W.M.Monomial) → MN.Normalized n (F.P.monomial-value m)
    → F.W.weight m ≡ suc p → Filtered.Filtered (suc p) n .fst
  monomialFiltered m normal equal = (F.P.monomial-value m , funExt normal) ,
    F.monomial (suc p) m (≤-reflexive equal) .snd

  monomialClass : (m : F.W.M.Monomial) → MN.Normalized n (F.P.monomial-value m)
    → F.W.weight m ≡ suc p → Graded.Gr (suc p) n .fst
  monomialClass m normal equal = Graded.Quotient.class (suc p) n (monomialFiltered m normal equal)

  on-monomial : (m : F.W.M.Monomial) (normal : MN.Normalized n (F.P.monomial-value m))
    (equal : F.W.weight m ≡ suc p)
    → toSlice .fst (monomialClass m normal equal) .fst .fst ≡ F.P.monomial-value m
  on-monomial m normal equal = F.S.select-included exact m (exact-complete m equal)

  monomial-class-nonzero : (m : F.W.M.Monomial) (normal : MN.Normalized n (F.P.monomial-value m))
    (equal : F.W.weight m ≡ suc p)
    → monomialClass m normal equal ≡ Graded.Quotient.Qg.0g (suc p) n → ⊥
  monomial-class-nonzero m normal equal zero-class = Q.Coefficient.monomial-nonzero m
    (sym (on-monomial m normal equal)
      ∙ cong (λ x → toSlice .fst x .fst .fst) zero-class
      ∙ cong (λ x → x .fst .fst) (IsGroupHom.pres1 (toSlice .snd)))

module Zero (n : ℕ) where
  module G = AbGroupStr (Filtered.Filtered 0 n .snd)
  module Result = Split.Construction UnitAbGroup (Filtered.Filtered 0 n) (Filtered.Filtered 0 n)
    (Graded.lowerInclusion 0 n) idGroupHom idGroupHom
    (λ _ → AbGroupStr.0g (UnitAbGroup .snd))
    (λ _ → refl) (λ _ → refl) (λ x → sym (G.+InvR x))

  equivalence : AbGroupEquiv (Graded.Gr 0 n) (Filtered.Filtered 0 n)
  equivalence = Result.equivalence

module Differential (p : ℕ) where
  module E (n : ℕ) = Positive p n

  d : (n : ℕ) → AbGroupHom (E.Slice n) (E.Slice (suc n))
  d n = compGroupHom (compGroupHom (E.fromSlice n) (Graded.d (suc p) n)) (E.toSlice (suc n))

  d-squared : (n : ℕ) (x : E.Slice n .fst)
    → d (suc n) .fst (d n .fst x) ≡ AbGroupStr.0g (E.Slice (suc (suc n)) .snd)
  d-squared n x = cong (λ y → E.toSlice (suc (suc n)) .fst (Graded.d (suc p) (suc n) .fst y))
      (E.from-to (suc n) (Graded.d (suc p) n .fst (E.fromSlice n .fst x)))
    ∙ cong (E.toSlice (suc (suc n)) .fst) (Graded.d-squared (suc p) n (E.fromSlice n .fst x))
    ∙ IsGroupHom.pres1 (E.toSlice (suc (suc n)) .snd)

  d-underlying : (n : ℕ) (x : E.Slice n .fst)
    → d n .fst x .fst .fst
      ≡ E.F.S.select (suc n) (E.exact (suc n)) .fst (Full.d n .fst (x .fst .fst))
  d-underlying n x = refl
