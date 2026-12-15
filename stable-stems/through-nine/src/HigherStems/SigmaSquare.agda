{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.SigmaSquare where

-- A closed marked class in stem 14, built from the same BS³-induced
-- octonionic projection used by MarkedSeventh. The proof of 2σ² = 0
-- uses only the join interchange and the existing stable range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import JoinCompositionClass using (mark-path)
import BS3OctonionicProjection as Hopf
import StemSeven.EtaPre as Pre
import HigherStems.SquareFromSeven as Square

module R = Square.R

-- This is definitionally the representative exported by
-- StableStems.SeventhRange.projection. Keep its exact defining formula
-- here so constructing the square does not import the full order-240
-- calculation a second time.
module Seven where
  module Range = Stem 7
  projection : (k : ℕ) → Range.Representative k
  projection = Range.suspend (suspMap 14 Hopf.projection)

private
  f : S₊ 16 → S₊ 9
  f = suspFun (fst Hopf.projection)
  module Construction = Square.For f

-- The two factors of σ² are the literal eighth and fifteenth
-- suspensions of h : S¹⁵ → S⁸, giving a map S³⁰ → S¹⁶.
open Construction public
  using (value; three-suspensions; representative; class; stabilizes; twice)
  renaming (square to σ²; twice-square to twice-σ²)

private
  raw : (k : ℕ) → S₊ (suc (Seven.Range.index k)) → S₊ (Seven.Range.dimension k)
  raw zero = f
  raw (suc k) = suspFun (raw k)

  abstract
    ordinary : (k : ℕ) → fst (Seven.projection k) ≡ raw k
    ordinary zero = sym (cong fst (Pre.With.to-normal Hopf.projection))
    ordinary (suc k) = sym (cong fst (Pre.With.to-normal (Seven.projection k)))
      ∙ cong suspFun (ordinary k)

abstract
  -- Track the actual seventh-stem representatives, rather than
  -- selecting an unspecified order-two element in the target.
  marked-product : ST.∣ Seven.projection 7 ∘∙ Seven.projection 14 ∣₂ ≡ value
  marked-product = mark-path 28 13
    (Seven.projection 7 ∘∙ Seven.projection 14) σ²
    (λ i x → ordinary 7 i (ordinary 14 i x))

  -- The next stage is the literal composite needed for a bracket in
  -- stem 15 based on S¹⁷. Its two factors represent σ, with no
  -- orientation or representative choices left over.
  marked-product-one : ST.∣ Seven.projection 8 ∘∙ Seven.projection 15 ∣₂ ≡ class 1
  marked-product-one = mark-path 29 14
    (Seven.projection 8 ∘∙ Seven.projection 15) (representative 1)
    ((λ i x → ordinary 8 i (ordinary 15 i x))
      ∙ sym (suspFunComp (raw 7) (raw 14))
      ∙ cong fst (Pre.With.to-normal σ²))

  twice-marked-composite : pos 2 ℤ[ R.G 1 ]·
    ST.∣ Seven.projection 8 ∘∙ Seven.projection 15 ∣₂ ≡ GroupStr.1g (snd (R.G 1))
  twice-marked-composite = cong (pos 2 ℤ[ R.G 1 ]·_) marked-product-one ∙ twice 1
