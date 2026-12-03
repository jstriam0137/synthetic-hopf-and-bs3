{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix where

-- The rows are actual additive cohomology operations on K(F2,n).
-- On every limited admissible word the projective pullback matrix is
-- triangular with ones on the diagonal under the computed height keys.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<-trans)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Vec.Base using (replicate)
import Cubical.Data.List.Base as List
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex; smaller; later)
import HopfInvariantOne.Algebra.ProjectiveLeadingWordParity as Parity
import HopfInvariantOne.Algebra.ProjectiveLeadingWordSupport as Leading
import HopfInvariantOne.Algebra.ProjectiveLeadingWordRecovery as Recover
import HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan as Plan
import HopfInvariantOne.Geometry.ProjectiveDyadicCoordinate as Coordinate
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as Product
import HopfInvariantOne.Geometry.ProjectiveVectorInput as Input
import HopfInvariantOne.Geometry.ProjectiveLeadingWordRead as Word
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Universal
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP

private
  strict-trans : ∀ {n} {xs ys zs : Heights n} → Lex xs ys → Lex ys zs → Lex xs zs
  strict-trans (smaller a) (smaller b) = smaller (<-trans a b)
  strict-trans (smaller a) (later _) = smaller a
  strict-trans (later _) (smaller b) = smaller b
  strict-trans (later a) (later b) = later (strict-trans a b)

module At (r : ℕ) where
  n = suc r
  module I = Input.At r using (X; class; reads)
  X = I.X
  Label = W.Limited n
  key : Label → Heights n
  key (w , ad , fits) = Leading.leading-word n w ad fits .fst
  injective : ∀ v w → key v ≡ key w → v ≡ w
  injective (v , av , ev) (w , aw , ew) eq = W.limited-ext (Recover.recover av aw
    (Plan.admissible n v av ev .snd .fst) (Plan.admissible n w aw ew .snd .fst) eq)
  module K (v : Label) = Coordinate.At r (key v) using (ρ; same; other)
  module A = Word.At X (X → RP.X) (λ f → f) using (reader; module On)
  module V = A.On (Product.axes r) using (value; leading; above)
  module R = Universal.At X using (reader; module Test; module Q)
  module T = R.Test n using (module U; coordinates; read-word)
  raw : (v : Label) → _
  raw v = T.coordinates I.class (K.ρ v)
  entry : Label → Label → Cubical.Data.Bool.Bool
  entry v w = raw v (T.U.generator (w .fst) .fst) .fst (T.U.generator (w .fst) .snd)
  private
    readers : ∀ (ρ : R.Q.Coordinates) w → R.reader ρ w ≡ A.reader ρ w
    readers ρ List.[] = refl
    readers ρ (a List.∷ w) = readers (R.Q.square ρ a) w
    computes : (v w : Label) → entry v w ≡ V.value (A.reader (K.ρ v) (w .fst)) (replicate 0)
    computes v (w , ad , fits) = T.read-word I.class (K.ρ v) w ad fits
      ∙ cong (λ ρ → ρ n .fst I.class) (readers (K.ρ v) w) ∙ I.reads (A.reader (K.ρ v) w)
  diagonal : ∀ v → entry v v ≡ true
  diagonal v = computes v v ∙ V.leading (K.ρ v) (v .fst) (v .snd .fst) (v .snd .snd) (K.same v)
    (λ ys strict → K.other v ys (Parity.strict-different strict))
  above : ∀ v w → Lex (key w) (key v) → entry v w ≡ false
  above v w order = computes v w ∙ V.above (K.ρ v) (w .fst) (w .snd .fst) (w .snd .snd)
    (K.other v (key w) (Parity.strict-different order))
    (λ ys strict → K.other v ys (Parity.strict-different (strict-trans strict order)))
