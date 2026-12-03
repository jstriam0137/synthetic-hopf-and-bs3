{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveWordBlockExchange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec as V
import Cubical.Data.List as L
open import Cubical.Algebra.CommRing
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Clock
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorWordTestSubstitution as Maps
import HopfInvariantOne.Algebra.MilnorWordVariableNaturality as Natural
import HopfInvariantOne.Algebra.ChronologicalBlockExchange as Switch
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Face
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Cup
import HopfInvariantOne.Geometry.MilnorSeparatedPolynomialTests as Ordered
import HopfInvariantOne.Geometry.OrderedOperationWordCoface as Compose

module At (p q : ℕ) where
  module S = Switch.At p q
  module A = Face.At (p + q)
  module B = Face.At (q + p)
  module H = S.Action.Ring
  module N = Natural.At S.forward H.hom H.monomial
  module MapsTo {n : ℕ} (blocks : A.Blocks n) (moved : B.Blocks n)
    (agrees : ∀ i → moved i ≡ L.map S.forward (blocks i)) where
    private
      preserves : ∀ z → B.Test.hom moved .fst z ≡ H.hom .fst (A.Test.hom blocks .fst z)
      preserves = Maps.Agreement.agrees (B.Test.hom moved) (H.hom ∘cr A.Test.hom blocks)
        (λ c → cong (λ v → DS.base {AGP = λ _ → Scalars .snd} v c) (sym S.unit))
        (λ { (i , k) → cong (λ w → B.W.wordValue w _) (agrees i) ∙ sym (N.word (blocks i) _) })
    coefficient : ∀ v u z → A.Read.reader (v V.++ u) blocks .fst z ≡ B.Read.reader (u V.++ v) moved .fst z
    coefficient v u z = sym (S.Action.coefficient (v V.++ u) (A.Test.hom blocks .fst z))
      ∙ cong (λ grade → Vars.At.coeff (q + p) grade .fst (H.hom .fst (A.Test.hom blocks .fst z))) (Switch.swap-join v u)
      ∙ cong (Vars.At.coeff (q + p) (u V.++ v) .fst) (sym (preserves z))
  module X = Cup.At.Product p q 1 1 (Compose.clock p) (Compose.clock q)
  module Y = Ordered.At q p
  private
    first : (w : L.List (Vars.Grade p)) → L.map S.forward (L.map S.S₁.left w) ≡ L.map S.S₂.right w
    first L.[] = refl
    first (t L.∷ w) = cong₂ L._∷_ (Switch.swap-join t (V.replicate {n = q} 0)) (first w)
    second : (w : L.List (Vars.Grade q)) → L.map S.forward (L.map S.S₁.right w) ≡ L.map S.S₂.left w
    second L.[] = refl
    second (t L.∷ w) = cong₂ L._∷_ (Switch.swap-join (V.replicate {n = p} 0) t) (second w)
    slots : ∀ (i : F.Fin 2) → Y.words i ≡ L.map S.forward (X.blocks i)
    slots F.zero = sym (first (Clock.clock p))
    slots F.one = sym (second (Clock.clock q))
    module M = MapsTo X.blocks Y.words slots
  -- A literal standard two-word tester on the coproduct of an
  -- arbitrary one-slot polynomial reads the chronological composite.
  merge : ∀ v u (z : Full.C 1 .fst) → A.Read.reader (v V.++ u) X.blocks .fst (Full.face 1 F.one .fst z) ≡
    B.Read.reader (u V.++ v) (Compose.clock (q + p)) .fst z
  merge v u z = M.coefficient v u (Full.face 1 F.one .fst z) ∙ Compose.Ordered.coface q p u v z
