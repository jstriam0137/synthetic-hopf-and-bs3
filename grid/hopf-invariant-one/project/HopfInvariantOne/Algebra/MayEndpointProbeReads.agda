{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayEndpointProbeReads where

-- The endpoint probes are additive maps on the actual May E₁ group.
-- On every ordered basis representative their value is the literal
-- probe test on its endpoint word, independent of its order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.AtomicEndpointProbeCounts as N
import HopfInvariantOne.Algebra.ScalarBasisRead as L

module Construction (d p n : ℕ) (projection : E.Arrow → Maybe E.Arrow) (probe : P.Four) where
  private
    module W = N.Construction d projection
    module T = O.Construction d p n
    e = Tri.Construction.equivalence d p n
    module R = L.Construction (Tri.Construction.Index d p n) (λ i → W.value probe (i .fst))
  read : AbGroupHom (May.InDegree.Associated.FirstPagePositive d (suc p) n) AC.Scalars
  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) R.read
  abstract
    on-ordered : (z : T.Checked) → read .fst (T.class z) ≡ W.U.apply probe (X.extract (suc n) (W.Box.expand (suc n) (z .fst)))
    on-ordered z = cong (read .fst) (sym (T.on-ordered z)) ∙ cong (R.read .fst) (retEq (e .fst) _)
      ∙ R.on-basis (T.numeric z) ∙ W.value-word (suc n) probe (z .fst)
