{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreBottomChart where

-- The bottom cell is the marked generator of the first nonzero
-- homotopy group of a cyclic Moore space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent)
import MooreCyclic
import IntegralQuotient

module At (m k : ℕ) (r : 2 + m + 1 ≤ (3 + m + (2 + m))) (s : 3 + m + 1 ≤ (3 + m + (2 + m)))
  (u : 1 ≤ ((1 + m + (2 + m)) ∸ m)) (v : 1 ≤ ((1 + m + (2 + m)) ∸ suc m)) where
  module A = MooreCyclic.Model (suc m) (2 + k)
  module B = A.At m r s u v
  open B using (F; G; H; b)
  private
    a = S.∣ idfun∙ A.A ∣₂
    abstract
      vanishing : Exponent 1 H
      vanishing x = isContr→isProp (connected-pi'-contractible {A = A.A} (1 + m)
        (subst (λ n → isConnected n (typ A.A)) (+-comm 2 (2 + m)) (sphereConnected (3 + m)))) _ _

    module C = IntegralQuotient.At {F} {G} k a (πₙ'Sⁿ-gen-by-idfun (2 + m))
      (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (2 + m))) (πₙ'Sⁿ≅ℤ-idfun∙ (2 + m)) b
      (B.cover 1 (inverse (2 + k) 1 1 0 refl) vanishing) (B.kill a) B.kernel

  chart : GroupEquiv (ℤGroup/ (2 + k)) G
  chart = C.chart

  marked : fst (fst chart) fone ≡ fst b a
  marked = C.marked

  period : Exponent (2 + k) G
  period = Chart.period (suc k) _ chart
