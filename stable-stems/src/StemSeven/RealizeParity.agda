{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RealizeParity where

-- This is a classification of which *stable classes* have a
-- spherical representative. The witnesses use the Hopf construction.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Client using (K; Projection; SphereFibre; AtOne; stabilize; bridge; χ)
open import StemSeven.FamilyRunUnit using (multiply)
open import StemSeven.FamilyRunFibre using (sphere)
open import StemSeven.FamilyRunCore
open import StemSeven.JoinOrientation using (orient)
open import StemSeven.RealizeClass public using (OddParity; Realized; Spherical; necessary; hit)
open import StemSeven.RealizeOdd using (odd)
import StemSeven.Parity as P

parity : GroupHom K P.M
parity = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv bridge)) χ

abstract
  spherical : (v : fst K) → Realized v → Spherical v
  spherical v = T.map λ { (m , u , p) → hopf orient m , sphere orient m u , p }

  scale : (v : fst K) → OddParity v → (n : ℕ) →
    pos n ℤ[ P.M ]· fone ≡ fone → OddParity (pos n ℤ[ K ]· v)
  scale v a n b = homPresℤ· parity v (pos n) ∙ cong (pos n ℤ[ P.M ]·_) a ∙ b

module On (h : Projection) (s : SphereFibre h) where
  private
    w = multiply h s
  abstract
    represent : (v : fst K) → OddParity v → Realized v
    represent = hit (fst w) (snd w) (sphere orient (fst w) (snd w))

    iff : (v : fst K) → Spherical v ≃ OddParity v
    iff v = propBiimpl→Equiv T.squash₁ (P.MM.is-set _ _)
      (necessary v) (λ p → spherical v (represent v p))

    generators : (v : fst K) → AtOne K v → Realized v
    generators v a = represent v (odd h s v a)

