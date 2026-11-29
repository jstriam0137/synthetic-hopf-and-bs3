{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.RigidOrbit where

-- A finite free transitive orbit contracts its actual torsor-associated
-- total.  The path equivalence keeps the entire transport equation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.TorsorFundamentalGroup as F

private
  module Read = F.Reader R.rotation-group using (turn-equiv)

module Contract (M : C.Base → Type₀) (m0 : M C.origin) (V : Type₀)
  (coordinates : M C.origin ≃ V) (orbit : R.Rotation ≃ V)
  (monodromy : (r : R.Rotation)
    → coordinates .fst (subst M (C.T.turn r) m0) ≡ orbit .fst r) where
  Total : Type₁
  Total = Σ C.Base M
  center : Total
  center = C.origin , m0
  paths : (m : M C.origin)
    → (center ≡ (C.origin , m)) ≃ fiber (orbit .fst) (coordinates .fst m)
  paths m = compEquiv
    {A = center ≡ (C.origin , m)}
    {B = Σ[ p ∈ C.origin ≡ C.origin ] subst M p m0 ≡ m}
    {C = fiber (orbit .fst) (coordinates .fst m)}
    (invEquiv (ΣPathTransport≃PathΣ {B = M} center (C.origin , m)))
    (compEquiv
      {A = Σ[ p ∈ C.origin ≡ C.origin ] subst M p m0 ≡ m}
      {B = Σ[ r ∈ R.Rotation ] subst M (C.T.turn r) m0 ≡ m}
      {C = fiber (orbit .fst) (coordinates .fst m)}
      (invEquiv (Σ-cong-equiv-fst {B = λ p → subst M p m0 ≡ m} Read.turn-equiv))
      (Σ-cong-equiv-snd {A = R.Rotation}
        {B = λ r → subst M (C.T.turn r) m0 ≡ m}
        {B' = λ r → orbit .fst r ≡ coordinates .fst m} λ r → compEquiv
        (congEquiv {x = subst M (C.T.turn r) m0} {y = m} coordinates)
        (compPathlEquiv (sym (monodromy r)))))
  abstract
    at-origin : (m : M C.origin) → isContr (center ≡ (C.origin , m))
    at-origin m = isOfHLevelRespectEquiv 0 (invEquiv (paths m))
      (orbit .snd .equiv-proof (coordinates .fst m))
    all-paths : (U : C.Base) (m : M U) → isContr (center ≡ (U , m))
    all-paths U = PT.rec (isPropΠ λ _ → isPropIsContr)
      (λ p → subst (λ U → (m : M U) → isContr (center ≡ (U , m))) p at-origin)
      (C.T.path-from-origin U)
  contraction : isContr Total
  contraction .fst = center
  contraction .snd (U , m) = all-paths U m .fst
