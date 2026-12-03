{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupClassBasis where

-- The sole cohomology input is the polynomial basis of ONE preceding
-- Eilenberg–Mac Lane space, through the stated internal cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomEquiv)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Geometry.FiniteWeightedCupColumns as Column

module At (Y M : Type₀) (finite : isFinOrd M) (wt : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (wt m)) where
  module C = Column.At Y M finite wt rep using (Slice; Basis; unit-class; Coeff; module Entry)
  module With (given : (m : M) → coHom (wt m) ℤ/2 Y) (real : (m : M) → ST.∣ rep m ∣₂ ≡ given m)
    (normal : (m : M) → C.Entry.C.Normal (wt m) (rep m)) (D : ℕ) where
    V : ℕ → AbGroup ℓ-zero
    V t = ΠAbGroup {X = C.Slice t} (λ _ → Scalars)
    value : (t : ℕ) → C.Slice t → coHom t ℤ/2 Y
    value t (m , e) = subst (λ j → coHom j ℤ/2 Y) e (given m)
    record Previous : Type₀ where
      field
        chart : (t : ℕ) → t ≤ D → AbGroupEquiv (coHomGr t ℤ/2 Y) (V t)
        selected : (t : ℕ) (le : t ≤ D) (i : C.Slice t) → chart t le .fst .fst (value t i) i ≡ true
        missing : (t : ℕ) (le : t ≤ D) (i j : C.Slice t) → ¬ (i .fst ≡ j .fst) → chart t le .fst .fst (value t i) j ≡ false
    module From (prior : Previous) where
      module Old = Previous prior
      private
        scalar : (t : ℕ) → AbGroupEquiv (V t) (C.Coeff t)
        scalar t .fst = equivΠCod (λ _ → invEquiv (Bits.binary .fst))
        scalar t .snd = makeIsGroupHom λ f g → funExt λ i → IsGroupHom.pres· (invGroupEquiv Bits.binary .snd) (f i) (g i)
        realizes : (t : ℕ) (i : C.Slice t) → C.unit-class i ≡ value t i
        realizes t (m , e) = cong (subst (λ j → coHom j ℤ/2 Y) e) (real m)
      single : C.Basis D
      C.Basis.normalized single = normal
      C.Basis.chart single t le = compGroupEquiv (Old.chart t le) (scalar t)
      C.Basis.diagonal single t le i = cong (invEq (Bits.binary .fst))
        (cong (λ a → Old.chart t le .fst .fst a i) (realizes t i) ∙ Old.selected t le i)
      C.Basis.elsewhere single t le i j ne = cong (invEq (Bits.binary .fst))
        (cong (λ a → Old.chart t le .fst .fst a j) (realizes t i) ∙ Old.missing t le i j ne)
