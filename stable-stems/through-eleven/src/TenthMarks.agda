{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthMarks where

-- The two marks and the homomorphism they define exist independently
-- of the size of the tenth stem or the nonvanishing of either mark.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import CyclicTests using (module Six)
open import TenthSuspensions using (A)
import MuProduct as M
import MuClassification as Moore
import NineClassification as Nine
import MooreToda
import SpectrumCharts as Spectrum
import TenthCriterion as C
import MarkedNullHopf as H
import BetaOne as B

μη β₁ : fst (A 12)
μη = H.Eta.value
β₁ = fst H.Beta.β₁

abstract
  two : pos 2 ℤ[ A 12 ]· μη ≡ 1π' 22
  two = T.rec (GroupStr.is-set (snd (A 12)) _ _) (λ c →
    cong (pos 2 ℤ[ A 12 ]·_) (H.Eta.computes c) ∙ M.twice (Nine.μ c)) Moore.exists

  three : pos 3 ℤ[ A 12 ]· β₁ ≡ 1π' 22
  three = H.Beta.annihilated

  singleton : isContr B.Candidate
  singleton = H.Beta.β₁ , H.Beta.unique H.Beta.β₁

  from-eleven : ¬ (M.μη² ≡ 1π' 24) → ¬ (μη ≡ 1π' 22)
  from-eleven nz p = T.rec isProp⊥ (λ c →
    M.detection nz (Nine.μ c) (MooreToda.contains c) (sym (H.Eta.computes c) ∙ p)) Moore.exists

  exclude : ¬ (β₁ ≡ 1π' 22) → C.DetectBeta
  exclude nz m = nz (cong fst (snd singleton (1π' 22 , m)))

  detect : C.DetectBeta → ¬ (β₁ ≡ 1π' 22)
  detect nz p = nz (subst B.Bracket.Member p (snd H.Beta.β₁))

module Pair = Six (A 12) (π'-comm 20 {A = S₊∙ 12}) μη β₁ two three
open Pair public using (hom; period; at-one; at-three; at-four)

stable : (k : ℕ) → GroupHom (ℤGroup/ 6) (Stem.G 10 k)
stable k = compGroupHom hom (GroupEquiv→GroupHom (Stem.stabilize 10 k))

spectrum : (k : ℕ) → GroupHom (ℤGroup/ 6) (Spectrum.G 10 k)
spectrum k = compGroupHom hom (GroupEquiv→GroupHom (Spectrum.from-base 10 k))

module Detected (x : ¬ (μη ≡ 1π' 22)) (y : ¬ (β₁ ≡ 1π' 22)) where
  open Pair.Detected x y public using (mono; chart)

  module Bounded (small : C.Upper) where
    stable-chart : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Stem.G 10 k)
    stable-chart k = compGroupEquiv (chart small) (Stem.stabilize 10 k)

    spectrum-chart : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Spectrum.G 10 k)
    spectrum-chart k = compGroupEquiv (chart small) (Spectrum.from-base 10 k)
