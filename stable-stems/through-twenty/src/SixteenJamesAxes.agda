{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenJamesAxes where

-- The two complements of b in π₁₂(S³) differ by b. Since bσ₁₂
-- vanishes, either complement gives the same second James axis.
-- An equivalence with both axes marked is unique.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import NineDetector using (Choice; module Complements)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import MuClassification using (C₂; SplitCharts; Candidate; exists; with-representative; module Candidate; module Charts)
open import JamesTest using (James; Agreement)
open import JamesMuInput using (choice)
open import JamesMuPoint using (m)
open import SixteenMuSigma using (G)
open import SixteenJamesKernel using (Bound; u)
open import SixteenThirdBinary using (module Bit)
open import KleinKernel using (Klein)
open import EpsilonSigma using (bottom) renaming (next to pre)
import SixteenThirdBinary as Binary
open IsGroupHom

i j : fst Klein
i = fone , fzero
j = fzero , fone

module Complement {D : Group₀} (f : GroupHom A D) (vanish : isInKer f b) (t : SplitCharts) where
  private
    module X = GroupStr (snd D)
    enum = Complements.enumerate t
    g = compGroupHom (GroupEquiv→GroupHom (Charts.twelve-three t)) f
    abstract
      same : (k : fst C₂) → fst g (k , fone) ≡ fst g j
      same = ℤ/2-elim {A = λ k → fst g (k , fone) ≡ fst g j} refl
        (pres· (snd g) i j ∙ cong (X._· fst g j) (cong (fst f) (Charts.mark t) ∙ vanish)
          ∙ X.·IdL _)

  abstract
    uniform : (a : Choice) → fst f (fst a) ≡ fst g j
    uniform a = cong (λ z → fst f (fst z)) (sym (secEq enum a)) ∙ same (invEq enum a)

v = fst pre m

abstract
  independent : (a : Choice) → fst pre (fst a) ≡ v
  independent = Complement.uniform pre bottom choice

  candidate : (s : Candidate) → fst pre S.∣ Candidate.μ₃ s ∣₂ ≡ v
  candidate s = let (t , p) = with-representative s in
    cong (fst pre) (sym p) ∙ independent (fst (Complements.enumerate t) fzero)

open import KleinMarked public using (module Mark)

private module M = Mark {D = G} {Y = Bit.group} fst (kerGroup≡ Bit.scale) u v using (Pair; unique)

module At (bound : Bound) (james : James) (comparison : T.∥ Agreement james ∥₁) where
  private
    abstract
      marked : (s : Candidate) (p : Agreement james) → M.Pair
      marked s p = let module R = Binary.At bound s james p in
        R.chart , R.first , R.second ∙ candidate s

      pair : M.Pair
      pair = T.rec2 M.unique marked exists comparison

  chart : GroupEquiv Klein Bit.group
  chart = fst pair

  abstract
    first : fst (fst (fst chart) i) ≡ u
    first = fst (snd pair)

    second : fst (fst (fst chart) j) ≡ v
    second = snd (snd pair)
