{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThirdIntegral where

-- The two James axes together with the marked ternary axis
-- account for the entire bottom of the sixteenth diagonal.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.CoprimeSplit as CRT
open import ChosenCharts using (C; _⊕_)
open import ThirteenLow using (module Hopf)
open import ThirteenOctonionic using (twenty-seven)
open import UnstableClient using (quaternionic)
open import ThreeByThree using (Period)
open import SixteenMuSigma using (G)
open import SixteenThirdBinary using (c; module Bit; binary; reduced)
open import SixteenJamesKernel using (Bound)
open import KleinKernel using (Klein)
import ReducedOddPeriod
open IsGroupHom

P = Klein ⊕ C 3
Q = (C 3 ⊕ C 2) ⊕ P
private module Three = Torsion G c 3
Finite = T.∥ Σ[ n ∈ ℕ ] ((x : fst G) → Period (suc n) G x) ∥₁
Odd = (r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → Period 3 G x
Basis = GroupEquiv (C 3) Three.group

module At (bound : Bound) (finite : Finite) (odd : Odd) where
  private module O = ReducedOddPeriod.On G 1 (reduced bound) using (odd)
  abstract
    exponent : (x : fst G) → Period 6 G x
    exponent x = multiply G x 3 2 ∙ T.rec (S.squash₂ _ _)
      (λ { (r , p) → odd r _ (p x) }) (O.odd finite)

  module With (three : Basis) where
    private
      module A = GroupStr (snd G)
      module M = CRT.On G c using (module Split; full)
      module E = M.Split 2 3 (inverse 2 3 1 1 refl) using (equivalence)

    module Mark (b : GroupEquiv Klein Bit.group) where
      chart : GroupEquiv P G
      chart = compGroupEquiv (CRT.product b three)
        (compGroupEquiv E.equivalence (M.full 6 exponent))

      abstract
        first : (i : fst Klein) → fst (fst chart) (i , fzero) ≡ fst (fst (fst b) i)
        first i = cong (fst (fst (fst b) i) A.·_) (cong fst (pres1 (snd three))) ∙ A.·IdR _

        ternary : fst (fst chart) ((fzero , fzero) , fone) ≡ fst (fst (fst three) fone)
        ternary = cong (A._· fst (fst (fst three) fone)) (cong fst (pres1 (snd b))) ∙ A.·IdL _

    abstract
      nineteen-three : T.∥ GroupEquiv P G ∥₁
      nineteen-three = T.map Mark.chart (binary bound)

      nineteen-two : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 2)) ∥₁
      nineteen-two = T.map (λ e → compGroupEquiv e (Hopf.chart 16)) nineteen-three

      twenty-four : T.∥ GroupEquiv Q (π'Gr 19 (S₊∙ 4)) ∥₁
      twenty-four = T.map (λ e → compGroupEquiv
        (GroupEquivDirProd twenty-seven e) (quaternionic 18)) nineteen-three
