{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthSplit where

-- The tenth stable stem is a marked C₂ summand together with the
-- 3-torsion already on S⁷. The latter has at most three elements.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.CoprimeSplit as CRT
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CyclicKernel using (halve)
open import TenthSuspensions using (A)
open import TenthMarks using (μη)
import OddTenth
import TenthAtTwo as P
import TenthDetection

Odd : Group₀
Odd = OddTenth.Odd.Map.X.group 1

D : Group₀
D = DirProd (ℤGroup/ 2) Odd

private
  module U = GroupStr (snd (A 12))
  module V = GroupStr (snd Odd)
  module C = Chart 1 (P.primary 12) P.chart
  module Split = CRT.On (A 12) (π'-comm 20 {A = S₊∙ 12})
  module Parts = Split.Split 8 3 (inverse 8 3 3 1 refl)

  project : GroupHom D Odd
  project = snd , makeIsGroupHom (λ _ _ → refl)

  abstract
    first : (i : Fin 2) → fst (fst (fst P.chart) i) ≡ pos (fst i) ℤ[ A 12 ]· μη
    first = ℤ/2-elim {A = λ i → fst (fst (fst P.chart) i) ≡ pos (fst i) ℤ[ A 12 ]· μη}
      (cong fst (IsGroupHom.pres1 (snd P.chart))) (P.mark ∙ sym (U.·IdR μη))

abstract
  -- Triple any class to enter the C₂ summand.
  period : (x : fst (A 12)) → pos 6 ℤ[ A 12 ]· x ≡ 1π' 22
  period x = multiply (A 12) x 2 3 ∙ cong fst
    (C.period (pos 3 ℤ[ A 12 ]· x , sym (multiply (A 12) x 8 3) ∙ P.period x))

  chart : GroupEquiv D (A 12)
  chart = compGroupEquiv (CRT.product P.chart (OddTenth.Odd.equivalence 1))
    (compGroupEquiv Parts.equivalence (Split.full 24 P.period))

  formula : (i : Fin 2) (b : fst Odd) → fst (fst chart) (i , b) ≡
    (pos (fst i) ℤ[ A 12 ]· μη) U.· fst OddTenth.stable (fst b)
  formula i b = cong (U._· fst OddTenth.stable (fst b)) (first i)

  odd-bound : Bound 3 (fst Odd)
  odd-bound = halve project (λ b → T.∣ ((0 , tt) , b) , refl ∣₁)
    ((1 , tt) , V.1g) refl (λ p → fzero≠fone {k = 0} (sym (cong fst p)))
    3 (group-equiv-bound (invGroupEquiv chart) TenthDetection.upper)
