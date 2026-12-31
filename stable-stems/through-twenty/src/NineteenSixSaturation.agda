{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixSaturation where

-- The sixteen H₆ labels and the embedded fifth group force the
-- full Whitehead line to survive. Its central involution is therefore
-- the only possible nonzero binary class invisible to E₆ and H₆.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; _^_; _+_)
open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import KernelLabels using (widen)
open import StemThree.BoundTransfers using (fin-bound)
open import OddSphereFiniteness using (module Odd)
open import FourteenSevenEleven using (marked-eleven)
open import BinaryAscent using (Lower; through)
open import BinaryBounds using (Upper; module Along)
open import NineteenSixExact using (A₅; A₆; Y; c₅; c₆; E₅; H; module On; finite; sixteen)
open import NineteenLowUpper using (A₇; c₇)
open import NineteenSquareLine using (first; twenty-five-eleven; mark)
open import NineteenSixBound using (E₆; attach; module Cup)
open import NineteenSixKernel using (all)
import NineteenSixBound as B
import NineteenWhiteheadBound
import NineteenFifthImage
import LongAxisCover
import SevenRestriction as R
import SixJames
import BinaryKernelBound
import BinaryFullKernel

private
  module K = BinaryKernelBound.At c₅ E₅ using (mono)
  module Line = LongAxisCover.At 14 8 attach twenty-five-eleven first mark
    (NineteenWhiteheadBound.Given.short all) using (covers)

  module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
    module J = B.On h p using (module J₆; module Trace)
    abstract
      preimage : (r : ℕ) (x : fst A₆) → Period (2 ^ r) A₆ x → isInKer E₆ x → isInIm attach x
      preimage r x t z = T.map (λ { (v , q) → v , cong fst (J.J₆.Count.monic finite (4 + r)
        {x = fst attach v , widen A₆ 4 (4 + r) ≤SumLeft _ (send {n = 16} attach v (sixteen v))}
        {y = x , widen A₆ r (4 + r) ≤SumRight x t} q) }) (J.Trace.trace x z)

i : GroupHom (C 16) Y
i = compGroupHom ((λ a → a , fzero) ,
  makeIsGroupHom (λ _ _ → ≡-× refl (sym (GroupStr.·IdR (snd (C 2)) fzero))))
  (GroupEquiv→GroupHom twenty-five-eleven)
d : GroupHom (C 16) A₆
d = compGroupHom i attach

abstract
  cover : (r : ℕ) (x : fst A₆) → Period (2 ^ r) A₆ x → isInKer E₆ x → isInIm d x
  cover r x t z = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁
    (λ { (y , q) → subst (isInIm d) q (Line.covers y) }) (At.preimage h p r x t z) })
    (Cup.extension R.encode R.one R.u R.letter)

  lower : isInjective E₅ → Lower {A₅} 16 c₅ → Lower {A₆} 256 c₆
  lower mono low = T.rec2 T.squash₁ (λ { (h , p) m → T.rec T.squash₁ (λ { (v , u) →
    through c₅ c₆ E₅ (H h) (On.annihilate h p) 1 16 16 (K.mono mono)
      (λ _ x y → compare (fst x) (fst y)) low v u })
    (NineteenFifthImage.At.family h p m) }) SixJames.extension marked-eleven
    where
    compare : (x y : fst A₅) → Dec (fst E₅ x ≡ fst E₅ y)
    compare x y with isFinSet→Discrete (Odd.finite 1 18) x y
    ... | yes p = yes (cong (fst E₅) p)
    ... | no h = no (λ p → h (isInjective→isMono E₅ mono p))

  monic : isInjective E₅ → Lower {A₅} 16 c₅ → Upper {A₇} 16 c₇ → isInjective d
  monic m a b = BinaryFullKernel.At.monic c₆ E₆ 15 16 (lower m a)
    (Along.via c₆ c₇ E₆ 16 b) d (fin-bound 16) cover
