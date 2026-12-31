{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedPrimaryAssembly where

-- Assemble a finite abelian group with either one or two odd primes.
-- Keep the generator images on all the primary axes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion; inverse; Inverse)
open import ChosenCharts using (C; _⊕_)
open import BoundedSuspension using (Bounded)
open import PrimeTransfer using (Reduced)
import FiniteDyadicSplit
import SingleOddPrimary
import OddSupport
import StemSeven.CoprimeSplit as CRT
open IsGroupHom

module At (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  module X = FiniteDyadicSplit.For V r
  module B = X.B
  module M (n : ℕ) = Torsion X.G A.+Comm n

  module Single (q : ℕ) (u : Inverse q 2) where
    module S = SingleOddPrimary.For V (suc r) q u

    module Axes (Q : Group₀) (finite : Bounded X.G)
      (small : Reduced (2 ^ suc r) X.G) (outside : S.Outside)
      (t : GroupEquiv Q S.Q.group) where
      module D = X.Given finite small using (cancel; exponent; splitting)
      module Y = S.OnImage D.cancel D.exponent outside using (chart)

      module With {P : Group₀} (f : GroupEquiv P X.X.group) where
        table : GroupEquiv (P ⊕ Q) X.G
        table = compGroupEquiv (CRT.product (compGroupEquiv f X.chart)
          (compGroupEquiv t Y.chart)) D.splitting

        private
          module H = GroupStr (snd X.G)
          base = GroupStr.1g (snd P)
          origin = GroupStr.1g (snd Q)

        abstract
          value : (x : fst P) (y : fst Q) → fst (fst table) (x , y)
            ≡ fst (fst (fst f) x) A.+ fst (fst (fst t) y)
          value x y = refl

          binary : (x : fst P) → fst (fst table) (x , origin) ≡ fst (fst (fst f) x)
          binary x = value x origin
            ∙ cong (fst (fst (fst f) x) H.·_) (cong fst (pres1 (snd t))) ∙ H.·IdR _

          three : (y : fst Q) → fst (fst table) (base , y) ≡ fst (fst (fst t) y)
          three y = value base y
            ∙ cong (H._· fst (fst (fst t) y)) (cong fst (pres1 (snd f))) ∙ H.·IdL _

  module Pair (a q : ℕ) (let m = suc (suc a))
    (u₀ : Inverse m 2) (v₀ : Inverse q 2) (w₀ : Inverse m q) where
    module S = OddSupport.For.AtPrimes V (suc r) m q u₀ v₀ w₀

    module Axes (Q : Group₀) (finite : Bounded X.G)
      (small : Reduced (2 ^ suc r) X.G) (outside : S.Outside)
      (u : Reduced m X.G)
      (p : GroupEquiv (C m) (M.group m))
      (t : GroupEquiv Q S.Q.group) where
      module D = X.Given finite small using (cancel; exponent; splitting)
      module Y = S.OnImage D.cancel D.exponent u outside using (chart)
      odd : GroupEquiv (C m ⊕ Q) B.L
      odd = compGroupEquiv (CRT.product p t) Y.chart

      module With {P : Group₀} (f : GroupEquiv P X.X.group) where
        table : GroupEquiv (P ⊕ (C m ⊕ Q)) X.G
        table = compGroupEquiv (CRT.product (compGroupEquiv f X.chart) odd) D.splitting

        private
          module H = GroupStr (snd X.G)
          base = GroupStr.1g (snd P)
          origin = GroupStr.1g (snd Q)

        abstract
          value : (x : fst P) (y : fst (C m)) (z : fst Q) →
            fst (fst table) (x , y , z) ≡ fst (fst (fst f) x)
              A.+ (fst (fst (fst p) y) A.+ fst (fst (fst t) z))
          value x y z = refl

          binary : (x : fst P) → fst (fst table) (x , fzero , origin) ≡ fst (fst (fst f) x)
          binary x = value x fzero origin
            ∙ cong (fst (fst (fst f) x) H.·_) (cong₂ H._·_ (cong fst (pres1 (snd p)))
                (cong fst (pres1 (snd t))) ∙ H.·IdR _) ∙ H.·IdR _

          other : fst (fst table) (base , fone , origin) ≡ fst (fst (fst p) fone)
          other = value base fone origin
            ∙ cong₂ H._·_ (cong fst (pres1 (snd f)))
                (cong (fst (fst (fst p) fone) H.·_) (cong fst (pres1 (snd t))) ∙ H.·IdR _) ∙ H.·IdL _

          three : (z : fst Q) → fst (fst table) (base , fzero , z) ≡ fst (fst (fst t) z)
          three z = value base fzero z
            ∙ cong₂ H._·_ (cong fst (pres1 (snd f)))
                (cong (H._· fst (fst (fst t) z)) (cong fst (pres1 (snd p))) ∙ H.·IdL _) ∙ H.·IdL _
