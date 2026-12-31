{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveDoubleCore where

-- The order-five coordinate one diagonal lower determines the
-- exceptional boundary. There is no need to identify the choice
-- of nullhomotopy in the word calculation with this coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; GroupIso; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; compGroupIso; GroupIso→GroupEquiv; invGroupEquiv; GroupEquiv→GroupHom;
   makeIsGroupHom; compGroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; _⊕_)
open import MultipleLift using (Divides)
open import FiveResidual using (T; Y; j; Comparison)
open import LengthFive using (X; module F)
import AdditiveAdjunction
import DoubleUnit
import ExceptionalDivision
import FiveHopfBase as Cone

module U = DoubleUnit.On X
module M = ExceptionalDivision.At j 5 14 Y
A = π'Gr 16 X
P = C 2 ⊕ C 3 ⊕ C 5

private
  module A₁ = AdditiveAdjunction.On T using (module At)
  module A₂ = AdditiveAdjunction.On (Ω T) using (module At)
  module A₃ = AdditiveAdjunction.On (Ω (Ω T)) using (module At)
  module A₄ = AdditiveAdjunction.On (Ω (Ω (Ω T))) using (module At)

shift : (n : ℕ) → GroupIso (π'Gr (4 + n) T) (π'Gr n Y)
shift n = compGroupIso (A₁.At.adj (3 + n)) (compGroupIso (A₂.At.adj (2 + n))
  (compGroupIso (A₃.At.adj (1 + n)) (A₄.At.adj n)))

gap : (n : ℕ) → isContr (fst (π'Gr (4 + n) T)) → isContr (fst (π'Gr n Y))
gap n = isOfHLevelRetractFromIso 0 (invIso (fst (shift n)))

abstract
  high : isConnected 5 (typ Y)
  high = isConnectedSubtr 5 13 (isConnectedPath 18
    (isConnectedPath 19 (isConnectedPath 20 (isConnectedPath 21 Cone.connected _ _) _ _) _ _) _ _)
private
  π₅ : GroupHom P (C 5)
  π₅ = (λ x → snd (snd x)) , makeIsGroupHom (λ _ _ → refl)

module Via (e : GroupEquiv (C 5) (π'Gr 20 T))
  (zero : isContr (fst (π'Gr 21 T))) (sphere : GroupEquiv P A) where
  chart = compGroupEquiv e (GroupIso→GroupEquiv (shift 16))
  module S = Chart 4 M.C chart
  χ = compGroupHom (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv sphere)) π₅)
    (GroupEquiv→GroupHom chart)
  g : fst P
  g = (0 , tt) , (0 , tt) , (1 , tt)
  a = fst (fst sphere) g

  module At (w : Comparison) where
    module V = M.Detect (F.S.connected refl) high
      (gap 17 zero) S.period (fst w) (snd w)

    abstract
      transfer : isInKer (U.At.E 16) a → Divides 5 (U.At.E 17)
      transfer p = U.At.transfer 17 5 (V.transfer S.generator
        (λ x → fst (invEq (fst chart) x) , S.generates x) χ a
        (cong (λ z → fst (fst chart) (snd (snd z))) (retEq (fst sphere) g))
        (U.At.death 16 a p))
