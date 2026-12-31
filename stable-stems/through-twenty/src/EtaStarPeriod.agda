{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarPeriod where

-- Every member of ⟨σ,2σ,η⟩ is killed by 2. The order-two test
-- uses the ninth stem for the indeterminacy and σ²η = 0 for
-- the chosen value of the companion bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (raise)
open import SixClassification using (P)
open import DyadicPowers using (module Op)
open import FiniteBinaryExtensions using (Two)
open import HopfWitnesses using (σ₄₆; σ₅₃; η₆₀)
import NineClassification
import EtaSuspensionBridge
import FifteenEtaSquare
import KappaNuSphere
import FourteenStable
import IndexedSuspensions as I
import RaisedSecond
import TodaDoublePeriod
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = Stem 9
  module B = Stem 15 using (stabilize)
  module F = GroupStr (snd (ℤGroup/ 2))
  module E = GroupStr (snd (Stem.G 1 57))
  module R = RaisedSecond.At 56 using (module Vanishing; a)
  module D = TodaDoublePeriod.At 58 σ₄₆ σ₅₃ η₆₀ using (module Suspended; module X; InBracket)
  sq = σ₄₆ ∘∙ σ₅₃
  η₅₉ = raise 3 2 56 η₃

  abstract
    bit : Two (ℤGroup/ 2)
    bit = ℤ/2-elim {A = λ x → (x F.· x) ≡ F.1g} refl refl

    by-chart : GroupEquiv P (A.G 42) → Two (A.G 42)
    by-chart e x = sym (cong (Op.twice (A.G 42)) (secEq (fst e) x))
      ∙ sym (pres· (snd e) y y) ∙ cong (fst (fst e)) (small y) ∙ pres1 (snd e)
      where
      y : fst P
      y = invEq (fst e) x
      small : Two P
      small (u , v , w) = ≡-× (bit u) (≡-× (bit v) (bit w))

    nine : Two (A.G 42)
    nine x = T.rec (ST.squash₂ _ _) (λ e → by-chart e x) (NineClassification.Basis.classified 42)

    eta : E._·_ ∣ η₆₀ ∣₂ ∣ η₆₀ ∣₂ ≡ E.1g
    eta = cong (∣ η₆₀ ∣₂ E.·_) (sym (E.·IdR ∣ η₆₀ ∣₂)) ∙ Chart.period 1 _ (first 57) ∣ η₆₀ ∣₂

    compare : η₆₀ ≡ R.a
    compare = I.Maps.unpack 60 59 η₆₀ R.a (I.combine 3 2 1 56 η₃)

    zero : ∣ sq ∘∙ R.a ∣₂ ≡ 1π' 61
    zero = cong (λ z → ∣ sq ∘∙ z ∣₂) (sym compare)
      ∙ cong (ST.map (_∘∙ η₆₀)) (sym KappaNuSphere.square)
      ∙ sym (EtaSuspensionBridge.at-stable FourteenStable.σ²)
      ∙ cong (fst (fst (B.stabilize 29))) FifteenEtaSquare.vanishes
      ∙ pres1 (snd (B.stabilize 29))

abstract
  twice : (x : fst (Stem.G 16 28)) → D.InBracket x → D.X.twice x ≡ D.X.1g
  twice = D.Suspended.twice η₅₉ refl (isConnectedSubtr 3 44 (sphereConnected 46))
    eta nine (R.Vanishing.zero sq zero)
