{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenMuLift where

-- μ̄ has a lift to S⁵ as soon as the stable involution 16ρ₂
-- admits an involutive lift. The odd number of suspensions
-- contributes a minus sign, absorbed at the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import DyadicPowers using (dyadic)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import StablePrecomposition using (module StableRight)
open import ReadSuspensions using (on-map)
open import SpectrumDescent using (outer)
open import HopfWitnesses using (η₆₁)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (S; raise; module Along; module Degree)
open import FifteenSixExact using (A₅)
open import SuspensionComposition using (iterate)
open import Cubical.Data.Sigma using (_×_)
open import BinaryTowerLES using (module SphereDouble)
open import MuSeventeen using (two; Member)
open MuSeventeen.Last using (sixteen)
import IndexedSuspensions as I
import StableTodaLift
import HigherStems.Toda as Toda
open IsGroupHom
open ST using (∣_∣₂)

G = π'Gr 21 (S₊∙ 5)
stable = outer 20 4 41
rise = iterate 19 4 41
RhoLift = T.∥ Σ[ x ∈ fst A₅ ] (dyadic A₅ 1 x ≡ 1π' 20) × (fst rise x ≡ sixteen) ∥₁
private
  module X = GroupStr (snd G)
  h = raise 3 2 17 η₃
  d = Degree.d 19
  e = ∣ idfun∙ (S 19) ∣₂
  module A = GroupStr (snd (π'Gr 20 (S 19)))

  abstract
    right : ∣ d ∘∙ h ∣₂ ≡ 1π' 21
    right = pres· (snd (StableRight.precompose 1 17 h (S 19))) e e
      ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ h)) (cong ∣_∣₂ (∘∙-idʳ h))
      ∙ cong (∣ h ∣₂ A.·_) (sym (A.·IdR ∣ h ∣₂)) ∙ Chart.period 1 _ (first 17) ∣ h ∣₂

    middle : T.∥ raise 19 19 41 d ≡ two ∥₁
    middle = Iso.fun ST.PathIdTrunc₀Iso (sym (on-map 19 19 41 d)
      ∙ Along.computes 19 19 41 d ∙ Degree.raised 19 41 ∙ sym (Degree.double 60))

    last : raise 20 19 41 h ≡ η₆₁
    last = I.Maps.unpack 61 60 (raise 20 19 41 h) η₆₁ (sym (I.combine 3 2 17 41 η₃))

  Result = T.∥ Σ[ x ∈ fst G ] Member {S 45} sixteen (fst stable x) ∥₁

  module At (f : S 19 →∙ S 4) where
    module R = StableTodaLift.Raise f d h
    abstract
      pass : (x : fst G) → R.Br.Member 0 x → fst rise ∣ f ∣₂ ≡ sixteen →
        Member {S 45} sixteen (fst stable (X.inv x))
      pass x m p = T.map (λ q → raise 19 4 41 f , sym (on-map 19 4 41 f) ∙ p ,
        transport (λ i → Toda.Bracket.Member (raise 19 4 41 f) (q i) (last i) (presinv (snd stable) x (~ i)))
          (R.odd 20 x m)) middle

      obtain : dyadic A₅ 1 ∣ f ∣₂ ≡ 1π' 20 → fst rise ∣ f ∣₂ ≡ sixteen → Result
      obtain t p = T.map (λ { (v , m) → X.inv v , pass v m p })
        (Toda.Bracket.from-null-classes f d h (cong ∣_∣₂ (SphereDouble.double 18 f) ∙ t) right)

  abstract
    obtain : (x : fst A₅) → dyadic A₅ 1 x ≡ 1π' 20 → fst rise x ≡ sixteen → Result
    obtain = ST.elim (λ _ → isProp→isSet
      (Cubical.Foundations.HLevels.isPropΠ λ _ → Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)) At.obtain

abstract
  member : RhoLift → T.∥ Σ[ x ∈ fst G ] Member {S 45} sixteen (fst stable x) ∥₁
  member exists = T.rec T.squash₁ (λ { (x , t , p) → obtain x t p }) exists
