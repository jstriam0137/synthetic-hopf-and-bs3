{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenEta where

-- A desuspended μ-bracket gives an involution w on S¹⁰ which
-- already comes from S⁹ and whose stable right η product is 4ξ.
-- This product vanishes on doubles.

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module EighteenMuLift where
  -- A desuspended member of the Moore bracket for μ. The target
  -- here is bracket membership, not agreement with a chosen value.

  open import Cubical.Data.Int.Base using (pos)

  private module EighteenRhoLift where
    -- The involution 16ρ₂ has a desuspension of period two on S¹⁰.
    -- At S¹³ the Hopf value has exponent two. The next step is an
    -- equivalence, and the step below that has a group section.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import DyadicPowers using (dyadic; natural)
    open import DyadicScale using (doubles)
    open import StableStems.Range using (module Stem)
    open import SuspensionComposition using (iterate)
    open import SuspensionThrough using (split)
    open import FifteenUpperKernel using (B₁₃)
    open import FifteenNineDescent using (B₁₀; E₉; E₁₀)
    open import FifteenTwelfthPassage using (B₁₁; B₁₂; E₁₂; module J; H; step; period; injective)
    open import FifteenThroughEleven using (module Lower)
    open import FifteenMiddle using (module Split)
    import IndexedSuspensions as I
    import MuSeventeen
    open MuSeventeen.Last using (X; ρ₂; sixteen) renaming (period to order)
    open IsGroupHom

    rise = iterate 24 9 36
    private
      e : GroupEquiv B₁₃ X
      e = compGroupEquiv Lower.passage (Stem.stabilize 15 29)
      s : GroupHom B₁₂ B₁₀
      s = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv step))
        (compGroupHom Split.section E₉)

      abstract
        lift : (v : fst B₁₃) → isInIm E₁₂ (dyadic B₁₃ 1 v)
        lift v = J.exact _ (cong (fst H) (doubles B₁₃ 1 v) ∙ homPresℤ· H v (pos 2) ∙ period v)

        before : (x : fst B₁₂) → fst (iterate 24 9 2) (fst s x) ≡ x
        before x = cong (fst (fst step)) (Split.lifts (invEq (fst step) x)) ∙ secEq (fst step) x

        after : (x : fst B₁₂) → fst rise (fst s x) ≡ fst (fst e) (fst E₁₂ x)
        after x = I.Classes.unpack 60 45 (fst rise (fst s x)) (fst (fst e) (fst E₁₂ x))
          (split 24 9 7 29 (fst s x)
            ∙ cong (λ z → I.Classes.pack 60 45 (fst (iterate 31 16 29) (fst (iterate 26 11 5) z))) (before x)
            ∙ sym (I.through 15 0 29 (fst FifteenTwelfthPassage.up (fst E₁₂ x))))

      module At (g : GroupEquiv B₁₃ X) (r : GroupHom B₁₂ B₁₀)
        (commute : (x : fst B₁₂) → fst rise (fst r x) ≡ fst (fst g) (fst E₁₂ x)) where
        q = GroupEquiv→GroupHom g
        t = compGroupHom E₁₂ q

        abstract
          monic : isInjective t
          monic x p = injective x (sym (retEq (fst g) (fst E₁₂ x))
            ∙ cong (invEq (fst g)) (p ∙ sym (pres1 (snd g))) ∙ retEq (fst g) _)

          point : (v : fst B₁₃) → fst q v ≡ ρ₂ → (u : fst B₁₂) → fst E₁₂ u ≡ dyadic B₁₃ 1 v →
            Σ[ x ∈ fst B₁₀ ] (dyadic B₁₀ 1 x ≡ 1π' 25) × (fst rise x ≡ sixteen)
          point v eq u p = fst r z , sym (natural r 1 z) ∙ cong (fst r) two ∙ pres1 (snd r) , commute z ∙ image
            where
            z : fst B₁₂
            z = dyadic B₁₂ 3 u
            image : fst t z ≡ sixteen
            image = natural t 3 u ∙ cong (dyadic X 3) (cong (fst q) p ∙ natural q 1 v
              ∙ cong (dyadic X 1) eq)
            two : dyadic B₁₂ 1 z ≡ 1π' 27
            two = monic _ (natural t 1 z ∙ cong (dyadic X 1) image ∙ order)

          obtain : T.∥ Σ[ x ∈ fst B₁₀ ] (dyadic B₁₀ 1 x ≡ 1π' 25) × (fst rise x ≡ sixteen) ∥₁
          obtain = T.map (λ { (v , p) → point _ (secEq (fst g) ρ₂) v p }) (lift (invEq (fst g) ρ₂))

    abstract
      exists : T.∥ Σ[ x ∈ fst B₁₀ ] (dyadic B₁₀ 1 x ≡ 1π' 25) × (fst rise x ≡ sixteen) ∥₁
      exists = At.obtain e s after

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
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
  open import FifteenNineDescent using (B₁₀)
  open EighteenRhoLift using (rise; exists)
  open import BinaryTowerLES using (module SphereDouble)
  open import MuSeventeen using (two; Member)
  open MuSeventeen.Last using (sixteen)
  import IndexedSuspensions as I
  import StableTodaLift
  import HigherStems.Toda as Toda
  open IsGroupHom
  open ST using (∣_∣₂)

  G = π'Gr 26 (S₊∙ 10)
  stable = outer 25 9 36
  private
    h = raise 3 2 22 η₃
    d = Degree.d 24
    e = ∣ idfun∙ (S 24) ∣₂
    module A = GroupStr (snd (π'Gr 25 (S 24)))

    abstract
      right : ∣ d ∘∙ h ∣₂ ≡ 1π' 26
      right = pres· (snd (StableRight.precompose 1 22 h (S 24))) e e
        ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ h)) (cong ∣_∣₂ (∘∙-idʳ h))
        ∙ cong (∣ h ∣₂ A.·_) (sym (A.·IdR ∣ h ∣₂)) ∙ Chart.period 1 _ (first 22) ∣ h ∣₂

      middle : T.∥ raise 24 24 36 d ≡ two ∥₁
      middle = Iso.fun ST.PathIdTrunc₀Iso (sym (on-map 24 24 36 d)
        ∙ Along.computes 24 24 36 d ∙ Degree.raised 24 36 ∙ sym (Degree.double 60))

      last : raise 25 24 36 h ≡ η₆₁
      last = I.Maps.unpack 61 60 (raise 25 24 36 h) η₆₁ (sym (I.combine 3 2 22 36 η₃))

    Result = T.∥ Σ[ x ∈ fst G ] Member {S 45} sixteen (fst stable x) ∥₁

    module At (f : S 24 →∙ S 9) where
      module R = StableTodaLift.Raise f d h using (module Br; even)
      abstract
        pass : (x : fst G) → R.Br.Member 0 x → fst rise ∣ f ∣₂ ≡ sixteen →
          Member {S 45} sixteen (fst stable x)
        pass x m p = T.map (λ q → raise 24 9 36 f , sym (on-map 24 9 36 f) ∙ p ,
          transport (λ i → Toda.Bracket.Member (raise 24 9 36 f) (q i) (last i) (fst stable x))
            (R.even 18 x m)) middle

        obtain : dyadic B₁₀ 1 ∣ f ∣₂ ≡ 1π' 25 → fst rise ∣ f ∣₂ ≡ sixteen → Result
        obtain t p = T.map (λ { (v , m) → v , pass v m p })
          (Toda.Bracket.from-null-classes f d h (cong ∣_∣₂ (SphereDouble.double 23 f) ∙ t) right)

    abstract
      obtain : (x : fst B₁₀) → dyadic B₁₀ 1 x ≡ 1π' 25 → fst rise x ≡ sixteen → Result
      obtain = ST.elim (λ _ → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ λ _ → Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)) At.obtain

  abstract
    member : T.∥ Σ[ x ∈ fst G ] Member {S 45} sixteen (fst stable x) ∥₁
    member = T.rec T.squash₁ (λ { (x , t , p) → obtain x t p }) exists

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (raise)
open import SpectrumDescent using (outer)
open import KernelLabels using (widen)
open import DyadicPowers using (dyadic)
open import HopfWitnesses using (η₆₂)
open EighteenMuLift using (G; stable; member)
open import EighteenNineBound using (X; B; E₉)
open import EighteenNineImage as Image using (module D)
import JointInvolutionReading as Joint
import Cubical.Data.Fin.Base
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import DyadicScale using (doubles)
open import Cubical.Data.Int.Base using (pos)
open import NineteenExponent using (module P)
import NineteenMarked as M
import EighteenEtaReading as Eta
import RhoNuBracket as R
import IndexedSuspensions as I
import StemSeven.EtaPre as Pre
import SeventeenNineOnto
import SeventeenNineKernel
import RightSuspension
open IsGroupHom

rise = outer 26 9 36
read = compGroupHom rise M.EtaReading.by-eta
q = compGroupHom D.include read

private
  module N = RightSuspension.Along 24 25 8 (raise 3 2 22 η₃) using (by; natural)
  module S = RightSuspension.Along 25 26 9 (raise 3 2 23 η₃)
  module Bit = Chart 1 (Stem.G 1 23) (first 23) using (period)
  x = fst N.by
  y = fst S.by

  abstract
    mark : raise 26 25 36 (raise 3 2 23 η₃) ≡ η₆₂
    mark = I.Maps.unpack 62 61 (raise 26 25 36 (raise 3 2 23 η₃)) η₆₂
      (sym (I.combine 3 2 23 36 η₃))

    two : (u : π' 26 (S₊∙ 9)) → Period 2 X (x u)
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (π'∘∙Hom 26 g) ST.∣ raise 3 2 23 η₃ ∣₂ (Bit.period _)

    natural : (t : fst G) → fst rise (y t) ≡ fst Eta.by-eta (fst stable t)
    natural t = S.natural 36 t ∙ cong (λ g → fst (Pre.With.At.by g (S₊∙ 46)) (fst stable t)) mark

    through : (u : π' 26 (S₊∙ 9)) → fst E₉ (x u) ≡ y (fst SeventeenNineKernel.E₉ u)
    through = N.natural 1

    intro : (u : π' 26 (S₊∙ 9)) → fst D.image
    intro u = fst E₉ (x u) , T.∣ (x u , widen X 1 3 (2 , refl) (x u) (two u)) , refl ∣₁

    killed : (u : π' 26 (S₊∙ 9)) → Period 2 D.image (intro u)
    killed u = Cubical.Data.Sigma.Σ≡Prop (λ _ → T.squash₁) (send {n = 2} E₉ (x u) (two u))

abstract
  off : (v : fst B) → isInKer read (dyadic B 1 v)
  off v = pres· (snd read) v v ∙ R.eta-two (fst rise v)

  hit : T.∥ Σ[ w ∈ fst D.image ] Period 2 D.image w × (fst q w ≡ dyadic R.Choice.Y 2 M.ξ) ∥₁
  hit = T.rec T.squash₁ (λ { (t , m) → T.map (λ { (u , e) →
    intro u , killed u , cong (fst read) (through u ∙ cong y e)
      ∙ cong (fst M.EtaReading.by-eta) (natural t) ∙ sym (R.all (fst stable t) m) })
    (SeventeenNineOnto.onto t) }) member

  two-eta : (u : fst B) → Period 2 R.Choice.Y (fst read u)
  two-eta u = sym (homPresℤ· read u (pos 2)) ∙ cong (fst read) (sym (doubles B 1 u)) ∙ off u

  live : ¬ (dyadic R.Choice.Y 2 M.ξ ≡ 1π' 65)
  live z = M.Live.nonzero (cong (fst P.binary) (sym M.four ∙ z) ∙ pres1 (snd P.binary))

private module Mark = Joint.Along Image.chart q (two-eta (fst (fst (fst Image.chart) Joint.a)))

abstract
  -- In particular this identifies the stable product of the
  -- previously chosen η axis from S⁷, independently of the lift.
  marked : fst read Image.b ≡ dyadic R.Choice.Y 2 M.ξ
  marked = T.rec (ST.squash₂ _ _) (λ { (v , t , p) →
    cong (fst read) (sym Image.second)
    ∙ cong (λ j → fst q (fst (fst Image.chart) (Cubical.Data.Fin.Base.fzero , j)))
        (sym (Mark.bit v t (λ z → live (sym p ∙ z))))
    ∙ sym (Mark.value v t) ∙ p }) hit

  seen : ¬ isInKer read Image.b
  seen z = live (sym marked ∙ z)

w : fst D.image
w = fst (fst Image.chart) Joint.b
abstract
  period : Period 2 D.image w
  period = send {n = 2} (GroupEquiv→GroupHom Image.chart) Joint.b refl

  outside : ¬ isInKer q w
  outside z = seen (cong (fst read) (sym Image.second) ∙ z)
