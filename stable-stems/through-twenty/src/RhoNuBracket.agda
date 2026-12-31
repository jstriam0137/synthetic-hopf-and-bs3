{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RhoNuBracket where

module Entry where
  -- The two adjacent composites in ⟨4ρ₂,8,3ν⟩ vanish. We keep
  -- the factorization 8 = 4 · 2 visible to compare with the
  -- Moore bracket in stem seventeen.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
  open import StableStems.Third using (third-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StablePrecomposition using (module StableRight)
  open import BinaryTowerLES using (V; module SphereDouble)
  open import DyadicPowers using (dyadic)
  open import CyclicDyadic using (module Powers)
  open import HopfWitnesses using (ν₆₁)
  import MuSeventeen
  open MuSeventeen.Moore using (module Cone)
  open MuSeventeen.Last using (X; ρ₂; sixteen; period)
  open Cone using (two)
  open ST using (∣_∣₂)
  open IsGroupHom

  S = S₊∙ 61
  τ = dyadic X 2 ρ₂
  d = degree 60 4
  eight = d ∘∙ two
  β = ν₆₁ ∘∙ degree 63 3

  private
    U = V 60 S
    Y = V 63 S
    g = StableRight.precompose 3 56 β S
    i = idfun∙ S
    module A = GroupStr (snd U)

    abstract
      eight-class : ∣ eight ∣₂ ≡ pos 8 ℤ[ U ]· ∣ i ∣₂
      eight-class = cong ∣_∣₂ (SphereDouble.double 59 d)
        ∙ cong₂ A._·_ link link ∙ sym (Powers.read U 3 ∣ i ∣₂)
        where
        link : ∣ d ∣₂ ≡ dyadic U 2 ∣ i ∣₂
        link = sym (pinchMultiple-class 60 4 i) ∙ Powers.read U 2 ∣ i ∣₂

  abstract
    factor : (f : S →∙ S₊∙ 46) → ∣ f ∣₂ ≡ τ → ∣ f ∘∙ d ∣₂ ≡ sixteen
    factor f e = source-degree 60 4 f ∙ Powers.read X 2 ∣ f ∣₂ ∙ cong (dyadic X 2) e

    left : (f : S →∙ S₊∙ 46) → ∣ f ∣₂ ≡ τ → ∣ f ∘∙ eight ∣₂ ≡ 1π' 61
    left f e = cong ∣_∣₂ (sym (∘∙-assoc f d two) ∙ SphereDouble.double 59 (f ∘∙ d))
      ∙ cong (dyadic X 1) (factor f e) ∙ period

    right : ∣ eight ∘∙ β ∣₂ ≡ 1π' 64
    right = cong (fst g) eight-class ∙ homPresℤ· g ∣ i ∣₂ (pos 8)
      ∙ cong (pos 8 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idʳ β) ∙ source-degree 63 3 ν₆₁)
      ∙ sym (multiply Y ∣ ν₆₁ ∣₂ 8 3) ∙ Chart.period 23 Y (third-stem 56) ∣ ν₆₁ ∣₂

module Choice where
  -- A specified integral value of ⟨4ρ₂,8,3ν⟩. The two
  -- indeterminacies vanish by π₁₆ ν = 0 and π₄ = 0.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import HopfWitnesses using (ν₆₁)
  open Entry using (S; τ; eight; β; left; right)
  open import BinaryTowerLES using (V)
  import StemSeven.EtaPre as Pre
  import HigherStems.Toda as Toda
  import SixteenNuZero
  import VanishingClient
  import TodaClassReading
  open ST using (∣_∣₂)
  open IsGroupHom

  D = S₊∙ 46
  Y = V 64 D
  pre : (S₊∙ 64 →∙ S) → GroupHom (V 61 D) Y
  pre h = Pre.With.At.by h D

  abstract
    scale : (h : S₊∙ 64 →∙ S) (k : ℕ) →
      ((x : π' 62 D) → isInKer (pre h) x) →
      (x : π' 62 D) → isInKer (pre (h ∘∙ degree 63 k)) x
    scale h k z = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (cong (u ∘∙_) (suspend-composite-at 63 63 h (degree 63 k))
        ∙ sym (∘∙-assoc u (suspMap 63 h) (suspMap 63 (degree 63 k))))
      ∙ suspended-source-degree 63 k (u ∘∙ suspMap 63 h)
      ∙ cong (pos k ℤ[ Y ]·_) (z ∣ u ∣₂) ∙ rUnitℤ· Y (pos k)

    first : (x : π' 62 D) → isInKer (pre β) x
    first = scale ν₆₁ 3 SixteenNuZero.zero

    last : (f : S →∙ D) (x : π' 65 S) → isInKer (π'∘∙Hom 64 f) x
    last f x = cong (fst (π'∘∙Hom 64 f)) (isContr→isProp (VanishingClient.fourth 55) x (1π' 65))
      ∙ pres1 (snd (π'∘∙Hom 64 f))

  module Value = TodaClassReading.At τ eight β idGroupHom first (λ f _ → last f)
    using (Witness; computes; value)
  private
    abstract
      choose : (a : π' 61 D) → a ≡ τ → T.∥ Value.Witness ∥₁
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ f p →
        T.map (λ c → f , p , c) (Toda.Bracket.from-null-classes f eight β (left f p) right)

  abstract
    exists : T.∥ Value.Witness ∥₁
    exists = choose τ refl

  ξ : fst Y
  ξ = Value.value exists

  abstract
    computes : (f : S →∙ D) → ∣ f ∣₂ ≡ τ →
      (x : fst Y) → Toda.Bracket.Member f eight β x → ξ ≡ x
    computes = Value.computes exists

    member : T.∥ Σ[ f ∈ (S →∙ D) ] (∣ f ∣₂ ≡ τ) × Toda.Bracket.Member f eight β ξ ∥₁
    member = T.map (λ { (f , p , y , h) → f , p ,
      subst (Toda.Bracket.Member f eight β) (sym (computes f p y h)) h }) exists

module EtaCube where
  -- Compare the raised Hopf witnesses to the product conventions of
  -- the first three stable stems before specializing the suspensions.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Third using (generator)
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃)
  open import SuspensionComposition using (raise)
  open import HopfWitnesses using (ν; ν₆₁; η₆₁; η₆₂)
  open import LowProducts using (η; η²; η·η; η²·η; module ηη; module η²η)
  open import IndexedSuspension using (same; pack)
  import IndexedSuspension as I
  import EtaSuspensionMarks as M

  η₆₃ = suspMap 62 η₆₂
  η₆₄ = suspMap 63 η₆₃
  square = η₆₂ ∘∙ η₆₃
  cube = η₆₁ ∘∙ square

  private
    abstract
      shift : (k : ℕ) → pack (suc (k + 2)) (suc (k + 1)) (η k)
        ≡ pack (k + 3) (k + 2) (raise 3 2 k η₃)
      shift zero = refl
      shift (suc k) = cong I.raise (shift k)

      aligned : (k : ℕ) → generator k ≡ raise 6 3 (suc k) ν
      aligned zero = refl
      aligned (suc k) = cong (suspMap (Stem.index 3 k)) (aligned k)

      pair : ∣ η₆₁ ∘∙ η₆₂ ∣₂ ≡ ∣ η² 57 ∣₂
      pair = cong ∣_∣₂ (sym (cong₂ _∘∙_
          (same 61 60 (ηη.left 57) η₆₁ (M.left 57 ∙ shift 58))
          (same 62 61 (ηη.right 57) η₆₂ (M.right 57 ∙ shift 59))))
        ∙ η·η 57 ∙ cong ∣_∣₂ (sym (same 62 60 (η² 57) (Stem.suspend 2 (η² 0) 57) (M.square 57)))

      three : η²η.at 56 ≡ ∣ η² 57 ∘∙ η₆₃ ∣₂
      three = cong ∣_∣₂ (cong₂ _∘∙_
        (same 62 60 (η²η.left 56) (η² 57) (M.left² 56))
        (same 63 62 (η²η.right 56) η₆₃ (M.right² 56 ∙ shift 60)))

  abstract
    twelve : ∣ cube ∣₂ ≡ pos 12 ℤ[ Stem.G 3 56 ]· ∣ ν₆₁ ∣₂
    twelve = cong ∣_∣₂ (sym (∘∙-assoc η₆₁ η₆₂ η₆₃))
      ∙ cong (Cubical.HITs.SetTruncation.map (_∘∙ η₆₃)) pair
      ∙ sym three ∙ η²·η 56 ∙ cong (pos 12 ℤ[ Stem.G 3 56 ]·_) (cong ∣_∣₂ (aligned 56))

-- Compare the two brackets in the common coset
-- ⟨4ρ₂,8,12ν⟩. The identity η³ = 12ν gives 4ξ = μη².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.ClassicalLow using () renaming (first to first-stem)
open import StemSeven.Cyclic120 using (module Chart)
open IsGroupHom
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StableStems.Range using (module Stem)
open import HopfWitnesses using (η₆₁; η₆₂; ν₆₁)
open EtaCube using (η₆₃; η₆₄; square; cube; twelve)
open Entry using (S; τ; d; eight; β; factor)
open Choice using (D; Y; scale; first; last; ξ; module Value; computes; exists)
open import MuSeventeen using (two; μ; Member; member)
open MuSeventeen.Last using (sixteen)
open import CyclicDyadic using (module Powers)
open import DyadicPowers using (dyadic)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import StemSeven.EtaPre as Pre
import TodaFirstFactor
import TodaCoset
open ST using (∣_∣₂)

product : π' 63 D → π' 65 D
product x = ST.map (_∘∙ η₆₄) (ST.map (_∘∙ η₆₃) x)

private
  k = degree 63 4
  γ = β ∘∙ k

  abstract
    compare : ∣ cube ∣₂ ≡ ∣ γ ∣₂
    compare = twelve ∙ multiply (Stem.G 3 56) ∣ ν₆₁ ∣₂ 4 3
      ∙ cong (pos 4 ℤ[ Stem.G 3 56 ]·_) (sym (source-degree 63 3 ν₆₁))
      ∙ sym (source-degree 63 4 β)

    pre-square : (x : π' 63 D) → ST.map (_∘∙ Pre.With.straight square) x ≡ product x
    pre-square = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (cong (g ∘∙_) (Pre.With.to-normal square
        ∙ suspend-composite-at 62 63 η₆₂ η₆₃) ∙ sym (∘∙-assoc g η₆₃ η₆₄))

    pre-four : (x : π' 65 D) → ST.map (_∘∙ Pre.With.straight k) x ≡ dyadic Y 2 x
    pre-four = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      ordinary-source-degree 63 4 g ∙ Powers.read Y 2 ∣ g ∣₂

  module At (f : S →∙ D) (p : ∣ f ∣₂ ≡ τ) where
    module A = Natural.Pre f eight β k using (module Source; module Target; class-map; member)
    module B = Natural.Pre (f ∘∙ d) two η₆₁ square using (module Source; class-map; member)
    module C = TodaFirstFactor.At f d two cube using (include)
    module E = Natural.SameRightClass f eight cube γ using (member)
    module R = TodaCoset.For.Read f eight γ idGroupHom (scale β 4 first) (last f) using (independent)

    abstract
      replace : (x : π' 63 D) → Member sixteen x → B.Source.Member x
      replace x = T.rec T.squash₁ (λ { (v , e , h) → T.rec T.squash₁
        (λ q → subst (λ u → Toda.Bracket.Member u two η₆₁ x) q h)
        (Iso.fun ST.PathIdTrunc₀Iso (e ∙ sym (factor f p))) })

      eta : (x : π' 63 D) → Member sixteen x → A.Target.Member (product x)
      eta x h = subst A.Target.Member (pre-square x)
        (E.member compare (B.class-map x) (C.include (B.class-map x)
          (B.member x (replace x h))))

      equal : (y : fst Y) → A.Source.Member y → (x : π' 63 D) →
        Member sixteen x → dyadic Y 2 ξ ≡ product x
      equal y b x h = cong (dyadic Y 2) (computes f p y b)
        ∙ sym (pre-four y)
        ∙ R.independent (A.class-map y , A.member y b) (product x , eta x h)

abstract
  all : (x : π' 63 D) → Member sixteen x → dyadic Y 2 ξ ≡ product x
  all x h = T.rec (ST.squash₂ _ _) (λ { (f , p , y , b) → At.equal f p y b x h }) exists

  four : dyadic Y 2 ξ ≡ product μ
  four = all μ member

private
  module A = GroupStr (snd (π'Gr 64 (S₊∙ 64)))
  abstract
    eta-period : dyadic (π'Gr 64 (S₊∙ 64)) 1 ∣ η₆₄ ∣₂ ≡ 1π' 65
    eta-period = cong (∣ η₆₄ ∣₂ A.·_) (sym (A.·IdR ∣ η₆₄ ∣₂))
      ∙ Chart.period 1 _ (first-stem 61) ∣ η₆₄ ∣₂

    last-eta : (x : π' 64 D) → dyadic Y 1 (ST.map (_∘∙ η₆₄) x) ≡ 1π' 65
    last-eta = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      sym (pres· (snd (π'∘∙Hom 64 g)) ∣ η₆₄ ∣₂ ∣ η₆₄ ∣₂)
        ∙ cong (fst (π'∘∙Hom 64 g)) eta-period ∙ pres1 (snd (π'∘∙Hom 64 g))

abstract
  eta-two : (x : π' 64 D) → dyadic Y 1 (ST.map (_∘∙ η₆₄) x) ≡ 1π' 65
  eta-two = last-eta

  period : dyadic Y 3 ξ ≡ 1π' 65
  period = cong (dyadic Y 1) four ∙ last-eta (ST.map (_∘∙ η₆₃) μ)
