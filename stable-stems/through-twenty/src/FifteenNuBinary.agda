{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenNuBinary where

module Signs where
  -- The two ν actions on π₆₁(S⁴⁶). Transport the left action
  -- by three suspensions so that both products live on S⁴⁶.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; -π')
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (raise; iterate; module Along; module Post)
  open import JoinInterchange using (normalize-many)
  open import ReadSuspensions using (on-map)
  import StemSeven.EtaPre as Pre
  import GradedInterchange as Sign
  import IndexedSuspensions as I
  open ST using (∣_∣₂)

  module At (ν : S₊∙ 7 →∙ S₊∙ 4) where
    ν₆₀ = raise 6 3 56 ν
    ν₄₃ : S₊∙ 46 →∙ S₊∙ 43
    ν₄₃ = raise 6 3 39 ν
    X = Stem.G 15 29
    Y = Stem.G 18 26
    up = iterate 60 42 3
    post = π'∘∙Hom 60 ν₄₃
    left = compGroupHom post up
    right = Pre.With.At.by ν₆₀ (S₊∙ 46)

    private
      module A = Stem 15
      module Swap (g : S₊∙ 56 →∙ S₊∙ 41) = Sign.Square.Raised 6 3 55 40 ν g refl refl refl refl
        (fst (Along.ordinary 6 3 56 ν)) (fst (Along.ordinary 6 3 41 ν)) refl refl
        (normalize-many 6 3 57 ν) (normalize-many 6 3 42 ν)
      after = π'∘∙Hom 63 (raise 6 3 42 ν)
      E = iterate 55 40 5
      abstract
        down : (x : fst X) → Σ[ y ∈ π' 56 (S₊∙ 41) ] fst E y ≡ x
        down x = fst (fst (A.stabilize 24)) y ,
          sym (I.Classes.unpack 60 45 (fst (fst (A.stabilize 29)) y)
            (fst E (fst (fst (A.stabilize 24)) y)) (I.through 15 24 5 y))
            ∙ secEq (fst (A.stabilize 29)) x
          where
          y : fst (A.G 0)
          y = invEq (fst (A.stabilize 29)) x

        on-suspensions : (y : π' 56 (S₊∙ 41)) → fst right (fst E y) ≡ -π' 63 (fst left (fst E y))
        on-suspensions = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong (fst right) (on-map 55 40 5 g) ∙ Swap.negative-sign g 533 refl
            ∙ cong (-π' 63) (cong (fst after) (sym (on-map 55 40 8 g))
              ∙ sym (Post.natural 60 45 42 ν₄₃ 3 (fst E ∣ g ∣₂)))

    abstract
      interchange : (x : fst X) → fst right x ≡ -π' 63 (fst left x)
      interchange x = let y , p = down x in
        cong (fst right) (sym p) ∙ on-suspensions y ∙ cong (-π' 63) (cong (fst left) p)

module Shuffle where
  -- The left action of ν on ⟨σ, 2σ, 120ι⟩ factors through
  -- 120 times a class in ⟨ν, σ, 2σ⟩. This vanishes in the
  -- binary quotient, which has exponent eight.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import CyclicDyadic using (module Powers)
  open import SuspensionComposition using (raise; iterate; module Post)
  open import ReadSuspensions using (on-map)
  open import HopfWitnesses using (ν; σ; σ₄₆)
  open import RhoChoice using (ρ; g; member)
  open import NuStarPrimary using (A; module P)
  import NuStarEight
  import MarkedNullHopf
  import IndexedSuspensions as I
  import TodaArithmetic
  open ST using (∣_∣₂)
  open IsGroupHom
  open Signs.At ν public using (X; Y; ν₄₃; post; up; left; right; interchange)

  module Adjacent = TodaArithmetic.Action.At ν₄₃ σ₄₆ g 120 (isConnectedSubtr 3 41 (sphereConnected 43))
  read = compGroupHom right P.binary
  private
    module U = GroupStr (snd A)
    a = raise 6 3 7 ν
    b = raise 14 7 6 σ
    p = π'∘∙Hom 52 ν₄₃
    q = compGroupHom up P.binary

    abstract
      first : ν₄₃ ≡ raise 13 10 32 a
      first = I.Maps.unpack 45 42 ν₄₃ (raise 13 10 32 a) (I.combine 6 3 7 32 ν)

      second : fst (iterate 20 13 32) ∣ b ∣₂ ≡ ∣ σ₄₆ ∣₂
      second = on-map 20 13 32 b ∙ cong ∣_∣₂ (sym
        (I.Maps.unpack 52 45 σ₄₆ (raise 20 13 32 b) (I.combine 14 7 6 32 σ)))

      null : T.∥ Adjacent.J.L.Left ∥₁
      null = Iso.fun ST.PathIdTrunc₀Iso
        (cong (fst p) (sym second)
          ∙ cong (λ z → fst (π'∘∙Hom 52 z) (fst (iterate 20 13 32) ∣ b ∣₂)) first
          ∙ sym (Post.natural 20 13 10 a 32 ∣ b ∣₂)
          ∙ cong (fst (iterate 20 10 32)) MarkedNullHopf.opposite
          ∙ pres1 (snd (iterate 20 10 32)))

      period : (x : fst A) → pos 120 ℤ[ A ]· x ≡ U.1g
      period x = multiply A x 15 8 ∙ cong (pos 15 ℤ[ A ]·_)
        (Powers.read A 3 x ∙ NuStarEight.exponent x) ∙ rUnitℤ· A (pos 15)

    module Test = Adjacent.To q (λ v _ → period (fst q v))

  abstract
    bracket : (x : fst X) → Adjacent.J.R.InBracket x → isInKer read x
    bracket x b = cong (fst P.binary) (interchange x)
      ∙ presinv (snd P.binary) (fst left x)
      ∙ cong U.inv (Test.vanishes null x b) ∙ GroupTheory.inv1g A

    vanishes : isInKer read ρ
    vanishes = bracket ρ member

-- The ν-action on stem fifteen vanishes on the entire binary
-- summand. In fact its image on the integral group has trivial
-- binary projection. For ηκ use ην = 0, and for ρ use the shuffle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; -π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import StableStems.Range using (module Stem)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (module Split)
open import DyadicPowers using (natural)
open import HopfWitnesses using (η₆₀; ν₆₁)
open import FifteenPrimary using (K; L; exponent) renaming (module Sphere to S)
open import RhoOrder using (ρ; binary; long)
open import NuStarPrimary using (A; module P)
open Shuffle public using (X; Y; post; up; left; right; interchange; read)
open import FourteenStable using (κ)
open import FifteenMark using (ηκ)
import NuStarEight
import FifteenLongAxis as Axis
import FifteenBinary as Base
import FourteenBinary
import EtaSuspensionBridge
import VanishingClient
import PrimaryObservation
import CyclicAxes
open ST using (∣_∣₂)
open IsGroupHom

ρ₂ : fst X
ρ₂ = fst S.put binary

private
  module D = Split K L X S.chart
  abstract
    halves : Op.Halves L
    halves x = T.∣ invEq (fst Base.Result.twice) x ,
      Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst Base.Result.twice) x)) ∣₁

  module O = PrimaryObservation.Along.Observe S.binary (D.divides halves)
    read 3 (λ x → NuStarEight.exponent (fst read x))
  act = compGroupHom S.put read
  chosen = Axis.marked binary long
  module M = CyclicAxes.With 30 0 (fst chosen)
  module On = M.Map act

  abstract
    factor : (x : fst X) → fst act (fst S.binary x) ≡ fst read x
    factor = O.factor S.put (λ y → cong fst (retEq (fst S.chart) (y , Op.1g L)))

    eta : (x : π' 60 (S₊∙ 46)) → isInKer right (ST.map (_∘∙ η₆₀) x)
    eta = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (∘∙-assoc u η₆₀ ν₆₁)
        ∙ cong (fst (π'∘∙Hom 63 u)) (isContr→isProp (VanishingClient.fourth 54)
          ∣ η₆₀ ∘∙ ν₆₁ ∣₂ (1π' 64))
        ∙ pres1 (snd (π'∘∙Hom 63 u))

    first : isInKer act M.left
    first = cong (fst act) (Axis.first binary long) ∙ factor ρ ∙ Shuffle.vanishes

    second : isInKer act M.right
    second = cong (fst act) (snd chosen) ∙ factor (fst (fst (Stem.stabilize 15 29)) ηκ)
      ∙ cong (fst read) (cong (fst (fst (Stem.stabilize 15 29))) (sym FourteenBinary.eta)
        ∙ EtaSuspensionBridge.at-stable κ)
      ∙ cong (fst P.binary) (eta (fst (fst (Stem.stabilize 14 30)) κ)) ∙ pres1 (snd P.binary)

    zero : (k : fst K) → isInKer act k
    zero k = On.second first second k ∙ rUnitℤ· A (pos (M.j k))

  module H = Stem 18
  e = compGroupEquiv (compGroupEquiv (H.step 23) (H.step 24)) (H.step 25)

abstract
  projected : (x : fst X) → isInKer read x
  projected x = sym (factor x) ∙ zero (fst S.binary x)

  by-nu : (k : fst K) → isInKer right (fst S.put k)
  by-nu k = sym (P.read (fst f k) T.∣ 6 , sym (natural f 6 k)
      ∙ cong (fst f) (exponent k) ∙ pres1 (snd f) ∣₁)
    ∙ cong (fst P.put) (zero k) ∙ pres1 (snd P.put)
    where
    f : GroupHom K Y
    f = compGroupHom S.put right

  nu-by : (k : fst K) → isInKer post (fst S.put k)
  nu-by k = sym (retEq (fst e) v) ∙ cong (invEq (fst e))
    (sym (GroupTheory.invInv Y (fst up v)) ∙ cong (-π' 63)
      (sym (interchange x) ∙ by-nu k) ∙ GroupTheory.inv1g Y ∙ sym (pres1 (snd up)))
    ∙ retEq (fst e) (1π' 61)
    where
    x : fst X
    x = fst S.put k
    v : fst (H.G 23)
    v = fst post x

  ρ₂ν : fst right ρ₂ ≡ 1π' 64
  ρ₂ν = by-nu binary

  νρ₂ : fst post ρ₂ ≡ 1π' 61
  νρ₂ = nu-by binary
