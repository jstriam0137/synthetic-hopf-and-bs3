{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenNineBoundary where

-- Apply the four-map Toda identity to W₉, 2, η and η²σ.
-- Every member of the left bracket vanishes on η²σ, and the
-- right bracket contains a primitive 2-primary eleventh class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms

private module NineteenNineProducts where
  -- The full π₁₉(S⁹) annihilates η²σ. On the extra unstable
  -- coordinate use νη² = 0. On μη the product reduces to 12νσ.

  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Algebra.Group.MorphismProperties
  open import OctonionicSquare using (module Tenth)
  import MarkedNullHopf

  private module NineteenMuRight where
    -- The two orders of the η product agree already on S⁹.
    -- Both lifts from S⁷ are involutions, so stabilization detects
    -- equality after their first double suspension.
    open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import StemSeven.JamesCyclicImage using (module Argument)
    open import SuspensionComposition using (raise; module Post)
    open import TenthSuspensions using (A; from-nine)
    open import TenthUnstable using (μη₉; on-candidate)
    open import MuClassification using (Candidate)
    open import MuProduct using (module Right)
    open import SeventhDetection using (lifted; module On; two)
    open import LowProducts using (η)
    import TenthDetection
    open ST using (∣_∣₂)

    private
      module B = Torsion (A 7) (π'-comm 15 {A = S₊∙ 7}) 2 using (group)
      include : GroupHom B.group (A 7)
      include = fst , makeIsGroupHom (λ _ _ → refl)
      project = compGroupHom include Tenth.double
      module Q = Argument (compGroupHom project from-nine) project
        (λ { (x , p) → TenthDetection.reflect x p }) using (transfer)

    module At (c : Candidate) where
      μ₇ = raise 11 2 4 (Candidate.μ₃ c)
      μ₉ = raise 15 6 2 μ₇
      private
        x : fst B.group
        x = fst lifted (On.m c) , two (On.m c)
        y : fst B.group
        y = ∣ μ₇ ∘∙ η 13 ∣₂ , Right.twice (S₊∙ 7) 13 ∣ μ₇ ∣₂
      abstract
        right : μη₉ ≡ ∣ μ₉ ∘∙ η 15 ∣₂
        right = on-candidate c ∙ Q.transfer x y
          (TenthDetection.second-axis c ∙ MarkedNullHopf.Eta.computes c
            ∙ sym (Post.natural 16 15 6 μ₇ 5 ∣ η 13 ∣₂))
          ∙ Post.natural 16 15 6 μ₇ 2 ∣ η 13 ∣₂

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import StableStems.Vanishing using (fifth-stem)
  open import StableSecond using (second-stem)
  open import LowProducts using (module StableRight; η; η²; ν; η·η²)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send; Period)
  open import TenthSuspensions using (A)
  open import TenthUnstable using (nineteen-nine; nine; μη₉; β₉)
  open import SuspensionComposition using (iterate; module Post)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import NullHopf
  import BetaSeven
  import MuClassification

  open ST using (∣_∣₂)
  open IsGroupHom

  k = η² 14 ∘∙ σ 11
  G = π'Gr 27 (S₊∙ 9)
  pre = StableRight.precompose 9 8 (suspMap 26 k) (S₊∙ 9)
  private
    module B = GroupStr (snd G)
    V = π'Gr 27 (S₊∙ 18)
    L = π'Gr 20 (S₊∙ 9)
    earlier = StableRight.precompose 2 15 (η² 15) (S₊∙ 9)
    after = StableRight.precompose 7 12 (σ 12) (S₊∙ 9)
    right = StableRight.precompose 7 12 (σ 12) (S₊∙ 18)

    abstract
      unfolds : (x : fst (A 9)) → fst pre x ≡ fst after (fst earlier x)
      unfolds = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
        (cong (g ∘∙_) (suspend-composite-at 19 26 (η² 14) (σ 11))
          ∙ sym (∘∙-assoc g (η² 15) (σ 12)))

      first : isInKer pre NullHopf.s₉
      first = unfolds _ ∙ cong (fst after)
        (cong (fst earlier) NullHopf.at-nine ∙ cong ∣_∣₂ (∘∙-assoc (σ 0) (ν 11) (η² 15))
          ∙ cong (fst (π'∘∙Hom 20 (σ 0))) (isContr→isProp (fifth-stem 9) ∣ ν 11 ∘∙ η² 15 ∣₂ (1π' 21))
          ∙ pres1 (snd (π'∘∙Hom 20 (σ 0)))) ∙ pres1 (snd after)

      third : isInKer pre β₉
      third = unfolds β₉ ∙ cong (fst after)
        (sym (snd (inverse 2 3 1 1 refl) L (fst earlier β₉) (two β₉))
          ∙ cong (pos 1 ℤ[ L ]·_) (send {n = 3} earlier β₉
            (send {n = 3} Tenth.double BetaSeven.β₁ BetaSeven.three))
          ∙ rUnitℤ· L (pos 1)) ∙ pres1 (snd after)
        where
        two : (x : fst (A 9)) → Period 2 L (fst earlier x)
        two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          send {n = 2} (π'∘∙Hom 20 g) ∣ η² 15 ∣₂ (Chart.period 1 _ (second-stem 15) _)

      product : isInKer right ∣ η 15 ∘∙ η² 15 ∣₂
      product = cong (fst right) (η·η² 13) ∙ homPresℤ· right ∣ ν 13 ∣₂ (pos 12)
        ∙ cong (pos 12 ℤ[ V ]·_) (sym (Post.natural 21 14 11 (ν 7) 6 ∣ σ 6 ∣₂)
          ∙ cong (fst (iterate 21 11 6)) (NullHopf.other-order MarkedNullHopf.full)
          ∙ pres1 (snd (iterate 21 11 6))) ∙ rUnitℤ· _ (pos 12)

      second : isInKer pre μη₉
      second = T.rec (ST.squash₂ _ _) (λ c → let module M = NineteenMuRight.At c in
        unfolds _ ∙ cong (fst after)
          (cong (fst earlier) M.right ∙ cong ∣_∣₂ (∘∙-assoc M.μ₉ (η 15) (η² 15)))
        ∙ cong ∣_∣₂ (∘∙-assoc M.μ₉ (η 15 ∘∙ η² 15) (σ 12))
        ∙ cong (fst (π'∘∙Hom 27 M.μ₉)) product ∙ pres1 (snd (π'∘∙Hom 27 M.μ₉)))
        MuClassification.exists

      mult : (n : ℕ) (u : fst (A 9)) → isInKer pre u → isInKer pre (pos n ℤ[ A 9 ]· u)
      mult n u t = homPresℤ· pre u (pos n) ∙ cong (pos n ℤ[ G ]·_) t ∙ rUnitℤ· G (pos n)

  abstract
    kills : (x : fst (A 9)) → isInKer pre x
    kills x = let i , j , l = invEq (fst nineteen-nine) x in
      cong (fst pre) (sym (secEq (fst nineteen-nine) x) ∙ nine i j l)
      ∙ pres· (snd pre) _ _ ∙ cong₂ B._·_ (mult (fst i) _ (mult 3 _ first))
        (pres· (snd pre) _ _ ∙ cong₂ B._·_ (mult (fst j) _ second) (mult (fst l) _ third)
          ∙ B.·IdR _) ∙ B.·IdR _

open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.Signs using (module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import RimProjection using (complete)
open import ChosenCharts using (module All)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import LowProducts using (module StableRight; η)
open import ThreeByThree using (send; Period)
open import OctonionicSquare using (module OddImage)
open NineteenNineProducts using (k; kills)
open import NineSuspensionKernel using (module W; module Degree)
open import SquareOrder using (module OddSquare)
import NineSpectrumShuffle
import TodaIndeterminacy
import EighteenZetaTest as Z
open ST using (∣_∣₂)
open IsGroupHom

open Degree 26 5 refl public using (X; Y; P; E₉; kernel)
private
  module A = GroupStr (snd X)
  module S = NineSpectrumShuffle.At W.w (degree 16 2) (η 14) k
  module J = TodaIndeterminacy.Spheres (degree 16 2) (η 14) k using (agree)
  U = π'Gr 16 (S₊∙ 9)

  abstract
    twice : Period 2 U ∣ W.w ∣₂
    twice = OddSquare.On.twice 6 32 refl

    first : T.∥ S.L.Left ∥₁
    first = Iso.fun ST.PathIdTrunc₀Iso (source-degree 16 2 W.w ∙ twice)

    two : (x : fst Y) → Period 2 X (fst P x)
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (StableRight.precompose 11 4 g (S₊∙ 9)) ∣ W.w ∣₂ twice

    kill : (x : fst Y) → Z.Before.Member x → isInKer P x
    kill x m = T.rec2 (ST.squash₂ _ _) (λ { p (q , r , e) →
      cong (fst P) (sym e) ∙ sym (GroupTheory.invInv X _)
      ∙ cong A.inv (sym (S.With.shuffle p q r (isConnectedSubtr 3 7 (sphereConnected 9)))
        ∙ kills (S.L.value p q)) ∙ GroupTheory.inv1g X }) first
      (subst (λ z → z) (sym (J.agree x)) m)

  e = All.eleven complete 4
  module C = Chart 503 Y e using (generates; generator; period)
  module O = OddImage (π'-comm 26 {A = S₊∙ 17}) C.generator P (two C.generator) using (read)

  abstract
    detects : (x : fst Y) → ¬ Period 252 Y x → ¬ At.Half Y x
    detects x h (y , p) = h (cong (pos 252 ℤ[ Y ]·_) (sym p)
      ∙ sym (multiply Y y 252 2) ∙ C.period y)

    zero : isInKer P C.generator
    zero = T.rec (ST.squash₂ _ _) (λ { (t , m , p) →
      sym (O.read t (fst (invEq (fst e) t)) (C.generates t) (detects t p)) ∙ kill t m })
      Z.exists₁₇

abstract
  vanishes : (y : fst Y) → isInKer P y
  vanishes y = let q = pos (fst (invEq (fst e) y)) in
    cong (fst P) (sym (C.generates y)) ∙ homPresℤ· P C.generator q
    ∙ cong (q ℤ[ X ]·_) zero ∙ rUnitℤ· X q

  injective : isInjective E₉
  injective x t = T.rec (ST.squash₂ _ _) (λ { (y , p) → sym p ∙ vanishes y }) (kernel x t)
