{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSixOdd where

-- The unique Hopf-invariant-two class on S⁶ splits H₆ after doubling.
-- Every input in π₂₁(S¹¹) is suspended, so the unstable right
-- composition formula suffices.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module OddDoublingSection where
  -- For a short exact segment A → G → Y with Y of exponent six,
  -- a doubling section of the second arrow splits its odd part.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (Comm; two; module Torsion; module At)
  import StemSeven.Cyclic120
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import TwelveCoordinates as Coordinates using (C₃; Y₀)
  import ProductLift
  open IsGroupHom

  module Split {A G Y : Group₀} (a : Comm A) (c : Comm G)
    (u : GroupHom A G) (f : GroupHom G Y)
    (monic : isInjective u)
    (kill : (x : fst A) → isInKer f (fst u x))
    (cover : (x : fst G) → isInKer f x → isInIm u x)
    (e : GroupEquiv Y₀ Y)
    (s : GroupHom Y G) (read : (y : fst Y) → fst f (fst s y) ≡ pos 2 ℤ[ Y ]· y) where

    module J = Coordinates.At e using (exponent; j; mono-three; third; three-axis)
    module X = Torsion A a 15 using (group; scale)
    module Z = Torsion G c 15 using (group; scale)

    private
      module B = GroupStr (snd G)
      module V = GroupStr (snd Y)
      inc : GroupHom Z.group G
      inc = fst , makeIsGroupHom λ _ _ → refl
      h = compGroupHom inc f
      k = At.restriction a c u 15
      t = compGroupHom J.j (compGroupHom s (Torsion.scale G c 2))

    section : GroupHom C₃ Z.group
    fst section i = fst t i , multiply G (fst t i) 5 3
      ∙ cong (pos 5 ℤ[ G ]·_) (send {n = 3} t i (StemSeven.Cyclic120.Chart.period 2 C₃ idGroupEquiv i))
      ∙ rUnitℤ· G (pos 5)
    snd section = makeIsGroupHom λ i j → kerGroup≡ Z.scale (pres· (snd t) i j)

    abstract
      reads : (i : fst C₃) → fst h (fst section i) ≡ fst J.j i
      reads i = homPresℤ· f (fst s (fst J.j i)) (pos 2)
        ∙ cong (pos 2 ℤ[ Y ]·_) (read (fst J.j i)) ∙ snd (two 1) Y (fst J.j i) (J.third i)

      exponent : ((x : fst A) → Period 30 A x) → (x : fst G) → Period 60 G x
      exponent exp x = multiply G x 30 2 ∙ cong (pos 30 ℤ[ G ]·_) split
        ∙ pres· (snd (Torsion.scale G c 30)) z v
        ∙ cong₂ B._·_ thirty (multiply G v 5 6
          ∙ cong (pos 5 ℤ[ G ]·_) (send {n = 6} s (fst f x) (J.exponent (fst f x))) ∙ rUnitℤ· G (pos 5))
        ∙ B.·IdL _
        where
        y z v : fst G
        y = pos 2 ℤ[ G ]· x
        v = fst s (fst f x)
        z = y B.· B.inv v
        split : y ≡ z B.· v
        split = sym (B.·IdR y) ∙ cong (y B.·_) (sym (B.·InvL v)) ∙ B.·Assoc y (B.inv v) v
        zero : isInKer f z
        zero = pres· (snd f) y (B.inv v) ∙ cong₂ V._·_ (homPresℤ· f x (pos 2))
          (presinv (snd f) v ∙ cong V.inv (read (fst f x))) ∙ V.·InvR _
        thirty : Period 30 G z
        thirty = T.rec (B.is-set _ _) (λ { (w , p) → cong (pos 30 ℤ[ G ]·_) (sym p)
          ∙ send {n = 30} u w (exp w) }) (cover z zero)

    private
      injects : isInjective k
      injects i q = kerGroup≡ X.scale (monic (fst i) (cong fst q))

      exact : (x : fst Z.group) → isInKer h x → isInIm k x
      exact (x , q) r = T.map (λ { (w , p) →
        (w , monic (pos 15 ℤ[ A ]· w)
          (homPresℤ· u w (pos 15) ∙ cong (pos 15 ℤ[ G ]·_) p ∙ q)) , kerGroup≡ Z.scale p }) (cover x r)

      image : (x : fst Z.group) → isInIm (compGroupHom section h) (fst h x)
      image (x , q) = let p = J.three-axis (fst f x) (send {n = 15} f x q)
        in T.∣ fst p , reads (fst p) ∙ snd p ∣₁

      module L = ProductLift.Split (λ i j → kerGroup≡ Z.scale (c (fst i) (fst j))) h section k
        (λ i r → J.mono-three i (sym (reads i) ∙ r)) injects (λ i → kill (fst i)) exact image
        using (chart)

    chart : GroupEquiv (DirProd C₃ X.group) Z.group
    chart = L.chart

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (abs)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import CriticalHopfParity using (module RankOneKernel)
open import UnstableClient using (eleven-six)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (Period)
open import FifteenFifthMono using (injective)
open import TenthUnstable using (twenty-one-eleven)
open import SixRestriction using (encode; u; one; letter)
open import GroupEquivalenceDescent using (equiv-set)

import JamesDifferential
import SelectedJamesPairs
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SixHopfParity using (I₁₁; id₁₁; module L; module At)
open import FifteenSixExact using (A₅; A₆; Y; E₅; H; module On)
open import TenthSuspensions using (E₁₀; onto-ten)
import StemSeven.EtaPre as Pre
import SixJames
open S using (∣_∣₂)

open IsGroupHom

b = π'-comm 18 {A = S₊∙ 5}
c = π'-comm 19 {A = S₊∙ 6}
module Odd = Torsion A₆ c 15
module Bottom = Torsion A₅ b 15 using (group)

private
  A = π'Gr 10 (S₊∙ 6)
  read = GroupEquiv→GroupHom eleven-six
  degree = GroupEquiv→GroupHom (invGroupEquiv (degree-basis 10))
  twice = pos 2 ℤ[ I₁₁ ]· id₁₁
  after : fst A → GroupHom Y A₆
  after = S.rec isSetGroupHom (π'∘∙Hom 20)

  abstract
    two : fst degree twice ≡ pos 2
    two = homPresℤ· degree id₁₁ (pos 2)
      ∙ cong (pos 2 ℤ[ ℤGroup ]·_)
        (cong (fst degree) (sym (degree-basis-at-one 10)) ∙ retEq (fst (degree-basis 10)) (pos 1))

    mono : isInjective read
    mono x z = sym (retEq (fst eleven-six) x) ∙ cong (invEq (fst eleven-six))
      (z ∙ sym (pres1 (snd read))) ∙ retEq (fst eleven-six) _

module Over (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    module With (w : S₊∙ 11 →∙ S₊∙ 6)
      (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
      s = π'∘∙Hom 20 w
      Test : fst Y → Type₀
      Test y = fst (H h) (fst s y) ≡ pos 2 ℤ[ Y ]· y

      abstract
        suspended : (x : π' 20 (S₊∙ 10)) → Test (fst E₁₀ x)
        suspended = S.elim (λ _ → S.isSetPathImplicit) λ u →
          let f = Pre.With.At.by u (S₊∙ 11)
          in L.Right.natural 19 9 u h ∣ w ∣₂
            ∙ cong (fst f) q ∙ homPresℤ· f id₁₁ (pos 2)
            ∙ cong (pos 2 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap 19 u)))

        full : (y : fst Y) → Test y
        full y = T.rec (S.squash₂ _ _) (λ { (v , t) → subst Test t (suspended v) }) (onto-ten y)

    initial = L.H h 9
    test = compGroupHom initial degree

    abstract
      detects : isInjective initial
      detects x z = T.rec (S.squash₂ _ _) (λ { (w , t) → mono x (RankOneKernel.On.reflect
        A read test (λ y a → cong (fst test) (mono y a) ∙ pres1 (snd test)) w
        (λ q → snotz (cong abs (sym two ∙ sym (cong (fst degree) t) ∙ q))) x
        (cong (fst degree) z ∙ pres1 (snd degree))) }) (At.twice h p)

      transfer : (w : fst A) → fst initial w ≡ twice →
        (y : fst Y) → fst (H h) (fst (after w) y) ≡ pos 2 ℤ[ Y ]· y
      transfer = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _))
        With.full

    w = JamesDifferential.Mono.liftOnce initial detects twice (At.twice h p)
    module J = On h p using (annihilate; exact)
    module Split = OddDoublingSection.Split {A₅} {A₆} {Y} b c E₅ (H h) injective J.annihilate J.exact
      twenty-one-eleven (after (fst w)) (transfer (fst w) (snd w)) using (chart; exponent)

  chart : GroupEquiv (C 3 ⊕ Bottom.group) Odd.group
  chart = Split.chart

  bound : ((y : fst A₅) → Period 30 A₅ y) → (x : fst A₆) → Period 60 A₆ x
  bound = Split.exponent

private
  module James = SelectedJamesPairs.At.With 3 encode one u letter using (module Value)
  module Selected = James.Value equiv-set Over.chart using (value)

basis : GroupEquiv (C 3 ⊕ Bottom.group) Odd.group
basis = Selected.value

abstract
  upper : ((y : fst A₅) → Period 30 A₅ y) → (x : fst A₆) → Period 60 A₆ x
  upper exp x = T.rec (S.squash₂ _ _) (λ v → Over.bound (fst v) (snd v) exp x) SixJames.extension
