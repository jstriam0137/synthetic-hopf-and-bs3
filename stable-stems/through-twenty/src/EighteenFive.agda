{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFive where

-- The length-five word obstruction controls the gap between the
-- third and fifth spheres. The fourfold suspension-image estimate
-- and the regular double suspension to S⁷ then settle the fifth.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)

private module EighteenFourthImage where
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _∸_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Pushout as P
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)

  -- Evaluating a circle-bundle representative after suspension factors
  -- E⁴ through the fivefold suspension of the twenty-skeleton.
  open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
  open import StemSeven.NineRunExcision using (up; compose)
  open import StemSeven.ProjectiveExtension using (L; module Sphere)
  open import StemSeven.SphereAction using (module Read)
  open import SuspensionComposition using (iterate; module Along)
  open import TenIncidence using (Model; stages; module On)
  open import TenthCircleSuspended using (S)
  import TenthCircleSuspended as V
  import CircleReach
  import ScalarDivision
  import SuspendedClasses

  G = π'Gr 20 (S₊∙ 3)
  E = iterate 20 2 4

  private
    eval : Susp L → S₊ 3
    eval north = north
    eval south = north
    eval (merid u i) = u i

    abstract
      unbased : (v : S₊ 20 → L) → Sphere.value 19 v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
      unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
        Read.pointed 19 (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
          (botᵣ {A = S₊∙ 2} 20 (v , p)) (eval ∘ suspFun v , refl)
          (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
          (v (ptSn 20)) refl))

  module Via {X : Type₀} (h : X → L)
      (reach : (x : fst G) → T.∥ Σ[ v ∈ (S₊ 20 → X) ] Sphere.value 19 (h ∘ v) ≡ x ∥₁) where
    f : S X →∙ S₊∙ 7
    f = up 4 (eval ∘ suspFun h) , refl
    send = π'∘∙Hom 24 f

    abstract
      check : (v : S₊ 20 → X) →
        fst send ST.∣ (up 5 v , refl) ∣₂ ≡ fst E (Sphere.value 19 (h ∘ v))
      check v = sym (cong (fst E) (unbased (h ∘ v))
        ∙ Along.computes 20 2 4 (eval ∘ suspFun (h ∘ v) , refl)
        ∙ SuspendedClasses.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
          (Along.ordinary 20 2 4 (eval ∘ suspFun (h ∘ v) , refl))
          (f ∘∙ (up 5 v , refl))
          (cong (λ w → up 4 (eval ∘ w)) (compose 1 h v)
            ∙ compose 4 (eval ∘ suspFun h) (suspFun v)))

      factors : (x : fst G) → isInIm send (fst E x)
      factors x = T.map (λ { (v , p) → ST.∣ (up 5 v , refl) ∣₂ , check v ∙ cong (fst E) p }) (reach x)

  H = π'Gr 24 (S₊∙ 7)
  module D = ScalarDivision.At H (π'-comm 23 {A = S₊∙ 7}) 5

  private
    module At (s : Model) where
      module A = On s
      module R = Via (fst ∘ A.read) (CircleReach.From.reach 17 A.read A.connected)

      abstract
        divide : (x : fst G) → D.Has (fst E x)
        divide x = T.rec T.squash₁ (λ { (v , t) → subst D.Has t (D.along R.send (V.On.divide s) v) })
          (R.factors x)

  abstract
    divide : (x : fst G) → D.Has (fst E x)
    divide x = T.rec T.squash₁ (λ s → At.divide s x) stages

private module FiveDoubleFinite where
  -- The length-five word obstruction one step above FiveDoubleNext.
  -- Finite generation of π₂₂ and π₂₃ of S⁵ makes the last comparison
  -- usable even without arbitrary coefficients in that degree.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; GroupIso→GroupHom)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupPath)
  open import RelativeMultiple using (Divisible)
  open import GeneratedFrames using (Generated)
  open import PrimaryVanishing using (Free; module At)
  open import DivisibleExtension using (quotient)
  open import MultipleLift using (Divides)
  open import FiveResidual using (j; Y; F)
  open import LengthFive using () renaming (module F to Word)
  open import LengthFiveClear using (Period)
  open import FiveDoubleCore using (module U; gap; high)
  open import FiniteBoundaryDivision using (Ab)
  import FiveFiniteResidual as Row
  import FiniteBoundaryDivision
  import BoundaryDivision

  module From
    (p : Free 5 (π'Gr 18 (S₊∙ 3)))
    (q : Divisible 5 (π'Gr 19 (S₊∙ 3)))
    (g₀ : Generated (Ab 20 (S₊∙ 5))) (g₁ : Generated (Ab 21 (S₊∙ 5)))
    (h : Divisible 5 (π'Gr 21 (S₊∙ 5))) (b : Free 5 (π'Gr 21 (S₊∙ 5))) where
    module A = U.At 19 using (E; e; transfer)
    module B = U.At 20 using (e)
    private
      module M = BoundaryDivision.At j 5 16 using (lift-boundary)
      module D = FiniteBoundaryDivision.At j 3 16
        (subst Generated (fst (AbGroupPath _ _) (GroupIso→GroupEquiv A.e)) g₀)
        (subst Generated (fst (AbGroupPath _ _) (GroupIso→GroupEquiv B.e)) g₁) p q
        (quotient 5 (GroupIso→GroupHom A.e)
          (λ x → T.∣ Iso.inv (fst A.e) x ,
            Iso.sec (fst A.e) x ∣₁) h)
        (At.via 5 (GroupIso→GroupEquiv A.e) b)

    abstract
      previous : Free 5 (π'Gr 18 F)
      previous = D.previous

      divide : isContr (fst (π'Gr 19 Y)) → isContr (fst (π'Gr 20 Y)) →
        T.∥ Row.Comparison Y ∥₁ → Divisible 5 (π'Gr 19 F)
      divide lo up w x = T.rec T.squash₁ (λ { (τ , a , u) →
        D.Along.divide τ (isConnectedFunCancel' (fst τ) (λ _ → tt) 4
          (isConnected→isConnectedFun 5 high)
          (isConnected→isConnectedFun 4 (Word.S.connected refl)) (pt Y)) lo up a u x }) w

      division : Divisible 5 (π'Gr 19 F) → Divides 5 A.E
      division v = A.transfer 5 (M.lift-boundary v (λ x _ → previous x))

private module FiveHopfExtension where
  -- The 25th cohomology group of the mod-five cone vanishes for
  -- arbitrary coefficients. Only π₂₄ of its Moore skeleton is needed.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (invEquiv)
  open import Cubical.Foundations.Isomorphism using (Iso)
  import Cubical.Data.Nat
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as PT
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StemSeven.NineRunExcision using (move-exp)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.Third using (third-stem)
  open import StableSecond using (second-stem)
  open import HigherStems.ScalarComposition using (source-degree)
  open import TripleCriterion using (higher)
  open import CellObstruction using (pointed)
  open import FiveHopfCone
  import FiveConeClearance as M
  import ConeEdge
  import MooreOrientation
  import MooreCyclic
  import MooreGap
  import LongMoorePairs
  open IsGroupHom

  private
    module A = ConeEdge.At 21 20 μ∙ bottom fibres
    module B = A.In 23 (16 , refl)
    module N = MooreCyclic.Model 19 5 using (Y; g; mark)
    module D = MooreGap.At 19 5 21 (17 , refl) (16 , refl) (17 , refl) (16 , refl) using (gap)
    w = j ∘∙ ι
    shift : A.Y ≡ T
    fst (shift i) = typ T
    snd (shift i) = snd A.j (~ i)

    abstract
      nullK : (n : Cubical.Data.Nat.ℕ) → isConnected 23 (typ (S₊∙ n)) → isContr (π' n K)
      nullK n a = 1π' n , ST.elim (λ _ → ST.isSetPathImplicit) λ f → sym (pointed f
        PT.∣ pt K , funExt (λ z → cong (Tr.rec (Tr.isOfHLevelTrunc 23) (fst f))
          (isContr→isProp a Tr.∣ z ∣ₕ Tr.∣ pt (S₊∙ n) ∣ₕ) ∙ snd f) ∣₁)

      raw : isContr (π' 25 A.Y)
      raw = 1π' 25 , λ y → PT.rec (ST.squash₂ _ _) (λ { (v , t) →
        sym (pres1 (snd (A.L.A→B 24))) ∙ cong (fst (A.L.A→B 24))
          (isContr→isProp (nullK 25 (isConnectedSubtr 23 3 (sphereConnected 25))) _ v) ∙ t })
        (B.lifts (λ v _ → isContr→isProp (nullK 24 (isConnectedSubtr 23 2 (sphereConnected 24))) v _) y)

      gap : isContr (π' 24 N.Y)
      gap = D.gap 2 24 (inverse 5 2 3 1 refl) (inverse 24 5 5 1 refl)
        (Chart.period 1 _ (second-stem 17)) (Chart.period 23 _ (third-stem 16))

      moore : isContr (π' 24 M.X)
      moore = 1π' 24 , λ x → PT.rec (ST.squash₂ _ _) (λ e →
        sym (move-exp 23 1 (invEquiv e)
          (isConnectedSubtr 2 3 (LongMoorePairs.bottom 16 (fst N.g))) (pt N.Y)
          (λ _ → isContr→isProp gap _ _) (pt M.X) x) ∙ GroupStr.·IdR (snd (π'Gr 23 M.X)) x)
        (MooreOrientation.At.orient 20 4 N.g N.mark)

      lifts : PT.∥ w ∘∙ M.d ≡ const∙ _ T ∥₁
      lifts = Iso.fun ST.PathIdTrunc₀Iso
        (source-degree 20 5 w ∙ Chart.period 4 _ chart ST.∣ w ∣₂)

  abstract
    twenty-five : isContr (π' 25 T)
    twenty-five = subst (λ Y → isContr (π' 25 Y)) shift raw

  private
    module At (q : w ∘∙ M.d ≡ const∙ _ T) where
      module E = M.Over T connected chart next w (sym mark) high q
      module R = E.C.In 23 (16 , refl) using (lifts)
      abstract
        clearance : isConnected 27 (typ E.C.Y)
        clearance = higher E.C.Y 24 (E.clearance₂ last) (1π' 25 , λ y →
          PT.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (E.C.L.A→B 24)))
            ∙ cong (fst (E.C.L.A→B 24)) (isContr→isProp twenty-five _ v) ∙ t })
            (R.lifts (λ v _ → isContr→isProp moore v _) y))

  abstract
    clear : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 25 ∥₂)
    clear A = PT.rec isPropIsContr (λ q → At.E.Maps.vanishes q 26 (At.clearance q) (EM∙ A 25)
      (isConnectedSubtr 24 2 (isConnectedEM {G' = A} 25)) (hLevelEM A 25)) lifts

open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import FiveDoubleCore using (gap)
open import LengthFiveClear using (Period)
open import MultipleLift using (Divides)
open import FiveResidual using (F)

import FiveHopfCone as Cone
module More = FiveHopfExtension
import FiveFiniteResidual as Row
import DoubleImageDivision
module E = EighteenFourthImage
import FiniteCancellation
import OddWordRange as W
import SeventeenUnstableGenerated as G
import EighteenUnstableGenerated as H
import SeventeenThirdBound
import SeventeenThirdPrimes
import SixteenThirdFive
import SeventeenOddPrimes
import SeventeenUnstableOdd
import EighteenAway

private
  module A = FiveDoubleFinite.From SixteenThirdFive.free SeventeenThirdPrimes.five
    G.five H.five SeventeenOddPrimes.Five.five (SeventeenUnstableOdd.five 2)
  module B = W.At 17 2 5 tt using (E²; divides)
  module D = DoubleImageDivision.At (S₊∙ 3) 18 5 using (test)

  abstract
    period : Period
    period = Chart.period 23 _ (third-stem 0)

abstract
  boundary : Divisible 5 (π'Gr 19 F)
  boundary = A.divide (gap 19 Cone.last) (gap 20 More.twenty-five)
    (Row.exists period Cone.all Cone.all-next More.clear)

  previous : Divides 5 A.A.E
  previous = A.division boundary

  divide : Divisible 5 (π'Gr 22 (S₊∙ 5))
  divide = D.test (π'-comm 23 {A = S₊∙ 7}) B.E²
    (B.divides (W.three (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl)))
    SeventeenThirdBound.five boundary E.divide

  five : Free 5 (π'Gr 22 (S₊∙ 5))
  five = FiniteCancellation.At.cancel (G.F.G 18) 5 H.five divide

open EighteenAway.Middle 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl) five public
