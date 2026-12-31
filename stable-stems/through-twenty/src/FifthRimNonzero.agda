{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimNonzero where

-- A product on the right by α₁(16) on S⁵ lies outside the image from S⁴.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module FifthCubicDescent where
  -- The seventh-stem instance of the cubic descent criterion.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StableStems.Range using (module Stem)
  open import RelativeMultiple using (Killed)
  open import CubicJamesDescent using (module Degree)
  import FifthCubicBridge

  private module D = Degree 14
  open D public using (J₂; module V; K; A; Z₀)
  Period = Killed 240 K

  private
    e = compGroupEquiv (Stem.step 7 1) (compGroupEquiv (Stem.step 7 2) (Stem.step 7 3))
    abstract
      onto : isSurjective D.E
      onto x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁

      divide : D.Cover 3
      divide h a s t = FifthCubicBridge.On.By.J.divide-ten h a s t

  module By = D.By 4 refl onto 80 3 (inverse 3 80 2 53 refl) divide

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading using (module M)

private module FifthRimLine where
  -- Compare the two cofiber coordinates of the third attaching map.
  -- The bottom coordinate vanishes after projection to S⁴. The
  -- shifted coordinate detects precisely the primitive seventh stem
  -- on a lift whose S⁴ projection is a nonzero suspension from S³.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import Cubical.Data.Empty
  open import Cubical.HITs.Susp using (north; suspFun)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; GroupEquiv; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Range using (module Stem)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import RimReadout using (F; K; D; H; r; j; E)
  open FifthCubicDescent using (J₂; module V)
  import RimReadout
  import RimRetraction as Axis
  import StemSeven.EtaPre as Pre

  import TernaryRimLine
  open IsGroupHom
  open ST using (∣_∣₂)

  private module Degree = TernaryRimLine.Degree 14 using (module At; Detects; shift)
  open Degree public using (Detects)
  open TernaryRimLine public using (p)

  Primitive : fst K → Type₀
  Primitive z = (x : fst K) → ¬ (z ≡ pos 3 ℤ[ K ]· x)

  module At (δ : GroupHom J₂ F) (δ₀ : GroupHom (π'Gr 10 M.stage) H)
    (natural : (a : S₊∙ 16 →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap 15 a) M.stage) x)
      ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
    (zero : (x : π' 11 M.stage) → isInKer p (fst δ₀ x))
    (e : GroupEquiv (ℤGroup/ 240) K)
    (base : Axis.fold north ≡ north) (w : S₊∙ 10 →∙ M.Q.fib)
    (mark : Axis.fold ∘ suspFun (fst (j ∘∙ w)) ≡ idfun _)
    (v : S₊∙ 10 →∙ M.Q.fib) (detects : Detects ∣ v ∣₂) where
    private
      module A = GroupStr (snd D)
      shift = fst (Stem.step 7 0)
      abstract
        onto : isSurjective Degree.shift
        onto v = T.∣ invEq shift v , secEq shift v ∣₁

      module L = Degree.At δ δ₀ natural zero 239 80 refl e (snd (fst (Stem.step 7 1))) onto
        base w mark v detects using (axis; f; products; small; test; test-period)
      ℓ = L.test
    open L public using (f; products; small)

    abstract
      axis : (z : fst K) → Primitive z →
        ¬ isInKer ℓ (fst (π'∘∙Hom 16 v) z)
      axis z t = L.axis z (λ dies → t (pos 27 ℤ[ K ]· z)
        (sym (snd (inverse 80 3 27 1 refl) K z dies) ∙ sym (multiply K z 27 3) ∙ multiply K z 3 27))

      descend : (x : fst J₂) → isInKer V.realize x → isInKer f x
      descend = FifthCubicDescent.By.descend (Chart.period 239 K e) f small products

      equal : (x y : fst J₂) → isInKer δ y → fst V.realize y ≡ fst V.realize x → isInKer f x
      equal x y k r = sym (A.·IdR _) ∙ cong (fst f x A.·_) (sym
        (presinv (snd f) y ∙ cong A.inv (cong (fst ℓ) k ∙ pres1 (snd ℓ)) ∙ GroupTheory.inv1g D))
        ∙ sym (pres· (snd f) x (X.inv y))
        ∙ descend (x X.· X.inv y) (pres· (snd V.realize) x (X.inv y)
          ∙ cong₂ Y._·_ (sym r) (presinv (snd V.realize) y) ∙ Y.·InvR _)
        where
        module X = GroupStr (snd J₂)
        module Y = GroupStr (snd (π'Gr 18 (S₊∙ 5)))

      live : (z : fst K) → Primitive z → (x : fst J₂) →
        (pos 8 ℤ[ F ]· (pos 32 ℤ[ F ]· fst (π'∘∙Hom 16 v) z)) ≡ fst δ (pos 128 ℤ[ J₂ ]· x) →
        (y : fst J₂) → isInKer δ y → ¬ (fst V.realize y ≡ fst V.realize x)
      live z t x q y k r = axis z t (sym (snd (inverse 3 256 1 85 refl) D (fst ℓ u)
        (L.test-period u)) ∙ A.·IdR _ ∙ sym (homPresℤ· ℓ u (pos 256))
        ∙ cong (fst ℓ) (multiply F u 8 32 ∙ q) ∙ homPresℤ· f x (pos 128)
        ∙ cong (pos 128 ℤ[ D ]·_) (equal x y k r) ∙ rUnitℤ· D (pos 128))
        where
        u : fst F
        u = fst (π'∘∙Hom 16 v) z

open import Cubical.Foundations.Isomorphism using (isoFunInjective)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-injective)
open import UnstableClient using (eleven-five; nine-three)
open import ThreeByThree using (send)
open import MarkedSeventh using (seventh-stem)
open import RimShift using (J₂; module Bound; module Lo; module Hi; module V; E₄)
open import RimCubicWitness using (Fibre; right)
import RimPrimitive as P
import ThirdSquare as Square
import BetaOne
import RimAxisReduction
import RimRetraction
import RimDesuspension

open IsGroupHom

Outside = Σ[ u ∈ π' 16 (S₊∙ 5) ] ¬ isInIm E₄ (fst right u)

private
  module A = M.InDegree 9
  G = π'Gr 10 (S₊∙ 5)
  module B = GroupStr (snd G)
  susp = compGroupHom P.E (suspMapπ'Hom {A = S₊∙ 4} 9)

  abstract
    liftable : (x : fst P.V) → isInIm P.p (fst P.E x)
    liftable x = M.Q.Ker-A→B⊂Im-fib→A 9 (fst P.E x)
      (post-injective 9 M.read M.read-connected (fst (M.Q.A→B 9) (fst P.E x))
        (isoFunInjective (fst A.adj) _ (1π' 10)
          (A.realize-bottom (fst P.E x) ∙ zero ∙ sym (pres1 (snd A.adj)))))
      where
      y : fst G
      y = fst susp x
      zero : y ≡ B.1g
      zero = sym (B.·IdR y) ∙ cong (y B.·_) (sym (Chart.period 1 G eleven-five y))
        ∙ send {n = 3} susp x (Chart.period 2 P.V nine-three x)

  module By (x : fst P.V) (nz : ¬ (x ≡ 1π' 9)) where
    abstract
      hit : (v : Fibre) → fst P.p ∣ v ∣₂ ≡ fst P.E x → T.∥ Outside ∥₁
      hit v t = T.rec T.squash₁ (λ { (z , y , prim , m , q) →
        T.rec T.squash₁ (λ { (u , r) → T.rec T.squash₁ (λ point → T.map
          (λ { (w , mark) → u , T.rec Empty.isProp⊥ λ { (c , k) → FifthRimLine.At.live Hi.δ Lo.δ Bound.natural Lo.zero
            (seventh-stem 1) point w (RimRetraction.marked (RimDesuspension.Pair.j ∘∙ w) mark)
            v test z prim y q (fst (M.Q.A→B 17) c) (Hi.killed c)
            (V.realize-bottom c ∙ k ∙ r) } }) RimDesuspension.marked) RimRetraction.choose }) m })
        (RimAxisReduction.Axis.realize v x t)
        where
        test : FifthRimLine.Detects ∣ v ∣₂
        test g h a b s = P.At.For.detects b x nz (s ∙ t) g h a

      read : T.∥ Outside ∥₁
      read = T.rec T.squash₁ (λ { (v , t) → all v t }) (liftable x)
        where
        all : (y : fst P.H) → fst P.p y ≡ fst P.E x → T.∥ Outside ∥₁
        all = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) hit

abstract
  outside : T.∥ Outside ∥₁
  outside = T.rec T.squash₁ (λ m → By.read ∣ Square.Good.a m ∘∙ BetaOne.α₁ 1 ∣₂
    (Square.Good.nonzero m)) Square.exists

Witness = Σ[ u ∈ π' 16 (S₊∙ 5) ] ¬ isInKer right u

abstract
  exists : T.∥ Witness ∥₁
  exists = T.map (λ { (v , t) → v , λ p → t T.∣ 1π' 18 , pres1 (snd E₄) ∙ sym p ∣₁ }) outside

  -- The same lift defines higher secondary products on S⁵.
  suspended : (x : fst P.V) → isInIm P.p (fst P.E x)
  suspended = liftable
