{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCubicWitness where

-- Compare the same bracket in two coordinates: its James boundary
-- is twice a primitive seventh-stem value, up to left variation,
-- and its realization factors through α₁ on the right.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.HITs.Sn using (S₊∙)

private module AdjunctionPrecomposition where
  -- Compare precomposition by a suspension before and after each of
  -- the two sphere adjunctions used by the James boundary.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
  import StemSeven.JamesReading as J
  import StemSeven.EtaPre as Pre
  import AdditiveAdjunction
  import EtaAdjointBoundary
  open J using (module M)

  module Adj = AdditiveAdjunction.On.At using (adj)

  L = Ω (S₊∙ 5)
  r = Ω→ M.read
  down : (n : ℕ) → π' (suc (suc n)) M.stage → π' (suc n) (Ω M.stage)
  down n = Iso.fun (fst (Adj.adj M.stage n))

  abstract
    natural : (n : ℕ) (u : π' (suc (suc n)) M.stage) →
      Iso.fun (fst (Adj.adj L n)) (fst (π'∘∙Hom (suc n) M.read) u)
      ≡ fst (π'∘∙Hom n r) (down n u)
    natural n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ x → Ω→∘ M.read u (fst (toSuspPointed (S₊∙ (suc n))) x)))

  module With {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    ea = suspMap m a
    eb = suspMap (suc m) ea
    first = Pre.With.At.by a (Ω L)
    second = Pre.With.At.by ea L
    third = Pre.With.At.by eb (S₊∙ 5)
    back = Iso.inv (fst (Adj.adj L (suc n)))
    value = Iso.fun (fst (M.InDegree.adj (suc (suc n))))
    private
      abstract
        realizes : (x : π' (suc (suc (suc n))) L) →
          Iso.fun (fst (M.InDegree.adj (suc (suc m)))) (fst second x) ≡ fst third (value x)
        realizes = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
          (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)
            ∙ cong (botᵣ {A = M.X} (suc (suc (suc n))) f ∘∙_) (Pre.With.to-normal eb))

    abstract
      lift : (x : π' (suc (suc n)) (Ω L)) (y : π' (suc (suc (suc m))) M.stage) →
        fst first x ≡ fst (π'∘∙Hom (suc m) r) (down (suc m) y) →
        fst third (value (back x)) ≡ fst (M.InDegree.realize (suc (suc m))) y
      lift x y p = sym (realizes (back x)) ∙ cong (Iso.fun (fst (M.InDegree.adj (suc (suc m)))))
        (isoFunInjective (fst (Adj.adj L (suc m))) _ _
          (EtaAdjointBoundary.With.down ea L (back x)
           ∙ cong (fst first) (Iso.sec (fst (Adj.adj L (suc n))) x)
           ∙ p ∙ sym (natural (suc m) y)))

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import StemSeven.JamesReading using (module M)
open import FifthRimGenerator using (K)
open import RimShift using (G; F; J₂; module V; module Hi)
open import RimAttachingLift using (input; Origin; obtain; a; b; module Adj; module R)
open import RimResidueBasis using (d; module L; Primitive; basis)
import RimPrimitive as P
import RimLeftVariation as W
import HigherStems.Toda as Toda
module B = AdjunctionPrecomposition
import TodaFixedRight
import MooreIncidence
open IsGroupHom

module Lift = B.With b using (back; first; lift; third; value)
right = Lift.third
module X = GroupStr (snd F)
Fibre = S₊∙ 10 →∙ M.Q.fib

Witness : Fibre → Type₀
Witness v = Σ[ z ∈ fst K ] Σ[ y ∈ fst J₂ ] Σ[ u ∈ fst W.V ]
  Primitive z × isInIm right (fst V.realize y) ×
    ((fst W.pre u X.· (pos 2 ℤ[ F ]· fst (π'∘∙Hom 16 v) z)) ≡ fst Hi.δ y)

private
  module A = GroupStr (snd (π'Gr 16 (Ω B.L)))
  r = boundary M.bottom
  two = degree 9 2
  c = const∙ (S₊∙ 10) (Ω B.L)
  t = B.Adj.adj B.L 9

  point : {Y : Pointed₀} (f : Y →∙ S₊∙ 10) → c ∘∙ f ≡ const∙ _ _
  point f = ΣPathP (refl , sym (rUnit refl))

  abstract
    change : (v : Fibre) (z : fst K) →
      fst (π'∘∙Hom 16 (v ∘∙ two)) z ≡ pos 2 ℤ[ F ]· fst (π'∘∙Hom 16 v) z
    change v = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (∘∙-assoc v two u)
      ∙ cong (fst (π'∘∙Hom 16 v)) (MooreIncidence.Action.scale 8 15 (1 , refl) {2}
          two (pos 2 , refl , sym (pinchMultiple-class 9 2 (idfun∙ _))) ∣ u ∣₂)
      ∙ homPresℤ· (π'∘∙Hom 16 v) ∣ u ∣₂ (pos 2)

  module At (v : Fibre) (z : fst K) (nz : Primitive z)
      (x : input) (o : Origin ∣ v ∣₂ x)
      (l : L.LeftNull) (q : L.RightNull) (e : L.value (l , q) ≡ z) where
    f = Adj.down 9 x
    g = v ∘∙ two
    p = snd (snd o)
    module U = Toda.Bracket f a b using (value)
    module S = TodaFixedRight.Compare f d a b r g using (send)
    module T₀ = TodaFixedRight.Compare f d a b B.r c using (send)
    h = U.value (p , q)
    y = Iso.inv (fst (Adj.adj 16)) h
    abstract
      first : ∣ r ∘∙ f ∣₂ ≡ ∣ g ∘∙ d ∣₂
      first = fst o ∙ cong (pos 3 ℤ[ P.H ]·_) (sym (source-degree 9 2 v))
        ∙ sym (source-degree 9 3 g)

      second : ∣ B.r ∘∙ f ∣₂ ≡ ∣ c ∘∙ d ∣₂
      second = sym (B.natural 9 ∣ x ∣₂)
        ∙ cong (Iso.fun (fst t)) (isoFunInjective (fst R.adj) ∣ M.read ∘∙ x ∣₂ (1π' 11)
            (fst (snd o) ∙ sym (pres1 (snd R.adj))))
        ∙ pres1 (snd t) ∙ sym (cong ∣_∣₂ (point d))

      agreement : B.down 16 y ≡ h
      agreement = Iso.sec (fst (Adj.adj 16)) h

      realized : isInIm right (fst V.realize y)
      realized = T.map (λ { (w , m) → Lift.value (Lift.back w) , Lift.lift w y
        (sym (A.·IdR _) ∙ cong (fst Lift.first w A.·_)
           (sym (cong ∣_∣₂ (point (L.representative l q))))
         ∙ m ∙ cong (fst (π'∘∙Hom 16 B.r)) (sym agreement)) })
        (T₀.send second p l q)

      witness : T.∥ Witness v ∥₁
      witness = T.map (λ { (u , m) → z , y , u , nz , realized ,
        cong (fst W.pre u X.·_) (sym (cong (fst (π'∘∙Hom 16 g)) e ∙ change v z))
          ∙ m ∙ cong (fst (π'∘∙Hom 16 r)) (sym agreement) }) (S.send first p l q)

abstract
  exists : (v : Fibre) (z : fst P.V) → fst P.p ∣ v ∣₂ ≡ fst P.E z → T.∥ Witness v ∥₁
  exists v w e = T.rec2 T.squash₁ (λ { (z , l , nz) (x , o) →
    T.rec T.squash₁ (λ { ((p , q) , h) → At.witness v z nz x o p q h }) l })
    basis (obtain ∣ v ∣₂ w e)
