{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairMoore where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; compEquiv; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
import JamesPair

-- Collapse the suspended lower axis in the loop-space presentation
-- of the rim quotient. In the first two degrees this leaves only
-- a Moore space. All maps below are actual maps of spaces.
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp using (Susp; Susp^'; suspFun; congSuspEquiv)
open import Cubical.HITs.Wedge using (cofibInl-⋁)
open import HopfInvariantOne.Geometry.FiberBaseChangeConnectivity using (module BaseChange)
open import StemSeven.NineRunExcision using (up; quotient; cf-up)
open import StemSeven.PairCollapse using (exchange)
import FibreConeConnectivity
import RimPairConnected as Pairing
import RimDesuspension as D
import RimSphere as R
import QuaternionicAxes as Axis
import QuaternionicRim as Lift
import QuaternionicDegree
open Pairing using (module Pair; F)

V = S₊∙ 10 →∙ F
Target : V → Type₀
Target v = Susp (typ (Pairing.At.C v))
Source = Susp^' 8 (P.cofib D.d)

Model : V → Type₀
Model v = Σ[ g ∈ (S₊ 14 → S₊ 14) ] (abs (degree 14 g) ≡ 2) ×
  (Σ[ f ∈ (P.cofib g → Target v) ] isConnectedFun 17 f)

private
  term : {A : Type₀} → A → Unit
  term _ = tt

abstract
  identify : (v : V) → D.Marked (Pair.j ∘∙ v) → Target v ≃ Source
  identify v mark = compEquiv (congSuspEquiv (Pairing.At.quotient v))
    (compEquiv (invEquiv (quotient 1 a (idEquiv _)))
      (compEquiv (P.pushoutEquiv term (suspFun a) term (up 8 D.d)
        (idEquiv _) (idEquiv _) R.quotient refl (funExt λ x →
          cong (fst R.quotient) (funExt⁻ mark x) ∙ secEq R.quotient (up 8 D.d x)))
        (quotient 8 D.d (idEquiv _))))
    where
    a : S₊ 10 → typ R.Q
    a = fst (Pair.j ∘∙ v)

private
  -- The second coordinate of an axis lift has absolute degree two.
  degree-up : (g : S₊ 6 → S₊ 6) → degree 6 g ≡ degree 14 (up 8 g)
  degree-up g = degreeSusp 6 g ∙ degreeSusp 7 (up 1 g) ∙ degreeSusp 8 (up 2 g)
    ∙ degreeSusp 9 (up 3 g) ∙ degreeSusp 10 (up 4 g) ∙ degreeSusp 11 (up 5 g)
    ∙ degreeSusp 12 (up 6 g) ∙ degreeSusp 13 (up 7 g)

module Axes (v : Lift.Lift) where
  open Axis using (u; b; d; B; Y; y-connected; d-connected; u-connected)
  open Lift using (rim; rim-connected)
  σ = fst (fst v)
  private
    module Change = BaseChange (fst u) (fst b)
    lift-rim : S₊ 6 → fiber (fst d) (pt Y)
    lift-rim z = σ z , cong (fst b) (λ i → fst (snd v i) z) ∙ snd (fst rim z)
    abstract
      triangle : Change.on-fiber (pt Y) ∘ lift-rim ≡ fst rim
      triangle i z = fst (snd v i) z ,
        compPath-filler' (cong (fst b) (λ j → fst (snd v j) z)) (snd (fst rim z)) (~ i)

      connected : isConnectedFun 8 lift-rim
      connected = isConnectedFunCancel' lift-rim (Change.on-fiber (pt Y)) 8
        (Change.fiber-connected 9 u-connected _)
        (subst (isConnectedFun 8) (sym triangle) (isConnectedFunSubtr 8 1 _ rim-connected))

    module Map = FibreConeConnectivity.For 1 7 (fst d) (pt Y) lift-rim
      (isConnectedSubtr 3 1 y-connected) d-connected connected
    pr = fst Axis.π₂
    j : S₊ 3 → typ B
    j = P.inl
    a : S₊ 3 → P.cofib σ
    a x = P.inr (j x)

    abstract
      projection : (z : typ B) → Iso.fun (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6}) (P.inr z) ≡ pr z
      projection (P.inl _) = refl
      projection (P.inr _) = refl
      projection (P.push tt i) = refl

      base : P.cofib a ≃ P.cofib (pr ∘ σ)
      base = compEquiv (exchange σ j)
        (P.pushoutEquiv _ _ term (pr ∘ σ) (idEquiv _) (idEquiv _)
          (isoToEquiv (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6})) refl (funExt (projection ∘ σ)))

      left : Map.map ∘ a ≡ D.d
      left = funExt λ x → cong (fst b)
        (cong (_∙ fst Axis.unit x) (snd Axis.other) ∙ sym (lUnit _))

    induced : P.cofib a → P.cofib D.d
    induced = P.Pushout→ term a term D.d (idfun _) (idfun _) Map.map refl left
    enough : isConnectedFun 9 induced
    enough = isConnectedPushout→ term a term D.d (idfun _) (idfun _) Map.map refl left
      8 isConnectedId isConnectedId Map.map-connected

  g = up 8 (pr ∘ σ)
  compare : P.cofib g ≃ Susp^' 8 (P.cofib a)
  compare = quotient 8 (pr ∘ σ) (invEquiv base)

  abstract
    weight : abs (degree 14 g) ≡ 2
    weight = cong abs (sym (degree-up (pr ∘ σ))) ∙ QuaternionicDegree.degree-two v

    model : (w : V) → D.Marked (Pair.j ∘∙ w) → Model w
    model w mark = g , weight , invEq e ∘ up 8 induced ∘ fst compare ,
      isConnectedComp _ _ 17 (isEquiv→isConnected _ (snd (invEquiv e)) 17)
        (isConnectedComp _ _ 17 (cf-up 8 9 induced enough) (isEquiv→isConnected _ (snd compare) 17))
      where
      e : Target w ≃ Source
      e = identify w mark

abstract
  exists : T.∥ Σ[ v ∈ V ] (isConnectedFun 13 (fst (Pair.f v))) × Model v ∥₁
  exists = T.map2 (λ { (v , p) a →
    v , Pairing.At.improve v (D.accurate (Pair.j ∘∙ v) p) , Axes.model a v p }) D.marked Lift.exists
