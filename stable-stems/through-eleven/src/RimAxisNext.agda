{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxisNext where

private
  module QuaternionicRimNext where
    -- Lift the looped Whitehead square to the two axes. Its mapping cone
    -- models the next James stage after looping, through dimension eight.
    open import Cubical.Foundations.Prelude hiding (Lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (toSuspPointed)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import HopfInvariantOne.Geometry.RelativeLoopShift using
      (loop-fiber-equivalence; fiber-inclusion; loop-fiber-projection)
    open import HopfInvariantOne.Geometry.FiberBaseChangeConnectivity using (module BaseChange)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import QuaternionicAxes
    import FibreConeConnectivity
    open import QuaternionicRim using (Lift; rim; rim-connected)

    module At (v : Lift) where
      σ = fst v

      private
        module F = BaseChange (fst u) (fst b)
        lift-rim : S₊ 6 → fiber (fst d) (pt Y)
        lift-rim z = fst σ z , cong (fst b) (λ i → fst (snd v i) z) ∙ snd (fst rim z)

        abstract
          triangle : F.on-fiber (pt Y) ∘ lift-rim ≡ fst rim
          triangle i z = fst (snd v i) z ,
            compPath-filler' (cong (fst b) (λ j → fst (snd v j) z)) (snd (fst rim z)) (~ i)

          connected : isConnectedFun 8 lift-rim
          connected = isConnectedFunCancel' lift-rim (F.on-fiber (pt Y)) 8
            (F.fiber-connected 9 u-connected _)
            (subst (isConnectedFun 8) (sym triangle) (isConnectedFunSubtr 8 1 _ rim-connected))

      module Cone = FibreConeConnectivity.For 1 7 (fst d) (pt Y) lift-rim
        (isConnectedSubtr 3 1 y-connected) d-connected connected

      open Cone public using (map; map-connected)

-- Collapse the suspended S³ axis. The remaining piece is a Moore
-- space. Its π₁₆ has exponent dividing four and the collapsed axis contributes
-- the zero fifth stable stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪; cofibInl-⋁)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.NineRunExcision using (up; quotient; c-up; cf-up; move-exp)
open import StemSeven.PairCollapse using (exchange)
open import StemSeven.CircleExponents using (Exponent)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SuspendedClasses using (step)
import FibreConeExcision as Excision
import CellExponent
open import SecondStem using (second-stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
private module Better = QuaternionicRimNext
import QuaternionicRim as Lift
import QuaternionicAxes as Axis
import RimSphere as R

private
  open IsGroupHom
  B = S₊∙ 3 ⋁∙ₗ S₊∙ 6
  pr : typ B → S₊ 6
  pr = snd ∘ ⋁↪ {A = S₊∙ 3} {B = S₊∙ 6}
  j : S₊ 3 → typ B
  j = P.inl
  Y = Susp∙ (Susp^' 7 (typ R.W))

module Model (σ : S₊ 6 → typ B)
    (map : P.cofib σ → typ R.W) (onto : isConnectedFun 9 map)
    (loops : isConnected 4 (typ R.W)) where
  private
    X = Susp∙ (Susp^' 7 (P.cofib σ))
    a : S₊ 3 → P.cofib σ
    a x = P.inr (j x)
    i : S₊∙ 11 →∙ X
    i = up 8 a , refl
    g = up 8 (pr ∘ σ)
    F = P.cofib∙ g

    abstract
      projection : (b : typ B) → Iso.fun (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6}) (P.inr b) ≡ pr b
      projection (P.inl _) = refl
      projection (P.inr _) = refl
      projection (P.push tt i) = refl

      base : P.cofib a ≃ P.cofib (pr ∘ σ)
      base = compEquiv (exchange σ j)
        (P.pushoutEquiv _ _ (λ _ → tt) (pr ∘ σ) (idEquiv _) (idEquiv _)
          (isoToEquiv (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6})) refl (funExt (projection ∘ σ)))

      enough : isConnectedFun 7 (fst i)
      enough = isConnectedFunCancel' (fst i) (λ _ → tt) 7
        (isConnected→isConnectedFun 8 (isConnectedSubtr 8 4 (c-up 8 4
          (connectedFunPresConnected 4 {f = map} loops (isConnectedFunSubtr 4 5 map onto)))))
        (isConnected→isConnectedFun 7 (isConnectedSubtr 7 5 (sphereConnected 11)))

      target-connected : isConnected 2 (typ F)
      target-connected = isConnectedCofib 0 {f = g}
        (isConnectedFunCancel' g (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 13 (sphereConnected 14)))
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 14 (sphereConnected 14))))

    module Small = CellExponent.At {S₊∙ 14} 7 g (isConnectedSubtr 8 7 (sphereConnected 14))
    module Pair = Small.Exact 15 10 7 refl (isConnectedSubtr 11 4 (sphereConnected 14)) Small.connected refl
    module E = Excision.Attachment 15 11 6 refl (sphereConnected 11) i enough

    abstract
      target : Exponent 4 (π'Gr 15 E.Y)
      target = move-exp 15 4
        (compEquiv (quotient 8 a base) (invEquiv (quotient 8 (pr ∘ σ) (idEquiv _))))
        target-connected (pt F)
        (Pair.bound 2 2
          (Chart.period 1 _ (second-stem 10))
          (Chart.period 1 _ (first 12))) (pt E.Y)

      source : Exponent 4 (π'Gr 15 X)
      source x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
         ∙ cong (fst h) (isContr→isProp (fifth-stem 4) v _) ∙ pres1 (snd h) })
        (E.kernel _ (homPresℤ· (π'∘∙Hom 15 E.j) x (pos 4) ∙ target _))
        where
        h : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 15 (S₊∙ 11)) (π'Gr 15 X)
        h = π'∘∙Hom 15 i

    f : X →∙ Y
    f = up 8 map , refl
    r = π'∘∙Hom 15 f
    e = step R.Q 9 14 R.connected (3 , refl)
    h = GroupEquiv→GroupHom e

    abstract
      cover : Exponent 4 (π'Gr 15 Y)
      cover x = T.rec (ST.squash₂ _ _) (λ { (u , t) →
        cong (pos 4 ℤ[ π'Gr 15 Y ]·_) (sym t)
        ∙ sym (homPresℤ· r u (pos 4)) ∙ cong (fst r) (source u) ∙ pres1 (snd r) })
        (post-surjective 15 f (cf-up 8 9 map onto) x)

      one : Exponent 4 (π'Gr 15 (Susp∙ (typ R.Q)))
      one = move-exp 15 4 R.quotient (isConnectedSubtr 2 10 (c-up 8 4 loops)) north cover north

  abstract
    bound : Exponent 4 (π'Gr 14 R.Q)
    bound x = sym (retEq (fst e) _)
      ∙ cong (invEq (fst e)) (homPresℤ· h x (pos 4) ∙ one _ ∙ sym (pres1 (snd h)))
      ∙ retEq (fst e) _

abstract
  exponent : Exponent 4 (π'Gr 14 R.Q)
  exponent x = T.rec (ST.squash₂ _ _) (λ v → Model.bound (fst (fst v))
    (Better.At.map v) (Better.At.map-connected v) Axis.y-connected x) Lift.exists
