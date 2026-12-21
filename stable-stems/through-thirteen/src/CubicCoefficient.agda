{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicCoefficient where

-- A specified multiple of the attaching class. The stable comparison
-- kills 80 times the sum. The exponent 30 lowers this factor to 10.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
import Cubical.Algebra.Group.Instances.Int
open import Cubical.Data.Int using (ℤ; pos; isSetℤ)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Sn.Multiplication
import Cubical.HITs.Wedge
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import SevenLowPeriods using (nine)
open import StemSeven.TorsionTransfer using (module Torsion)
import BetaOne
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import UnstableClient using (twelve-five; double-injective)
open import BS3OctonionicProjection using (projection; spherical)
open import StemSeven.JamesDescent using (double)
open import HigherStems.ScalarComposition using (degree)
open import ThirdSquare using (Good; exists)
open import ThirdCyclic using (H; read; cyclic; t)
open import CubicDegreeSystems using (module At; module Value; γ)
open import CubicTerminal using (outer; middle; member; shuffle)
open import FreeCell using (axis; injective)
import StemSeven.JamesReading as J
import StemSeven.Parity as P
import HigherStems.TodaNullVariation as Variation
import ThirdRealization as Real
import ThirdShuffle
import ThirdPrimitive
import RimTen as R
import CubicStableNull
import TodaFibreDegree
open IsGroupHom

private
  module X = GroupStr (snd H)
  module D = Adj (S₊∙ 4) 10
  A = π'Gr 11 (S₊∙ 5)
  module Y = GroupStr (snd A)

pair : fst H
pair = outer X.· middle

w : fst H
w = pos 10 ℤ[ H ]· pair

private
  module AtSquare (c : Good) where
    module L = At c
    module U = Real.At (Good.a c) (Good.raised c)
    abstract
      post : pos 80 ℤ[ Real.H ]· fst Real.stable (fst Real.evaluate pair) ≡ 1π' 16
      post = U.post (outer , Variation.SameLeftClass.member L.y U.y γ (degree 9 3)
        L.same-stage outer (member c)) (middle , Value.on-stage c)

  opaque
    eighty : pos 80 ℤ[ A ]· fst Real.evaluate pair ≡ 1π' 12
    eighty = double-injective _ (P.On.mono projection spherical (fst double _)
      (homPresℤ· Real.stable (fst Real.evaluate pair) (pos 80)
       ∙ T.rec (ST.squash₂ _ _) AtSquare.post exists))

    ten : (x : fst A) → pos 80 ℤ[ A ]· x ≡ 1π' 12 → pos 10 ℤ[ A ]· x ≡ 1π' 12
    ten x e = sym (Y.·IdR _) ∙ cong (pos 10 ℤ[ A ]· x Y.·_) (sym e)
      ∙ sym (distrℤ· A x (pos 10) (pos 80)) ∙ multiply A x 3 30
      ∙ cong (pos 3 ℤ[ A ]·_) (Chart.period 29 A twelve-five x) ∙ rUnitℤ· A (pos 3)

    ker : isInKer read w
    ker = isoFunInjective (fst D.adj) _ _ (homPresℤ· Real.evaluate pair (pos 10)
      ∙ ten _ eighty ∙ sym (pres1 (snd D.up)))

    single : isProp (Σ[ i ∈ ℤ ] w ≡ fst axis i)
    single u v = Σ≡Prop (λ _ → X.is-set _ _)
      (isInjective→isMono axis injective {fst u} {fst v} (sym (snd u) ∙ snd v))

multiple : Σ[ i ∈ ℤ ] w ≡ i ℤ[ H ]· t
multiple = T.rec single (λ u → u) (cyclic w ker)

abstract
  pre : isInKer ThirdShuffle.precompose w
  pre = homPresℤ· ThirdShuffle.precompose pair (pos 10)
    ∙ cong (pos 10 ℤ[ ThirdShuffle.G ]·_) shuffle ∙ rUnitℤ· ThirdShuffle.G (pos 10)

-- The suspended square detects that the integer is a unit modulo
-- three. In the fibre of the bottom inclusion, it cannot be the
-- projection of any element killed by three.
private
  abstract
      connected : isConnected 3 (typ J.stage)
      connected = connectedFunPresConnected 3 {f = fst J.read-word}
        (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
        (isConnectedFunSubtr 3 9 _ J.M.read-connected)

      low : isConnectedFun 3 (fst R.b)
      low = isConnectedFunSubtr 3 5 _ (inrConnected 8 (λ _ → tt)
        (Cubical.HITs.Wedge.fold⋁ ∘ J.J₂.W) (isConnected→isConnectedFun _
          (isConnectedRetractFromIso 8 (Cubical.HITs.Sn.Multiplication.IsoSphereJoin 3 3)
            (sphereConnected 7))))

  module B = TodaFibreDegree.On 9 {X = S₊∙ 4} (fst R.b) connected low
  open B using (K; F; enter; proj; δ)
  module O = ThirdPrimitive.Obstruction δ proj (π'-comm 8 {A = F}) B.projects

  Z = π'Gr 8 (S₊∙ 3)
  module C = GroupStr (snd K)
  scale = Torsion.scale K (π'-comm 8 {A = F}) 10

  module Detect (c : Good) where
    module M = B.Terminal (At.f c) γ 3
    z = ∣ Good.a c ∘∙ BetaOne.α₁ 1 ∣₂

    opaque
      fixed : pos 10 ℤ[ Z ]· z ≡ z
      fixed = cong (GroupStr._·_ (snd Z) z)
        (multiply Z z 3 3 ∙ cong (pos 3 ℤ[ Z ]·_) (nine z) ∙ rUnitℤ· Z (pos 3))
        ∙ GroupStr.·IdR (snd Z) z

      excludes : (v : fst K) → fst proj v ≡ ∣ At.f c ∘∙ γ ∣₂ →
        (u : fst K) → pos 3 ℤ[ K ]· u ≡ C.1g → ¬ (fst proj u ≡ fst proj (fst scale v))
      excludes v p u h e = Good.nonzero c (R.reflect u h z (e
        ∙ homPresℤ· proj v (pos 10)
        ∙ cong (pos 10 ℤ[ π'Gr 9 (S₊∙ 4) ]·_) (p ∙ cong (ST.map (_∘∙ γ)) (At.same c)
          ∙ CubicStableNull.Low.square c)
        ∙ sym (homPresℤ· R.E z (pos 10)) ∙ cong (fst R.E) fixed))

      scaled : (v : fst K) → pos 3 ℤ[ K ]· v ≡ fst δ outer →
        pos 3 ℤ[ K ]· fst scale v ≡ fst δ w
      scaled v p = sym (homPresℤ· scale v (pos 3))
        ∙ cong (fst scale) (p ∙ sym (C.·IdR _) ∙ cong (fst δ outer C.·_) (sym (B.zero Value.middle))
          ∙ sym (pres· (snd δ) outer middle)) ∙ sym (homPresℤ· δ pair (pos 10))

      indivisible : (x : fst H) → ¬ (w ≡ pos 3 ℤ[ H ]· x)
      indivisible x e = T.rec isProp⊥ (λ { (v , p , q) →
        O.indivisible w (fst scale v) (scaled v q) (excludes v p) x e })
          (M.lift-value outer (member c))

abstract
  indivisible : (x : fst H) → ¬ (w ≡ pos 3 ℤ[ H ]· x)
  indivisible x e = T.rec isProp⊥ (λ c → Detect.indivisible c x e) exists

  prime-to-three : (j : ℤ) → ¬ (fst multiple ≡ pos 3 ℤ[ Cubical.Algebra.Group.Instances.Int.ℤGroup ]· j)
  prime-to-three j p = indivisible (fst axis j) (snd multiple ∙ cong (fst axis) p
    ∙ homPresℤ· axis j (pos 3))
