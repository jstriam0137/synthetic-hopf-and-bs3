{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongCircleTest where

-- A map out of the Moore pair extends through the next two cells.
-- Incidence eight is invertible on both relevant groups of the
-- iterated loop fibre. Nullity can then be reflected through S¹⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isOfHLevelPlus')
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; sphereElim)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.TorsionTransfer using (inverse)
open import TorusSmallRestriction using (BT)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import HigherStems.ScalarComposition using (pinchMultiple-class; target-degree)
open import TenthSuspensions using (A; E₁₀; onto-ten)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
open import CellObstruction using (module Pair; Null)
open import TripleSphereFibre using (X; Y; three; Period)
open import TripleSphereExact using (nine; up; Scale)
open import TripleSphereAction using (post; degree)
open import TripleConeTest using (C)
import CircleLongMap
open ST using (∣_∣₂)

private
  abstract
    -- All of π₂₁(S¹¹) desuspends, even outside the stable range.
    scale : Scale 20
    scale x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      subst (λ u → fst (TripleSphereFibre.F.A→B 20) u ≡ pos 3 ℤ[ A 11 ]· u) e (step v) })
      (onto-ten x)
      where
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
      step : (v : fst (A 10)) → fst (TripleSphereFibre.F.A→B 20) (fst E₁₀ v)
        ≡ pos 3 ℤ[ A 11 ]· fst E₁₀ v
      step = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        cong (ST.map (_∘∙ suspMap 19 v))
          (degree 10 ∙ pinchMultiple-class 10 3 (idfun∙ _))
        ∙ target-degree v 3

    X₁₄ : Period 9 14 X
    X₁₄ = up 9 4 14 (nine 18 (post 8 1) (post 9 0))

    Y₁₄ : Period 9 14 Y
    Y₁₄ = up 9 5 14 (nine 19 (post 9 0) scale)

  S = S₊ 15
  F : L → Type₀
  F y = pt BT ≡ b y
  abstract
    circle : (y : L) (g : S → L) → (λ _ → y) ≡ g → (u : (s : S) → F (g s)) →
      (s : S) → Path R (g s , u s) (g (ptSn 15) , u (ptSn 15))
    circle y g = J (λ h _ → (u : (s : S) → F (h s)) →
      (s : S) → Path R (h s , u s) (h (ptSn 15) , u (ptSn 15)))
      (λ u s → cong (y ,_) (sphereElim 14 {A = λ a → u a ≡ u (ptSn 15)}
        (λ _ → isOfHLevelPlus' {n = 13} 2 (isOfHLevelPath' 2 (isOfHLevelPath' 3
          (hLevelEM ℤAbGroup 2) _ _) _ _)) refl s))

module At (t : Model) where
  open Model t using (earlier; a₁₅; a₁₆; read; connected)
  open Long earlier using (a₁₃; a₁₄)
  B = P.cofib a₁₃
  D = P.cofib a₁₅

  i : B → D
  i x = P.inr (P.inr x)
  to-R : D → R
  to-R x = read (P.inr x)
  project : D → L
  project = fst ∘ to-R

  abstract
    extend : (h : B → typ Y) →
      T.∥ Σ[ k ∈ (D → typ Y) ] ((x : B) → k (i x) ≡ h x) ∥₁
    extend h = T.rec T.squash₁ (λ { (p , d) →
      Pair.both {X} 13 a₁₄ a₁₅ p 8 9 d (inverse 9 8 8 7 refl) X₁₄ Y₁₄ h })
      (Model.pointed t)

    covers : isConnectedFun 17 to-R
    covers = isConnectedComp read P.inr 17
      (isConnectedFunSubtr 17 1 read connected)
      (inrConnected 17 (λ _ → tt) a₁₆ (isConnected→isConnectedFun 17 (sphereConnected 16)))

    at-point : (g : S → D) (y : L) → ((s : S) → project (g s) ≡ y) →
      T.∥ ((s : S) → g s ≡ g (ptSn 15)) ∥₁
    at-point g y p = T.map (λ lift → λ s → fst (lift s))
      (Dim.sphere 15 (λ s → fiber (cong to-R) (h s)) λ s → isConnectedCong 16 to-R covers (h s))
      where
      h : (s : S) → to-R (g s) ≡ to-R (g (ptSn 15))
      h = circle y (project ∘ g) (sym (funExt p)) (snd ∘ to-R ∘ g)

    reflect : (g : S → D) → Null (project ∘ g) → Null g
    reflect g = T.rec T.squash₁ λ { (y , p) → T.map
      (λ h → g (ptSn 15) , funExt h) (at-point g y (funExt⁻ p)) }

  module Earlier = CircleLongMap.On earlier

  Detects : (typ C → typ Y) → (typ C → L) → Type₀
  Detects w h = (g : S → typ C) → Null (h ∘ g) → Null (w ∘ g)

  module With (m : typ C → B) (w : typ C → typ Y) (k : B → typ Y) (e : k ∘ m ≡ w) where
    abstract
      detects : Detects w (project ∘ i ∘ m)
      detects g z = T.rec2 T.squash₁ (λ { (u , r) (x , q) →
        T.∣ u x , funExt (λ y → sym (funExt⁻ e (g y))
          ∙ sym (r (m (g y))) ∙ cong u (funExt⁻ q y)) ∣₁ })
        (extend k) (reflect (i ∘ m ∘ g) z)

  abstract
    factor : (w : typ C → typ Y) → T.∥ Σ[ h ∈ (typ C → L) ] Detects w h ∥₁
    factor w = T.rec T.squash₁ (λ { (a , d) →
      T.rec T.squash₁ (λ { (m , p) →
        T.map (λ { (k , e) → project ∘ i ∘ m , With.detects m w k e })
          (Earlier.With.At.factors a d m p w) })
        (Earlier.With.extend-bottom a d) }) Earlier.B.based

abstract
  factor : (w : typ C → typ Y) → T.∥ Σ[ h ∈ (typ C → L) ]
    ((g : S₊ 15 → typ C) → Null (h ∘ g) → Null (w ∘ g)) ∥₁
  factor w = T.rec T.squash₁ (λ t → At.factor t w) stages
