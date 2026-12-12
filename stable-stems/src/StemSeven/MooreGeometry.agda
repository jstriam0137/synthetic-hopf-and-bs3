{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreGeometry where

-- The circle bundle may be arbitrary. The final map need only be
-- 10-connected, so a ten-dimensional model of the quotient suffices.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereElim)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale)
open import StemSeven.FromThree using (S)
open import StemSeven.MooreTower using (Tower)
open import StemSeven.MooreReadout using (Readout; TowerTest)
open import StemSeven.MooreBottom using (module Pair)

Bundle : {X : Type₀} → (X → typ BT) → Type₀
Bundle {X} b = Σ[ x ∈ X ] pt BT ≡ b x

Represents : {X : Type₀} → (X → L) → Type₀
Represents {X} u = (x : fst S) → T.∥ Σ[ y ∈ (S₊ 9 → X) ] Sphere.value 8 (u ∘ y) ≡ x ∥₁

record Geometry : Type₁ where
  field
    X : Type₀
    read : X → L
    covers : Represents read
    b : X → typ BT
    f : S₊ 3 → S₊ 3
    a : P.cofib f → Bundle b
    tower : Tower
    link : typ (Tower.C tower) → P.cofib a
    connected : isConnectedFun 10 link

abstract
  section : {X : Type₀} (b : X → typ BT) (y : S₊ 9 → X) →
    T.∥ Σ[ z ∈ (S₊ 9 → Bundle b) ] fst ∘ z ≡ y ∥₁
  section b y = Tr.rec T.squash₁ (λ p → T.∣ (λ x → y x , h p x) , refl ∣₁)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
      (pt BT) (b (y (ptSn 9)))))
    where
    P' : S₊ 9 → Type₀
    P' x = pt BT ≡ b (y x)
    h : P' (ptSn 9) → (x : S₊ 9) → P' x
    h = sphereElim 8 {A = P'} (λ x → isOfHLevelPlus 6 (isOfHLevelPath' 3
      (Tr.isOfHLevelTrunc 4) (pt BT) (b (y x))))

private
  module Using (g : Geometry) where
    open Geometry g
    C = typ (Tower.C tower)
    J = Bundle b
    r : J → L
    r = read ∘ fst

    abstract
      represented : (x : fst S) → T.∥ Σ[ y ∈ (S₊ 9 → J) ] Sphere.value 8 (r ∘ y) ≡ x ∥₁
      represented x = T.rec T.squash₁ (λ { (z , p) → T.map
        (λ { (y , q) → y , cong (Sphere.value 8) (funExt λ i →
          cong read (funExt⁻ q i)) ∙ p })
        (section b z) }) (covers x)

      lifts : (y : S₊ 9 → J) → T.∥ Σ[ z ∈ (S₊ 9 → C) ] link ∘ z ≡ P.inr ∘ y ∥₁
      lifts y = T.map (λ h → (λ i → fst (h i)) , funExt λ i → snd (h i))
        (Dim.sphere 9 (λ i → fiber link (P.inr (y i))) (λ i → connected (P.inr (y i))))

      using-read : (u : P.cofib a → L) → ((x : J) → u (P.inr x) ≡ power 4 (r x)) →
        Readout tower
      using-read u e = u ∘ link , λ x → T.rec T.squash₁ (λ { (y , p) → T.map
        (λ { (z , q) → z , cong (Sphere.value 8) (funExt λ i →
          cong u (funExt⁻ q i) ∙ e (y i)) ∙ scale 8 4 (r ∘ y) ∙ cong (pos 4 ℤ[ S ]·_) p })
        (lifts y) }) (represented x)

      done : TowerTest
      done = T.map (λ { (u , e) → tower , using-read u e }) (Pair.factor f a r)

abstract
  reduce : T.∥ Geometry ∥₁ → TowerTest
  reduce = T.rec T.squash₁ Using.done
