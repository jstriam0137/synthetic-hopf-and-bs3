{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DegreeTwoReflect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SeventhFactor as Top
import StemSeven.SeventhBoundary as Bound
import StemSeven.ConeFactor as F
import StemSeven.NineRunLift as Cell
import StemSeven.ConeBoundary as D
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as M
import Cubical.Homotopy.EilenbergMacLane.Base as Em
import StemThree.SphericalModTwoReadout as Read
open import StemSeven.CupIteration using (gen; red; link; nonzero; point)
open import StemSeven.DegreeTwoCell using (Twice; module U)
import StemSeven.DegreeTwoCell as Two
import StemSeven.CubeSuspension as S
open import StemSeven.DegreeTwoEven using (module Detect)

private
  module DegreeTwoLoop where
    -- Reduction of the top integral class on the cone is nonzero:
    -- otherwise the mod-two generator on the source sphere extends
    -- to the old skeleton, where it factors through a degree-two map.

    open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability
      using (cup-loop; cup-loop-equivalence)

    open Detect using (E)
    module General {A Y : Type₀} (o : Y) (c : E ≃ (o ≡ o))
      (u : S₊ 7 → E) (f : coHomK 8 → Y) (path : f (0ₖ 8) ≡ o)
      (l : (x : S₊ 7) → sym path ∙∙ cong f (Kn→ΩKn+1 7 Tr.∣ x ∣ₕ) ∙∙ path ≡ fst c (u x))
      (y : S₊ 7 → A) where
      w : P.cofib y → Y
      w = f ∘ S.On.up 6 (S₊ 7) Tr.∣_∣ₕ ∘ collapse
      module Null (H : w ≡ (λ _ → o)) where
        p : f (0ₖ 8) ≡ o
        p i = H i (P.inl tt)
        q : (a : A) → f (0ₖ 8) ≡ o
        q a i = H i (P.inr a)
        edge : (x : S₊ 7) → fst c (u x) ≡ sym path ∙∙ (p ∙∙ refl ∙∙ sym (q (y x))) ∙∙ path
        edge x = sym (l x) ∙ cong (λ b → sym path ∙∙ b ∙∙ path)
          (doubleCompPath-filler refl (cong w (P.push x)) refl
            ∙ λ i → (λ j → p (i ∧ j)) ∙∙ (λ j → H i (P.push x j)) ∙∙ (λ j → q (y x) (i ∧ ~ j)))
        g : A → E
        g a = invEq c (sym path ∙∙ (p ∙∙ refl ∙∙ sym (q a)) ∙∙ path)
        eq : g ∘ y ≡ u
        eq = funExt λ x → cong (invEq c) (sym (edge x)) ∙ retEq c (u x)

      abstract
        extend : w ≡ (λ _ → o) → Σ[ g ∈ (A → E) ] g ∘ y ≡ u
        extend H = Null.g H , Null.eq H

-- Reduction of the top integral class on the cone is nonzero:
-- otherwise the mod-two generator on the source sphere extends
-- to the old skeleton, where it factors through a degree-two map.

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import HopfInvariantOne.Geometry.CircleSuspensionStability
  using (cup-loop; cup-loop-equivalence)

open Detect using (E)

private
  abstract
    loop : (x : S₊ 7) → refl ∙∙ cong (red 7) (Kn→ΩKn+1 7 Tr.∣ x ∣ₕ) ∙∙ refl ≡
       fst (cup-loop-equivalence 7) (gen 6 x)
    loop x = sym (doubleCompPath-filler refl (cong (red 7) (Kn→ΩKn+1 7 Tr.∣ x ∣ₕ)) refl)
      ∙ link 6 Tr.∣ x ∣ₕ

module On (e : Enhanced) (y : S₊ 7 → Cell.On.X₇ e) (d : Twice (collapse ∘ y)) where
  open Cell.On e using (X₇)
  open Two.On e y d using (C; μ; choose)
  private
    w : C → EM ℤ/2 8
    w = red 7 ∘ S.On.up 6 (S₊ 7) Tr.∣_∣ₕ ∘ collapse
    abstract
      impossible : w ≡ (λ _ → Em.0ₖ 8) → ⊥
      impossible H =
        let f , eq = DegreeTwoLoop.General.extend (Em.0ₖ 8) (cup-loop-equivalence 7) (gen 6) (red 7) refl loop y H
        in T.rec isProp⊥ (λ { (g , a) → Detect.even (collapse ∘ y) d g (gen 6) (nonzero 6)
          (cong (_∘ y) (sym a) ∙ eq) })
          (Top.At.To.lift-top e f (Em.0ₖ 7) (isConnectedEM {G' = ℤ/2} 7))

    nz : ¬ ST.∣ w ∣₂ ≡ M.0ₕ 8
    nz q = T.rec isProp⊥ impossible
      (Iso.fun (ST.PathIdTrunc₀Iso {a = w} {b = λ _ → Em.0ₖ 8}) q)

  abstract
    reflect : (x : coHom 8 C) → ST.map (red 7 ∘_) x ≡ M.0ₕ 8 → x ≡ 0ₕ 8
    reflect x p = T.rec (ST.squash₂ _ _) (λ
      { (inl q) → q
      ; (inr q) → Empty.rec (nz (cong (ST.map (red 7 ∘_)) (sym q) ∙ p)) }) (choose x)
