{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryLongTest where

-- The second comparison reaches one dimension higher. A map
-- to an 11-type extending a null map on S⁸ is still null if the
-- loop space has exponent three.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import TernaryBottomTest using (Cubic)

private module BinaryMooreNull where
  -- A ternary loop space receives no nontrivial maps from
  -- M(ℤ/2,9). Both spherical ends follow by cancellation of two.

  open import Cubical.Algebra.Group.Exact using (ker∈im)
  open import BinaryEtaCell using (M; module P)
  import CubicSpherePowers
  import Puppe

  module On (Y : Pointed₀) (k : Cubic Y) where
    private
      module At = CubicSpherePowers.On.At Y k using (module V; cancel; twice)
      module A = P.Into (Ω Y) using (killed; obstruction)
      module B = Puppe.Loops.Sequence Y P.degree using (at-cone)

    abstract
      vanishes : (x : Puppe.Maps M (Ω Y)) → x ≡ S.∣ const∙ M (Ω Y) ∣₂
      vanishes x = T.rec (S.squash₂ _ _) (λ { (v , p) → sym p ∙ A.killed v
        T.∣ At.V.inv 9 v , At.twice 9 v ∣₁ })
        (ker∈im (B.at-cone x) (At.cancel 8 _ (A.obstruction _ T.∣ x , refl ∣₁)))

open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Path using (compPathl-isEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import PointwiseSpherePowers using (module Powers)
open import IntegralEightCell using (F; X; o; s; conn; Coordinate; module On)
open import BinaryEtaCell using (M)

open import Cubical.ZCohomology.Properties using (isConnectedKn)

Comparison = T.∥ Σ[ h ∈ (M →∙ F) ] isConnectedFun 11 (fst h) ∥₁

module Over (e : Comparison) (Y : Pointed₀) (l : isOfHLevel 13 (typ Y)) (k : Cubic Y) where
  private
    abstract
      null : (f : F →∙ Ω Y) → T.∥ ((z : typ F) → fst f z ≡ refl) ∥₁
      null f = T.rec T.squash₁ (λ { (g , c) → T.map
        (λ r → Iso.inv (elim.isIsoPrecompose (fst g) 11
          (λ z → (fst f z ≡ refl) , isOfHLevelPath' 11 (isOfHLevelPath' 12 l _ _) _ _) c)
          (funExt⁻ (cong fst r)))
        (Iso.fun S.PathIdTrunc₀Iso (BinaryMooreNull.On.vanishes Y k S.∣ f ∘∙ g ∣₂)) }) e

  module Given (f : X → typ Y) (p : (a : S₊ 8) → f (s a) ≡ pt Y) where
    private
      L : X → Type₀
      L x = f x ≡ pt Y
      τ : (x : X) → fiber s x → L x
      τ x (a , u) = sym (cong f u) ∙ p a
      Ext : X → Type₀
      Ext x = fiber (λ (r : Unit → L x) (_ : fiber s x) → r tt) (τ x)

      abstract
        level : (x : X) → isSet (Ext x)
        level x = isOfHLevelPrecomposeConnected 2 10
          (λ (_ : Unit) → L x , isOfHLevelPath' 12 l _ _)
          (λ _ → tt) (isConnected→isConnectedFun 10 (conn x)) (τ x)

        start : T.∥ Ext o ∥₁
        start = T.map (λ q → (λ _ → a) , funExt λ z → rUnit a
          ∙ cong (a ∙_) (sym (q z)) ∙ assoc _ _ _
          ∙ cong (_∙ τ o z) (rCancel a) ∙ sym (lUnit _))
          (null ((λ z → sym a ∙ τ o z) , lCancel a))
          where
          a : L o
          a = τ o (pt F)

        solve : Ext o → (x : X) → Ext x
        solve r = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → o) 2
          (λ x → Ext x , level x) (isConnectedPoint 2
            (isConnectedSubtr 3 6 (isConnectedKn 7)) o)) (λ _ → r)

    abstract
      trivial : T.∥ ((x : X) → f x ≡ pt Y) ∥₁
      trivial = T.map (λ r x → fst (solve r x) tt) start
